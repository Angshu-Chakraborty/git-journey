import streamlit as st
import sqlite3
import os
import hmac
import math
import uuid
import pandas as pd
import folium
import networkx as nx
import osmnx as ox
from shapely.geometry import Point, LineString
from pyproj import Transformer
import html

from streamlit_folium import st_folium 
from datetime import datetime, timedelta
from io import BytesIO
from PIL import Image
from streamlit_geolocation import streamlit_geolocation


# ==================================================
# 1. PAGE CONFIGURATION
# ==================================================

st.set_page_config(
    page_title="FloodLens",
    page_icon="🌊",
    layout="wide"
)

st.markdown("""
<style>

/* Common card design */
div.st-key-flood_reporting,
div.st-key-flood_map,
div.st-key-emergency_sos,
div.st-key-admin_verification {
    padding: 20px;
    border-radius: 15px;
    min-height: 150px;
    border: 1px solid transparent;
}

/* Purple card */
div.st-key-flood_reporting {
    background-color: #E9D5FF;
    border-color: #9333EA;
}

/* Blue card */
div.st-key-flood_map {
    background-color: #BFDBFE;
    border-color: #2563EB;
}

/* Orange card */
div.st-key-emergency_sos {
    background-color: #FED7AA;
    border-color: #EA580C;
}

/* Teal card */
div.st-key-admin_verification {
    background-color: #99F6E4;
    border-color: #0F766E;
}

/* Force dark text inside all cards */
div.st-key-flood_reporting *,
div.st-key-flood_map *,
div.st-key-emergency_sos *,
div.st-key-admin_verification * {
    color: #172033 !important;
}

/* Make headings bold */
div.st-key-flood_reporting h3,
div.st-key-flood_map h3,
div.st-key-emergency_sos h3,
div.st-key-admin_verification h3 {
    color: #111827 !important;
    font-weight: 700;
}

</style>
""", unsafe_allow_html=True)

# ==================================================
# 2. FOLDERS AND DATABASE
# ==================================================

os.makedirs("data", exist_ok=True)
os.makedirs("images", exist_ok=True)

DB_PATH = "data/floodlens.db"


def get_connection():
    return sqlite3.connect(DB_PATH)


def create_database():

    conn = get_connection()
    cursor = conn.cursor()

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS flood_reports (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            reporter_name TEXT NOT NULL,
            location TEXT NOT NULL,
            latitude REAL NOT NULL,
            longitude REAL NOT NULL,
            gps_accuracy REAL,
            water_level TEXT NOT NULL,
            road_status TEXT NOT NULL,
            description TEXT,
            image_path TEXT,
            report_time TEXT NOT NULL,
            status TEXT DEFAULT 'Pending',
            admin_note TEXT DEFAULT '',
            last_confirmed_at TEXT,
            expired_at TEXT
        )
    """)

    cursor.execute("""
        CREATE TABLE IF NOT EXISTS sos_requests (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            name TEXT NOT NULL,
            phone TEXT NOT NULL,
            location TEXT NOT NULL,
            emergency_type TEXT NOT NULL,
            description TEXT,
            request_time TEXT NOT NULL,
            status TEXT DEFAULT 'Pending'
        )
    """)

    # Database migration for older versions
    columns = [
        row[1] for row in cursor.execute(
            "PRAGMA table_info(flood_reports)"
        ).fetchall()
    ]

    if "gps_accuracy" not in columns:
        cursor.execute("""
            ALTER TABLE flood_reports
            ADD COLUMN gps_accuracy REAL
        """)

    if "admin_note" not in columns:
        cursor.execute("""
            ALTER TABLE flood_reports
            ADD COLUMN admin_note TEXT DEFAULT ''
        """)

    # Add the 24-hour freshness tracking columns to older databases.
    if "last_confirmed_at" not in columns:
        cursor.execute("""
            ALTER TABLE flood_reports
            ADD COLUMN last_confirmed_at TEXT
        """)

    if "expired_at" not in columns:
        cursor.execute("""
            ALTER TABLE flood_reports
            ADD COLUMN expired_at TEXT
        """)

    conn.commit()
    conn.close()


create_database()


# ==================================================
# 3. HELPER FUNCTIONS
# ==================================================

def get_reports():
    """Return all reports after marking stale verified reports as expired.

    Expired reports are retained in SQLite for the Flood History page.
    Expiry means that a report needs fresh confirmation; it does not mean
    that the flood has ended.
    """

    conn = get_connection()
    cursor = conn.cursor()
    current_time = datetime.now()

    # Older verified reports may not have a confirmation timestamp.
    # Use their original report time as the initial freshness timestamp.
    cursor.execute("""
        UPDATE flood_reports
        SET last_confirmed_at = report_time
        WHERE status = 'Verified'
          AND (last_confirmed_at IS NULL OR last_confirmed_at = '')
          AND report_time IS NOT NULL
    """)

    # Find verified reports that have not been confirmed in the last 24 hours.
    cursor.execute("""
        SELECT id, last_confirmed_at
        FROM flood_reports
        WHERE status = 'Verified'
          AND last_confirmed_at IS NOT NULL
          AND last_confirmed_at != ''
          AND expired_at IS NULL
    """)

    rows = cursor.fetchall()

    for report_id, last_confirmed_at in rows:
        try:
            confirmed_time = datetime.fromisoformat(last_confirmed_at)
            if current_time - confirmed_time >= timedelta(hours=24):
                cursor.execute("""
                    UPDATE flood_reports
                    SET expired_at = ?
                    WHERE id = ?
                      AND expired_at IS NULL
                """, (current_time.isoformat(timespec="seconds"), report_id))
        except (ValueError, TypeError):
            # Leave malformed timestamps unchanged for admin review.
            continue

    conn.commit()

    df = pd.read_sql_query(
        "SELECT * FROM flood_reports ORDER BY id DESC",
        conn
    )

    conn.close()
    return df

# ==================================================
# TRUST SCORE CALCULATION
# ==================================================

def calculate_trust_score(report):

    score = 0

    # 1. Photograph evidence: 25 points
    image_path = report.get("image_path")

    if image_path and os.path.exists(str(image_path)):
        score += 25

    # 2. GPS accuracy: 30 points
    accuracy = report.get("gps_accuracy")

    try:
        accuracy = float(accuracy)

        if 0 <= accuracy <= 20:
            score += 30
        elif accuracy <= 50:
            score += 25
        elif accuracy <= 100:
            score += 15
        elif accuracy > 100:
            score += 5

    except (TypeError, ValueError):
        pass

    # 3. Description quality: 15 points
    description = str(report.get("description", "")).strip()

    if len(description) >= 50:
        score += 15
    elif len(description) >= 30:
        score += 10
    elif len(description) >= 10:
        score += 5

    # 4. Location provided: 10 points
    location = str(report.get("location", "")).strip()

    if location:
        score += 10

    # 5. Valid GPS coordinates: 20 points
    try:
        latitude = float(report.get("latitude"))
        longitude = float(report.get("longitude"))

        if (-90 <= latitude <= 90
                and -180 <= longitude <= 180):
            score += 20

    except (TypeError, ValueError):
        pass

    return score


def save_flood_report(
    reporter_name,
    location,
    latitude,
    longitude,
    gps_accuracy,
    water_level,
    road_status,
    description,
    image_path
):

    conn = get_connection()
    cursor = conn.cursor()

    cursor.execute("""
        INSERT INTO flood_reports (
            reporter_name,
            location,
            latitude,
            longitude,
            gps_accuracy,
            water_level,
            road_status,
            description,
            image_path,
            report_time,
            status
        )
        VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
    """, (
        reporter_name,
        location,
        latitude,
        longitude,
        gps_accuracy,
        water_level,
        road_status,
        description,
        image_path,
        datetime.now().isoformat(timespec="seconds"),
        "Pending"
    ))

    report_id = cursor.lastrowid

    conn.commit()
    conn.close()

    return report_id


# ==================================================
# FLOOD-AWARE ROUTING HELPERS (DHANBAD PILOT)
# ==================================================

@st.cache_resource(show_spinner=False)
def load_dhanbad_road_network():
    """Download and cache the drivable OpenStreetMap road network for Dhanbad."""
    ox.settings.use_cache = True
    ox.settings.log_console = False
    graph = ox.graph_from_place(
        "Dhanbad, Jharkhand, India",
        network_type="drive",
        simplify=True
    )
    graph = ox.project_graph(graph)
    graph = ox.add_edge_speeds(graph, fallback=25)
    graph = ox.add_edge_travel_times(graph)
    return graph


def calculate_flood_route_options(graph, start_text, destination_text, reports):
    """Return shortest, fastest and flood-risk-avoiding routes for Dhanbad."""
    start_lat, start_lon = ox.geocode(start_text)
    end_lat, end_lon = ox.geocode(destination_text)

    # Convert GPS coordinates to the projected coordinate system of the road graph.
    to_graph = Transformer.from_crs("EPSG:4326", graph.graph["crs"], always_xy=True)
    start_x, start_y = to_graph.transform(start_lon, start_lat)
    end_x, end_y = to_graph.transform(end_lon, end_lat)

    start_node = ox.distance.nearest_nodes(graph, X=start_x, Y=start_y)
    end_node = ox.distance.nearest_nodes(graph, X=end_x, Y=end_y)

    # Do not silently snap places far outside the Dhanbad pilot network.
    start_snap_distance = math.hypot(
        graph.nodes[start_node]["x"] - start_x,
        graph.nodes[start_node]["y"] - start_y
    )
    end_snap_distance = math.hypot(
        graph.nodes[end_node]["x"] - end_x,
        graph.nodes[end_node]["y"] - end_y
    )
    if start_snap_distance > 5000 or end_snap_distance > 5000:
        raise ValueError("One or both locations are outside the Dhanbad pilot road area. Please choose locations within Dhanbad.")

    if start_node == end_node:
        raise ValueError("Starting point and destination resolve to the same road location.")

    # Keep only current, verified reports with usable coordinates.
    hazards = reports.copy() if reports is not None else pd.DataFrame()
    if not hazards.empty:
        hazards = hazards[
            (hazards["status"].astype(str).str.strip().str.lower() == "verified")
        ].copy()
        if "expired_at" in hazards.columns:
            hazards = hazards[hazards["expired_at"].isna()]
        hazards["latitude"] = pd.to_numeric(hazards["latitude"], errors="coerce")
        hazards["longitude"] = pd.to_numeric(hazards["longitude"], errors="coerce")
        hazards = hazards.dropna(subset=["latitude", "longitude"])
        hazards = hazards[
            hazards["latitude"].between(21.0, 24.5) &
            hazards["longitude"].between(85.0, 87.5)
        ]

    # Project each reported flood location into the road graph's coordinate system.
    from_graph = Transformer.from_crs(graph.graph["crs"], "EPSG:4326", always_xy=True)
    hazard_points = []
    for _, hazard in hazards.iterrows():
        hx, hy = to_graph.transform(float(hazard["longitude"]), float(hazard["latitude"]))
        hazard_points.append((Point(hx, hy), str(hazard.get("water_level", "")).lower(),
                              str(hazard.get("road_status", "")).lower()))

    # Create a risk-adjusted edge weight. Reports are indicators, not proof that
    # every nearby road is flooded, so this applies a strong penalty rather than
    # silently declaring a road closed.
    for u, v, key, data in graph.edges(keys=True, data=True):
        edge_geometry = data.get("geometry")
        if edge_geometry is None:
            edge_geometry = LineString([
                (graph.nodes[u]["x"], graph.nodes[u]["y"]),
                (graph.nodes[v]["x"], graph.nodes[v]["y"])
            ])
        multiplier = 1.0
        for point, water_level, road_status in hazard_points:
            if edge_geometry.distance(point) <= 150:
                if "completely blocked" in road_status:
                    multiplier = max(multiplier, 100.0)
                elif "partially blocked" in road_status:
                    multiplier = max(multiplier, 15.0)
                if "very high" in water_level:
                    multiplier = max(multiplier, 30.0)
                elif "high" in water_level:
                    multiplier = max(multiplier, 12.0)
                elif "medium" in water_level:
                    multiplier = max(multiplier, 4.0)
                elif "low" in water_level:
                    multiplier = max(multiplier, 1.5)
        data["flood_safe_cost"] = max(float(data.get("length", 1)), 1) * multiplier

    routes = {
        "Shortest": nx.shortest_path(graph, start_node, end_node, weight="length"),
        "Fastest": nx.shortest_path(graph, start_node, end_node, weight="travel_time"),
        "Flood-aware": nx.shortest_path(graph, start_node, end_node, weight="flood_safe_cost")
    }

    route_details = {}
    for name, route in routes.items():
        weight = "flood_safe_cost" if name == "Flood-aware" else ("travel_time" if name == "Fastest" else "length")
        edge_frame = ox.routing.route_to_gdf(graph, route, weight=weight)
        distance_km = float(edge_frame["length"].sum()) / 1000
        minutes = float(edge_frame["travel_time"].sum()) / 60
        route_details[name] = {
            "nodes": route,
            "edges": edge_frame,
            "distance_km": distance_km,
            "minutes": minutes
        }

    return route_details, (start_lat, start_lon), (end_lat, end_lon), hazards


# ==================================================
# 4. SIDEBAR NAVIGATION
# ==================================================

st.sidebar.title("FloodLens")

st.sidebar.caption(
    "Trusted Flood Information & Emergency Connection"
)

page = st.sidebar.radio(
    "Navigation",
    [
        "Home",
        "Report Flood",
        "Emergency SOS",
        "Flood Map",
        "Flood History",
        "Safe Route Finder",
        "Admin Dashboard"
    ]
)

st.sidebar.divider()

st.sidebar.info(
    "FloodLens helps the citizens to know about the flood report nearby to them "
    "and share emergency information."
)


# ==================================================
# 5. HOME DASHBOARD
# ==================================================

if page == "Home":

    st.title("Welcome to FloodLens")

    st.subheader(
        "Trusted Flood Information & Emergency Connection"
    )

    st.write(
        "A platform designed to connect citizens, "
        "flood reports and emergency information."
    )

    reports = get_reports()

    total_reports = len(reports)

    pending_reports = (
        len(reports[reports["status"] == "Pending"])
        if not reports.empty else 0
    )

    verified_reports = (
        len(reports[(reports["status"] == "Verified") & reports["expired_at"].isna()])
        if not reports.empty else 0
    )

    col1, col2, col3 = st.columns(3)

    col1.metric("Total Reports", total_reports)
    col2.metric("Pending Reports", pending_reports)
    col3.metric("Verified Reports", verified_reports)

    st.divider()

    # FLOODLENS FEATURES

    st.subheader("FloodLens Features")

    col1, col2 = st.columns(2)

    with col1:

        with st.container(key="flood_reporting"):
            st.markdown("### Flood Reporting")
            st.write(
                "Submit flood reports with photographs "
                "and location coordinates."
            )

        with st.container(key="flood_map"):
            st.markdown("### Flood Monitoring Map")
            st.write(
                "View reported flood locations."
            )

    with col2:

        with st.container(key="emergency_sos"):
            st.markdown("### Emergency SOS")
            st.write(
                "Submit requests for emergency assistance."
            )

        with st.container(key="admin_verification"):
            st.markdown("### Admin Verification")
            st.write(
                "Review reports and manage their status."
            )

    st.caption(
        "EACH AND EVERY REPORTS ARE CHECKED INDEPENDENTLY."
        " AND ALL THE REPORTS ARE SHOWN HERE CAN BE TRUSTED."
        "BUT PLEASE CONTACT TO AN OFFICAL TO KNOW THE EXACT DETAILS."   
    )


# ==================================================
# 6. FLOOD REPORTING WITH GPS AND PHOTOS
# ==================================================

elif page == "Report Flood":

    st.title("Report a Flood")

    st.write(
        "Submit flood information and upload "
        "a photograph of the affected area."
    )

    # GPS detection outside the form
    st.subheader("Automatic GPS Detection")

    st.write(
        "Click the location button and allow "
        "your browser to access your location."
    )

    gps_data = streamlit_geolocation()

    gps_accuracy = None

    if isinstance(gps_data, dict):

        gps_lat = gps_data.get("latitude")
        gps_lon = gps_data.get("longitude")

        if gps_lat is not None and gps_lon is not None:

            gps_lat = float(gps_lat)
            gps_lon = float(gps_lon)

            gps_accuracy = gps_data.get("accuracy")

            previous_gps = st.session_state.get(
                "previous_gps"
            )

            current_gps = (gps_lat, gps_lon)

            if current_gps != previous_gps:

                st.session_state["latitude_input"] = (
                    f"{gps_lat:.6f}"
                )

                st.session_state["longitude_input"] = (
                    f"{gps_lon:.6f}"
                )

                st.session_state["previous_gps"] = (
                    current_gps
                )

                st.session_state["gps_accuracy"] = (
                    gps_accuracy
                )

            st.success("GPS location captured successfully!")

            st.write(f"Latitude: {gps_lat:.6f}")
            st.write(f"Longitude: {gps_lon:.6f}")

            if gps_accuracy is not None:
                st.write(
                    f"Reported GPS accuracy: "
                    f"{float(gps_accuracy):.1f} metres"
                )

    else:

        st.warning(
            "Location not captured. You can enter "
            "coordinates manually."
        )

    st.caption(
        "GPS coordinates are estimates. Check the location "
        "before submitting your report."
    )

    st.divider()

    # Flood report form
    with st.form("flood_report_form"):

        st.subheader("Citizen Information")

        reporter_name = st.text_input(
            "Your Name"
        )

        location = st.text_input(
            "Flood Location / Area"
        )

        st.subheader("Location Coordinates")

        col1, col2 = st.columns(2)

        with col1:

            latitude_input = st.text_input(
                "Latitude",
                key="latitude_input",
                placeholder="Example: 23.795700"
            )

        with col2:

            longitude_input = st.text_input(
                "Longitude",
                key="longitude_input",
                placeholder="Example: 86.430400"
            )

        st.subheader("Flood Information")

        water_level = st.selectbox(
            "Water Level",
            [
                "Low",
                "Medium",
                "High",
                "Very High"
            ]
        )

        road_status = st.selectbox(
            "Road Condition",
            [
                "Passable",
                "Partially Blocked",
                "Completely Blocked",
                "Unknown"
            ]
        )

        description = st.text_area(
            "Describe the flood situation"
        )

        st.subheader("📷 Upload Flood Photograph")

        uploaded_image = st.file_uploader(
            "Choose a photograph",
            type=["jpg", "jpeg", "png"],
            help="Maximum image size: 5 MB"
        )

        if uploaded_image:

            st.image(
                uploaded_image,
                caption="Uploaded Photograph",
                width=350
            )

        submitted = st.form_submit_button(
            "Submit Flood Report",
            use_container_width=True
        )

    # Process report after submission

    if submitted:

        if not reporter_name.strip():

            st.error("Please enter your name.")

        elif not location.strip():

            st.error("Please enter the flood location.")

        elif not latitude_input.strip():

            st.error("Please provide latitude.")

        elif not longitude_input.strip():

            st.error("Please provide longitude.")

        elif uploaded_image is None:

            st.error("Please upload a flood photograph.")

        elif len(uploaded_image.getvalue()) > 5 * 1024 * 1024:

            st.error("Image must be smaller than 5 MB.")

        else:

            try:

                latitude = float(latitude_input)
                longitude = float(longitude_input)

                if not -90 <= latitude <= 90:
                    raise ValueError("Invalid latitude.")

                if not -180 <= longitude <= 180:
                    raise ValueError("Invalid longitude.")

                # Validate photograph
                image_bytes = uploaded_image.getvalue()

                image = Image.open(
                    BytesIO(image_bytes)
                )

                if image.format not in ["JPEG", "PNG"]:
                    raise ValueError("Invalid image format.")

                image.verify()

                # Reopen and convert photograph
                image = Image.open(
                    BytesIO(image_bytes)
                ).convert("RGB")

                # Save using unique filename
                image_name = (
                    f"{uuid.uuid4().hex}.jpg"
                )

                image_path = os.path.join(
                    "images",
                    image_name
                )

                image.save(
                    image_path,
                    "JPEG",
                    quality=85
                )

                # Save report
                report_id = save_flood_report(
                    reporter_name.strip(),
                    location.strip(),
                    latitude,
                    longitude,
                    st.session_state.get("gps_accuracy"),
                    water_level,
                    road_status,
                    description,
                    image_path
                )

                st.success(
                    f"Report submitted successfully! "
                    f"Report ID: FL{report_id:04d}"
                )

                st.info(
                    "Your report is waiting for "
                    "admin verification."
                )

            except ValueError as error:

                st.error(f"Please check your details: {error}")

            except Exception as error:

                st.error(
                    f"Submission failed: {error}"
                )


# ==================================================
# 7. EMERGENCY SOS
# ==================================================

elif page == "Emergency SOS":

    st.title("Emergency SOS")

    st.warning(
        "This prototype records SOS requests. "
    )

    with st.form("sos_form"):

        name = st.text_input("Your Name")

        phone = st.text_input("Phone Number")

        sos_location = st.text_input(
            "Your Current Location"
        )

        emergency_type = st.selectbox(
            "Emergency Type",
            [
                "Trapped by floodwater",
                "Medical Emergency",
                "Food and Water Required",
                "Rescue Assistance",
                "Other"
            ]
        )

        sos_description = st.text_area(
            "Describe your emergency"
        )

        sos_submit = st.form_submit_button(
            "Send SOS Request"
        )

    if sos_submit:

        if not name.strip() or not phone.strip() or not sos_location.strip():

            st.error(
                "Please fill in your name, phone and location."
            )

        else:

            conn = get_connection()

            conn.execute("""
                INSERT INTO sos_requests (
                    name,
                    phone,
                    location,
                    emergency_type,
                    description,
                    request_time,
                    status
                )
                VALUES (?, ?, ?, ?, ?, ?, ?)
            """, (
                name.strip(),
                phone.strip(),
                sos_location.strip(),
                emergency_type,
                sos_description,
                datetime.now().isoformat(timespec="seconds"),
                "Pending"
            ))

            conn.commit()
            conn.close()

            st.success(
                "SOS request recorded successfully."
            )

            st.warning(
                "If this is a real emergency, contact your local emergency services directly. "
                "FloodLens is a prototype and does not dispatch rescue teams."
            )


# ==================================================
# 8. FLOOD MAP
# ==================================================


elif page == "Flood Map":

    st.title("Flood Monitoring Map")
    st.write("View verified flood reports across locations.")

    # Fetch reports from database
    reports = get_reports()

    if reports is None or reports.empty:

        st.info("No flood reports available yet.")

    else:

        # Check required database columns
        required_columns = [
            "latitude",
            "longitude",
            "status"
        ]

        if not all(col in reports.columns for col in required_columns):

            st.error("Required GPS or status columns are missing.")

        else:

            # Convert GPS coordinates into numbers
            reports["latitude"] = pd.to_numeric(
                reports["latitude"], errors="coerce"
            )

            reports["longitude"] = pd.to_numeric(
                reports["longitude"], errors="coerce"
            )

            # Remove invalid GPS coordinates
            reports = reports.dropna(
                subset=["latitude", "longitude"]
            )

            # Only current, verified and non-expired reports appear on map
            verified = reports[
                (reports["status"].astype(str).str.strip().str.lower() == "verified") &
                (reports["expired_at"].isna())
            ].copy()

            if not verified.empty:

                # Find map centre
                center_lat = verified["latitude"].mean()
                center_lon = verified["longitude"].mean()

                # Create interactive map
                flood_map = folium.Map(
                    location=[center_lat, center_lon],
                    zoom_start=7,
                    tiles="OpenStreetMap"
                )

                # Add markers
                for _, report in verified.iterrows():

                    # Determine marker colour
                    level = str(
                        report.get("water_level", "")
                    ).lower()

                    if "high" in level:
                        color = "red"

                    elif "moderate" in level or "medium" in level:
                        color = "orange"

                    elif "low" in level:
                        color = "green"

                    else:
                        color = "blue"

                    # Report information
                    location = report.get("location", "Unknown")
                    water_level = report.get("water_level", "Unknown")
                    road_status = report.get("road_status", "Unknown")
                    description = report.get("description", "No description")
                    report_status = report.get("status", "Verified")

                    popup_text = f"""
                    <b>Location:</b> {location}<br>
                    <b>Water Level:</b> {water_level}<br>
                    <b>Road Status:</b> {road_status}<br>
                    <b>Description:</b> {description}<br>
                    <b>Status:</b> {report_status}
                    """

                    folium.Marker(
                        location=[
                            report["latitude"],
                            report["longitude"]
                        ],
                        popup=folium.Popup(
                            popup_text,
                            max_width=300
                        ),
                        tooltip="Click to view flood report",
                        icon=folium.Icon(
                            color=color,
                            icon="info-sign"
                        )
                    ).add_to(flood_map)

                # Display map
                st.subheader("Verified Flood Locations")

                st_folium(
                    flood_map,
                    width=1100,
                    height=550,
                    key="floodlens_map"
                )

                st.success(
                    f"{len(verified)} verified reports displayed."
                )

            else:

                st.info(
                    "No verified flood reports with valid GPS coordinates."
                )

            # Display pending reports
            st.subheader("Pending Reports")

            pending = reports[
                reports["status"].astype(str).str.strip().str.lower()
                == "pending"
            ]

            st.write(
                f"{len(pending)} reports are awaiting verification."
            )

            if not pending.empty:
                st.dataframe(
                    pending,
                    use_container_width=True
                )

        

# ==================================================
# DHANBAD FLOOD-AWARE SAFE ROUTE FINDER
# ==================================================

elif page == "Safe Route Finder":

    st.title("Flood-Aware Route Finder — Dhanbad")

    st.write(
        "Compare shortest, fastest and flood-aware driving routes "
        "using Dhanbad road network and current verified flood reports."
    )

    st.info(
        "Route suggestions are estimates. They are not guaranteed safe "
        "and do not replace official road-closure information."
    )

    # ------------------------------------------
    # ROUTE INPUT FORM
    # ------------------------------------------

    with st.form("dhanbad_route_form"):

        origin_text = st.text_input(
            "Starting point",
            placeholder="Enter any starting location in Dhanbad"
        )

        destination_text = st.text_input(
            "Destination",
            placeholder="Enter any destination location in Dhanbad"
        )

        find_routes = st.form_submit_button(
            "Find Routes",
            use_container_width=True
        )

    # ------------------------------------------
    # CALCULATE ROUTES WHEN BUTTON IS CLICKED
    # ------------------------------------------

    if find_routes:

        if not origin_text.strip() or not destination_text.strip():

            st.error("Please enter both locations.")

        else:

            try:

                with st.spinner(
                    "Loading Dhanbad roads and calculating routes..."
                ):

                    road_graph = load_dhanbad_road_network()

                    current_reports = get_reports()

                    route_details, start_location, end_location, hazard_reports = (
                        calculate_flood_route_options(
                            road_graph,
                            origin_text.strip(),
                            destination_text.strip(),
                            current_reports
                        )
                    )

                # SAVE RESULTS IN SESSION STATE

                st.session_state["dhanbad_route_details"] = route_details

                st.session_state["dhanbad_start_location"] = start_location

                st.session_state["dhanbad_end_location"] = end_location

                st.session_state["dhanbad_hazard_reports"] = hazard_reports

                st.session_state["dhanbad_route_origin"] = origin_text.strip()

                st.session_state["dhanbad_route_destination"] = destination_text.strip()

                st.session_state["dhanbad_route_error"] = None

                st.success("Routes calculated successfully!")

            except Exception as error:

                # Remove old route if new calculation fails

                st.session_state.pop("dhanbad_route_details", None)
                st.session_state.pop("dhanbad_start_location", None)
                st.session_state.pop("dhanbad_end_location", None)
                st.session_state.pop("dhanbad_hazard_reports", None)

                st.session_state["dhanbad_route_error"] = str(error)

    # ------------------------------------------
    # DISPLAY SAVED ROUTES
    # This section runs even after Streamlit reruns.
    # ------------------------------------------

    if st.session_state.get("dhanbad_route_error"):

        st.error(
            "Could not calculate routes: "
            + st.session_state["dhanbad_route_error"]
        )

        st.caption(
            "Check the location names, internet connection and "
            "OpenStreetMap coverage."
        )

    if "dhanbad_route_details" in st.session_state:

        route_details = st.session_state["dhanbad_route_details"]

        start_location = st.session_state["dhanbad_start_location"]

        end_location = st.session_state["dhanbad_end_location"]

        hazard_reports = st.session_state["dhanbad_hazard_reports"]

        st.subheader("Your Route Options")

        st.caption(
            f"From: {st.session_state['dhanbad_route_origin']} "
            f"→ To: {st.session_state['dhanbad_route_destination']}"
        )

        # ROUTE SELECTION

        selected_route = st.radio(
            "Choose a route",
            ["Shortest", "Fastest", "Flood-aware"],
            horizontal=True,
            key="dhanbad_route_choice"
        )

        selected = route_details[selected_route]

        # ROUTE INFORMATION

        metric1, metric2 = st.columns(2)

        metric1.metric(
            "Estimated Distance",
            f"{selected['distance_km']:.2f} km"
        )

        metric2.metric(
            "Estimated Driving Time",
            f"{selected['minutes']:.0f} min"
        )

        if selected_route == "Flood-aware":

            st.success(
                "This route penalizes roads near active verified flood reports."
            )

        elif selected_route == "Shortest":

            st.warning(
                "The shortest route may pass near flood reports."
            )

        else:

            st.info(
                "Fastest route uses estimated road speeds, not live traffic."
            )

        # ------------------------------------------
        # BUILD ROUTE MAP
        # ------------------------------------------

        route_map = folium.Map(
            location=start_location,
            zoom_start=11,
            tiles="OpenStreetMap"
        )

        folium.Marker(
            start_location,
            tooltip="Starting Point",
            icon=folium.Icon(color="green", icon="play")
        ).add_to(route_map)

        folium.Marker(
            end_location,
            tooltip="Destination",
            icon=folium.Icon(color="blue", icon="flag")
        ).add_to(route_map)

        route_colors = {
            "Shortest": "blue",
            "Fastest": "orange",
            "Flood-aware": "green"
        }

        # Display all alternatives.
        # Selected route is drawn thicker.

        for route_name, details in route_details.items():

            edge_wgs84 = details["edges"].to_crs("EPSG:4326")

            for _, edge in edge_wgs84.iterrows():

                geometry = edge.geometry

                if geometry is None:
                    continue

                line_geometries = []

                if geometry.geom_type == "LineString":

                    line_geometries = [geometry]

                elif geometry.geom_type == "MultiLineString":

                    line_geometries = list(geometry.geoms)

                for line in line_geometries:

                    coords = [
                        (lat, lon)
                        for lon, lat in line.coords
                    ]

                    folium.PolyLine(
                        coords,
                        color=route_colors[route_name],
                        weight=(
                            7 if route_name == selected_route else 3
                        ),
                        opacity=(
                            1.0 if route_name == selected_route else 0.45
                        ),
                        tooltip=(
                            f"{route_name}: "
                            f"{details['distance_km']:.2f} km"
                        )
                    ).add_to(route_map)

        # ------------------------------------------
        # DISPLAY FLOOD REPORT MARKERS
        # ------------------------------------------

        if not hazard_reports.empty:

            for _, hazard in hazard_reports.iterrows():

                folium.CircleMarker(
                    location=[
                        float(hazard["latitude"]),
                        float(hazard["longitude"])
                    ],
                    radius=7,
                    color="red",
                    fill=True,
                    fill_opacity=0.85,
                    popup=(
                        f"Flood report: {hazard.get('location', 'Unknown')}<br>"
                        f"Water: {hazard.get('water_level', 'Unknown')}<br>"
                        f"Road: {hazard.get('road_status', 'Unknown')}"
                    )
                ).add_to(route_map)

        # DISPLAY MAP

        st.subheader("Route Map")

        st_folium(
            route_map,
            width=1100,
            height=600,
            key="dhanbad_safe_route_map"
        )

        # ------------------------------------------
        # ROUTE COMPARISON
        # ------------------------------------------

        st.subheader("Compare Route Options")

        comparison = pd.DataFrame([
            {
                "Route": name,
                "Distance (km)": round(details["distance_km"], 2),
                "Estimated time (min)": round(details["minutes"])
            }
            for name, details in route_details.items()
        ])

        st.dataframe(
            comparison,
            use_container_width=True,
            hide_index=True
        )

        if hazard_reports.empty:

            st.info(
                "No active verified flood reports were found in the "
                "Dhanbad pilot area. Flood-risk adjustment was unavailable."
            )

        else:

            st.caption(
                f"The route engine considered {len(hazard_reports)} "
                "active verified flood report(s)."
            )


# ==================================================
# 9. FLOOD HISTORY
# ==================================================

elif page == "Flood History":

    st.title("Flood History")
    st.write(
        "Previously verified reports that have not been reconfirmed "
        "within 24 hours are shown here. They are retained for reference."
    )

    reports = get_reports()

    if reports.empty:
        st.info("No flood reports are available yet.")
    else:
        if "expired_at" not in reports.columns:
            st.error("The expiry database column is missing. Restart the app after applying the database migration.")
        else:
            history = reports[
                (reports["status"].astype(str).str.strip().str.lower() == "verified") &
                (reports["expired_at"].notna())
            ].copy()

            if history.empty:
                st.info("There are no expired verified reports yet.")
            else:
                columns_to_show = [
                    column for column in [
                        "id", "location", "latitude", "longitude",
                        "water_level", "road_status", "description",
                        "report_time", "last_confirmed_at", "expired_at"
                    ]
                    if column in history.columns
                ]
                st.dataframe(
                    history[columns_to_show],
                    use_container_width=True,
                    hide_index=True
                )
                st.caption(
                    "Expired means the report needs revalidation. It does not confirm that the area is safe or that flooding has ended."
                )


# ==================================================
# 10. ADMIN DASHBOARD
# ==================================================


elif page == "Admin Dashboard":

    # Check whether an administrator is already logged in
    if not st.session_state.get("admin_authenticated", False):

        st.title("Admin Login")

        st.warning(
            "Restricted area. authorized persons only."
            
        )

        with st.form("admin_login_form"):

            entered_password = st.text_input(
                "Enter Admin Password",
                type="password"
            )

            login_clicked = st.form_submit_button(
                "Login as Administrator",
                use_container_width=True
            )

        if login_clicked:

            correct_password = st.secrets["admin"]["password"]

            if hmac.compare_digest(
                entered_password,
                correct_password
            ):

                st.session_state["admin_authenticated"] = True

                st.success("Administrator login successful.")

                st.rerun()

            else:

                st.error("Incorrect password. Access denied.")

        # Stop execution before any admin information is displayed
        st.stop()

    # Administrator is authenticated
    st.title("Admin Verification Dashboard")

    if st.button("Logout from Admin", key="admin_logout"):

        st.session_state["admin_authenticated"] = False

        st.rerun()

    
    
    reports = get_reports()

    if reports.empty:

        st.info("No reports available.")

    else:

        # ------------------------------------------
        # REPORT STATISTICS
        # ------------------------------------------

        st.subheader("Report Statistics")

        col1, col2, col3 = st.columns(3)

        col1.metric("Total Reports", len(reports))

        col2.metric(
            "Pending",
            len(reports[reports["status"] == "Pending"])
        )

        col3.metric(
            "Verified",
            len(reports[reports["status"] == "Verified"])
        )

        st.divider()

        # ------------------------------------------
        # REVIEW FLOOD REPORTS
        # ------------------------------------------

        st.subheader("Review Flood Reports")

        for _, report in reports.iterrows():

            report_id = int(report["id"])

            with st.expander(
                f"FL{report_id:04d} - {report['location']} "
                f"({report['status']})"
            ):

                # REPORT INFORMATION

                st.markdown("### Citizen Information")

                st.write(
                    "**Reporter:**",
                    report["reporter_name"]
                )

                st.write(
                    "**Location:**",
                    report["location"]
                )

                st.write(
                    "**Coordinates:**",
                    report["latitude"],
                    report["longitude"]
                )

                st.write(
                    "**GPS Accuracy:**",
                    report["gps_accuracy"],
                    "metres"
                )

                st.markdown("### Flood Information")

                st.write(
                    "**Water Level:**",
                    report["water_level"]
                )

                st.write(
                    "**Road Condition:**",
                    report["road_status"]
                )

                st.write(
                    "**Description:**",
                    report["description"]
                )

                st.write(
                    "**Submitted:**",
                    report["report_time"]
                )

                st.divider()
                st.markdown("### Report Current Status")

                if pd.notna(report.get("expired_at")):
                    st.warning("Expired - Needs Revalidation")
                    st.write("Last confirmed:", report.get("last_confirmed_at"))
                    st.write("Expired at:", report.get("expired_at"))
                elif str(report.get("status", "")).strip().lower() == "verified":
                    st.success("Active verified report")
                    st.write("Last confirmed:", report.get("last_confirmed_at"))
                elif str(report.get("status", "")).strip().lower() == "pending":
                    st.info("Pending admin review")
                else:
                    st.error("Rejected report")

                # ----------------------------------
                # TRUST SCORE
                # ----------------------------------

                st.divider()

                st.markdown("### Report Trust Score")

                trust_score = calculate_trust_score(report)

                col1, col2 = st.columns(2)

                with col1:

                    st.metric(
                        "Trust Score",
                        f"{trust_score}/100"
                    )

                with col2:

                    if trust_score >= 80:

                        st.success(
                            "Strong submission evidence"
                        )

                    elif trust_score >= 50:

                        st.warning(
                            "Moderate submission evidence"
                        )

                    else:

                        st.error(
                            "Weak submission evidence"
                        )

                st.progress(trust_score / 100)

                st.caption(
                    "Trust Score measures submission completeness and totally based on the advice of the peoples "
                    
                )

                # ----------------------------------
                # PHOTOGRAPH
                # ----------------------------------

                st.markdown("### Uploaded Photograph")

                image_path = report["image_path"]

                if image_path and os.path.exists(image_path):

                    st.image(
                        image_path,
                        width=400
                    )

                else:

                    st.warning("No photograph available.")

                # ----------------------------------
                # ADMIN VERIFICATION NOTES
                # ----------------------------------

                st.divider()

                st.markdown("### Admin Verification Notes")

                admin_note = st.text_area(
                    "Enter verification notes",
                    value=report["admin_note"] or "",
                    key=f"note_{report_id}"
                )

                # ----------------------------------
                # ADMIN ACTION BUTTONS
                # ----------------------------------

                col1, col2, col3 = st.columns(3)

                with col1:

                    if st.button(
                        "Approve",
                        key=f"approve_{report_id}",
                        use_container_width=True
                    ):

                        conn = get_connection()

                        conn.execute("""
                            UPDATE flood_reports
                            SET status = 'Verified',
                                admin_note = ?,
                                last_confirmed_at = ?,
                                expired_at = NULL
                            WHERE id = ?
                        """, (
                            admin_note,
                            datetime.now().isoformat(timespec="seconds"),
                            report_id
                        ))

                        conn.commit()
                        conn.close()

                        st.success("Report approved.")

                        st.rerun()

                with col2:

                    if st.button(
                        "Reject",
                        key=f"reject_{report_id}",
                        use_container_width=True
                    ):

                        conn = get_connection()

                        conn.execute("""
                            UPDATE flood_reports
                            SET status = 'Rejected',
                                admin_note = ?
                            WHERE id = ?
                        """, (
                            admin_note,
                            report_id
                        ))

                        conn.commit()
                        conn.close()

                        st.success("Report rejected.")

                        st.rerun()

                with col3:

                    if st.button(
                        "Keep Pending",
                        key=f"pending_{report_id}",
                        use_container_width=True
                    ):

                        conn = get_connection()

                        conn.execute("""
                            UPDATE flood_reports
                            SET status = 'Pending',
                                admin_note = ?
                            WHERE id = ?
                        """, (
                            admin_note,
                            report_id
                        ))

                        conn.commit()
                        conn.close()

                        st.success("Report remains pending.")

                        st.rerun()

        # ------------------------------------------
        # ALL REPORTS TABLE
        # ------------------------------------------

        st.divider()

        st.subheader("All Flood Reports")

        display_reports = reports.copy()

        display_reports["Trust Score"] = (
            display_reports.apply(
                calculate_trust_score,
                axis=1
            )
        )

        st.dataframe(
            display_reports[
                [
                    "id",
                    "reporter_name",
                    "location",
                    "water_level",
                    "Trust Score",
                    "status",
                    "report_time"
                ]
            ],
            use_container_width=True,
            hide_index=True
        )



# ==================================================
# 11. FOOTER
# ==================================================

st.divider()

st.caption(
    "FloodLens | Prototype Version | "
    "Flood information must be independently verified."
)