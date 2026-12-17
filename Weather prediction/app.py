#!/usr/bin/env python3
"""Skyline Weather Agent — single-file weather advisor, scheduler, CLI, and web dashboard."""

from __future__ import annotations

import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta
import email.utils
from email.mime.multipart import MIMEMultipart
from email.mime.text import MIMEText
import html
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
import json
import os
from pathlib import Path
import re
import signal
import smtplib
import socket
import ssl
import sys
import threading
import time
from typing import Any, Callable, Dict, List, Optional, Tuple
import unittest
from unittest.mock import patch
import urllib.error
import urllib.parse
import urllib.request

# =============================================================================
# SETTINGS BLOCK (edit defaults here; runtime schedule/recipients override via settings.json)
# =============================================================================
LOCATION_NAME = "Coimbatore, Tamil Nadu, India"
LATITUDE = 11.0018
LONGITUDE = 76.9947
UNITS = "metric"  # "metric" or "imperial"
HOURS_AHEAD = 12
TRANSPORT = ["car", "bike"]
SCHEDULE_TIMES = ["07:00", "18:00"]
SCHEDULE_INTERVAL_MINUTES = 0  # If > 0, overrides SCHEDULE_TIMES
SEND_ON_START = False
GROQ_MODEL = "openai/gpt-oss-120b"
RECIPIENTS: List[str] = ["sivagowri11smart@gmail.com"]  # Fallback list if EMAIL_RECIPIENT env var is unset

# Preset cities shown in the dashboard's "Other cities" panel alongside live search
PRESET_CITIES: List[Dict[str, Any]] = [
    {"name": "London", "country": "United Kingdom", "lat": 51.5072, "lon": -0.1276},
    {"name": "New York", "country": "United States", "lat": 40.7128, "lon": -74.0060},
    {"name": "Tokyo", "country": "Japan", "lat": 35.6762, "lon": 139.6503},
    {"name": "Sydney", "country": "Australia", "lat": -33.8688, "lon": 151.2093},
    {"name": "San Francisco", "country": "United States", "lat": 37.7749, "lon": -122.4194},
]

# =============================================================================
# CONSTANTS & VALIDATION PATTERNS
# =============================================================================
APP_NAME = "Skyline Weather Agent"
USER_AGENT = "SkylineWeatherAgent/1.0 (+https://localhost)"
SETTINGS_FILE = Path(__file__).resolve().parent / "settings.json"
PREVIEW_FILE = Path(__file__).resolve().parent / "weather_preview.html"

OPEN_METEO_FORECAST_URL = "https://api.open-meteo.com/v1/forecast"
OPEN_METEO_AQI_URL = "https://air-quality-api.open-meteo.com/v1/air-quality"
OPEN_METEO_GEOCODE_URL = "https://geocoding-api.open-meteo.com/v1/search"
GROQ_CHAT_URL = "https://api.groq.com/openai/v1/chat/completions"
GROQ_MODELS_URL = "https://api.groq.com/openai/v1/models"
GMAIL_SMTP_HOST = "smtp.gmail.com"
GMAIL_SMTP_PORT = 465

EMAIL_RE = re.compile(
    r"^[A-Za-z0-9.!#$%&'*+/=?^_`{|}~-]+@[A-Za-z0-9-]+(?:\.[A-Za-z0-9-]+)+$"
)
TIME_RE = re.compile(r"^(\d{2}):(\d{2})$")
EMOJI_RE = re.compile(
    "["
    "\U0001F1E0-\U0001F1FF"
    "\U0001F300-\U0001F5FF"
    "\U0001F600-\U0001F64F"
    "\U0001F680-\U0001F6FF"
    "\U0001F700-\U0001F77F"
    "\U0001F780-\U0001F7FF"
    "\U0001F800-\U0001F8FF"
    "\U0001F900-\U0001F9FF"
    "\U0001FA00-\U0001FAFF"
    "\U0001F000-\U0001F02F"
    "\U0001F0A0-\U0001F0FF"
    "\u2600-\u26FF"
    "\u2700-\u27BF"
    "\u2300-\u23FF"
    "\u2B00-\u2BFF"
    "\u200D"
    "\uFE0E\uFE0F"
    "\u20E3"
    "]+",
    flags=re.UNICODE,
)

WMO_CODES: Dict[int, Tuple[str, str]] = {
    0: ("Clear sky", "sun"),
    1: ("Mainly clear", "sun"),
    2: ("Partly cloudy", "partly-cloudy"),
    3: ("Overcast", "cloud"),
    45: ("Fog", "fog"),
    48: ("Depositing rime fog", "fog"),
    51: ("Light drizzle", "rain"),
    53: ("Moderate drizzle", "rain"),
    55: ("Dense drizzle", "rain"),
    56: ("Light freezing drizzle", "rain"),
    57: ("Dense freezing drizzle", "rain"),
    61: ("Slight rain", "rain"),
    63: ("Moderate rain", "rain"),
    65: ("Heavy rain", "rain"),
    66: ("Light freezing rain", "rain"),
    67: ("Heavy freezing rain", "rain"),
    71: ("Slight snow", "snow"),
    73: ("Moderate snow", "snow"),
    75: ("Heavy snow", "snow"),
    77: ("Snow grains", "snow"),
    80: ("Slight rain showers", "rain"),
    81: ("Moderate rain showers", "rain"),
    82: ("Violent rain showers", "rain"),
    85: ("Slight snow showers", "snow"),
    86: ("Heavy snow showers", "snow"),
    95: ("Thunderstorm", "storm"),
    96: ("Thunderstorm with slight hail", "storm"),
    99: ("Thunderstorm with heavy hail", "storm"),
}


class ConfigError(ValueError):
    """Raised when configuration values fail validation."""


class WeatherFetchError(RuntimeError):
    """Raised when primary weather data cannot be retrieved."""


class EmailSendError(RuntimeError):
    """Raised when sending email fails."""


def log_msg(message: str, level: str = "INFO") -> None:
    """Print a timestamped log line without buffering."""
    ts = datetime.now().strftime("%Y-%m-%d %H:%M:%S")
    print(f"[{ts}] [{level}] {message}", flush=True)


def strip_emojis(text: Any) -> str:
    """Remove emoji characters and normalize whitespace."""
    if text is None:
        return ""
    cleaned = EMOJI_RE.sub("", str(text))
    cleaned = re.sub(r"\s{2,}", " ", cleaned).strip()
    return cleaned


def mask_secret(value: str) -> str:
    """Return a masked representation of a secret without exposing it."""
    if not value:
        return "Not set"
    if len(value) > 8:
        return f"****{value[-4:]}"
    return "**** (set)"


def validate_time_str(value: str) -> str:
    """Validate HH:MM 24-hour time format."""
    if not isinstance(value, str):
        raise ConfigError(f"Schedule time must be a string, got {type(value).__name__}.")
    s = value.strip()
    match = TIME_RE.match(s)
    if not match:
        raise ConfigError(f"Invalid time '{value}'. Expected HH:MM (24-hour).")
    hour, minute = int(match.group(1)), int(match.group(2))
    if not (0 <= hour <= 23 and 0 <= minute <= 59):
        raise ConfigError(f"Time '{value}' is out of range (00:00 to 23:59).")
    return f"{hour:02d}:{minute:02d}"


def validate_email_str(value: str) -> str:
    """Validate an email address string."""
    if not isinstance(value, str):
        raise ConfigError("Email address must be a string.")
    s = value.strip()
    if not s or not EMAIL_RE.match(s):
        raise ConfigError(f"Invalid email address: '{value}'.")
    return s


def parse_recipients_input(raw: Any) -> List[str]:
    """Parse recipients from list or comma/newline-separated string and validate."""
    if isinstance(raw, str):
        parts = [p.strip() for p in re.split(r"[,;\n]+", raw) if p.strip()]
    elif isinstance(raw, list):
        parts = [str(p).strip() for p in raw if str(p).strip()]
    else:
        raise ConfigError("Recipients must be a list of email strings or a comma-separated string.")
    validated: List[str] = []
    seen = set()
    for item in parts:
        addr = validate_email_str(item)
        key = addr.lower()
        if key not in seen:
            seen.add(key)
            validated.append(addr)
    return validated


def describe_weather_code(code: Optional[int]) -> Tuple[str, str]:
    """Map WMO weather code to (label, icon_kind)."""
    if code is None:
        return ("Unknown", "cloud")
    return WMO_CODES.get(int(code), (f"Weather code {code}", "cloud"))


def aqi_category(aqi: Optional[float]) -> str:
    """Map US AQI value to standard text category."""
    if aqi is None:
        return "Unavailable"
    val = float(aqi)
    if val <= 50:
        return "Good"
    if val <= 100:
        return "Moderate"
    if val <= 150:
        return "Unhealthy for Sensitive Groups"
    if val <= 200:
        return "Unhealthy"
    if val <= 300:
        return "Very Unhealthy"
    return "Hazardous"


def wind_direction_compass(degrees: Optional[float]) -> str:
    """Convert wind direction in degrees to 8-point compass label."""
    if degrees is None:
        return ""
    dirs = ["N", "NE", "E", "SE", "S", "SW", "W", "NW"]
    idx = int((float(degrees) + 22.5) // 45) % 8
    return dirs[idx]


def temp_unit_symbol(units: str) -> str:
    return "°F" if units == "imperial" else "°C"


def wind_unit_label(units: str) -> str:
    return "mph" if units == "imperial" else "km/h"


def precip_unit_label(units: str) -> str:
    return "in" if units == "imperial" else "mm"


class AppConfig:
    """Runtime configuration combining top-level defaults, env secrets, and settings.json."""

    def __init__(self, settings_path: Optional[Path] = None) -> None:
        self.lock = threading.RLock()
        self.settings_path = settings_path or SETTINGS_FILE

        self.location_name = str(LOCATION_NAME).strip()
        self.latitude = float(LATITUDE)
        self.longitude = float(LONGITUDE)
        self.units = str(UNITS).strip().lower()
        self.hours_ahead = int(HOURS_AHEAD)
        self.transport = [str(t).strip() for t in TRANSPORT if str(t).strip()]
        self.schedule_times = [str(t).strip() for t in SCHEDULE_TIMES]
        self.schedule_interval_minutes = int(SCHEDULE_INTERVAL_MINUTES)
        self.send_on_start = bool(SEND_ON_START)
        self.groq_model = str(GROQ_MODEL).strip()

        env_recipients = os.environ.get("EMAIL_RECIPIENT", "").strip()
        if env_recipients:
            self.recipients = [r.strip() for r in env_recipients.split(",") if r.strip()]
        else:
            self.recipients = [str(r).strip() for r in RECIPIENTS if str(r).strip()]

        # Secrets from environment variables only (never hardcoded, never logged)
        self.groq_api_key = os.environ.get("GROQ_API_KEY", "").strip()
        self.gmail_address = os.environ.get("GMAIL_ADDRESS", "").strip()
        self.gmail_app_password = os.environ.get("GMAIL_APP_PASSWORD", "").replace(" ", "").strip()

        self._load_runtime_overrides()
        self.validate()

    def _load_runtime_overrides(self) -> None:
        if not self.settings_path.exists():
            return
        try:
            data = json.loads(self.settings_path.read_text(encoding="utf-8"))
        except Exception as exc:
            raise ConfigError(f"Failed to read {self.settings_path.name}: {exc}") from exc
        if not isinstance(data, dict):
            raise ConfigError(f"{self.settings_path.name} must contain a JSON object.")
        if "schedule_times" in data and isinstance(data["schedule_times"], list):
            self.schedule_times = [str(x).strip() for x in data["schedule_times"]]
        if "schedule_interval_minutes" in data:
            self.schedule_interval_minutes = int(data["schedule_interval_minutes"])
        if "recipients" in data and isinstance(data["recipients"], list):
            self.recipients = [str(x).strip() for x in data["recipients"] if str(x).strip()]

    def validate(self) -> None:
        if not self.location_name:
            raise ConfigError("LOCATION_NAME must not be empty.")
        if not (-90.0 <= self.latitude <= 90.0):
            raise ConfigError(f"LATITUDE must be between -90 and 90 (got {self.latitude}).")
        if not (-180.0 <= self.longitude <= 180.0):
            raise ConfigError(f"LONGITUDE must be between -180 and 180 (got {self.longitude}).")
        if self.units not in ("metric", "imperial"):
            raise ConfigError(f"UNITS must be 'metric' or 'imperial' (got '{self.units}').")
        if not (1 <= self.hours_ahead <= 48):
            raise ConfigError(f"HOURS_AHEAD must be between 1 and 48 (got {self.hours_ahead}).")
        if self.schedule_interval_minutes < 0:
            raise ConfigError("SCHEDULE_INTERVAL_MINUTES cannot be negative.")
        self.schedule_times = sorted(list(dict.fromkeys(validate_time_str(t) for t in self.schedule_times)))
        if self.schedule_interval_minutes == 0 and not self.schedule_times:
            raise ConfigError("Provide at least one HH:MM entry in SCHEDULE_TIMES or set SCHEDULE_INTERVAL_MINUTES > 0.")
        if not self.groq_model:
            raise ConfigError("GROQ_MODEL must not be empty.")
        self.recipients = parse_recipients_input(self.recipients)
        if self.gmail_address:
            self.gmail_address = validate_email_str(self.gmail_address)

    def save_runtime_settings(self) -> None:
        with self.lock:
            payload = {
                "schedule_times": list(self.schedule_times),
                "schedule_interval_minutes": int(self.schedule_interval_minutes),
                "recipients": list(self.recipients),
            }
            self.settings_path.write_text(json.dumps(payload, indent=2) + "\n", encoding="utf-8")

    def update_schedule(self, schedule_times: Optional[List[str]], interval_minutes: Optional[int]) -> None:
        with self.lock:
            new_times = self.schedule_times if schedule_times is None else [validate_time_str(t) for t in schedule_times]
            new_times = sorted(list(dict.fromkeys(new_times)))
            new_interval = (
                self.schedule_interval_minutes
                if interval_minutes is None
                else int(interval_minutes)
            )
            if new_interval < 0:
                raise ConfigError("Interval minutes must be 0 or greater.")
            if new_interval == 0 and not new_times:
                raise ConfigError("At least one schedule time (HH:MM) is required when interval is 0.")
            self.schedule_times = new_times
            self.schedule_interval_minutes = new_interval
            self.save_runtime_settings()

    def update_recipients(self, raw_recipients: Any) -> None:
        with self.lock:
            parsed = parse_recipients_input(raw_recipients)
            self.recipients = parsed
            self.save_runtime_settings()

    def snapshot(self) -> Dict[str, Any]:
        with self.lock:
            return {
                "location_name": self.location_name,
                "latitude": self.latitude,
                "longitude": self.longitude,
                "units": self.units,
                "hours_ahead": self.hours_ahead,
                "transport": list(self.transport),
                "schedule_times": list(self.schedule_times),
                "schedule_interval_minutes": self.schedule_interval_minutes,
                "send_on_start": self.send_on_start,
                "groq_model": self.groq_model,
                "recipients": list(self.recipients),
                "groq_api_key_masked": mask_secret(self.groq_api_key),
                "gmail_address_masked": mask_secret(self.gmail_address),
                "gmail_app_password_masked": mask_secret(self.gmail_app_password),
                "settings_file": str(self.settings_path),
            }


# =============================================================================
# HTTP CLIENT WITH TIMEOUTS & RETRIES
# =============================================================================
def http_json(
    url: str,
    method: str = "GET",
    headers: Optional[Dict[str, str]] = None,
    payload: Optional[Dict[str, Any]] = None,
    timeout: float = 8.0,
    retries: int = 3,
) -> Dict[str, Any]:
    """Perform an HTTP JSON request with User-Agent, short timeout, and exponential backoff."""
    req_headers = {
        "User-Agent": USER_AGENT,
        "Accept": "application/json",
    }
    if headers:
        req_headers.update(headers)
    body_bytes: Optional[bytes] = None
    if payload is not None:
        body_bytes = json.dumps(payload).encode("utf-8")
        req_headers.setdefault("Content-Type", "application/json")

    last_error: Optional[Exception] = None
    for attempt in range(retries):
        req = urllib.request.Request(url, data=body_bytes, headers=req_headers, method=method)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                raw = resp.read().decode("utf-8")
                return json.loads(raw)
        except urllib.error.HTTPError as exc:
            err_body = ""
            try:
                err_body = exc.read().decode("utf-8", errors="replace")[:300]
            except Exception:
                pass
            if exc.code in (429, 500, 502, 503, 504) and attempt < retries - 1:
                last_error = RuntimeError(f"HTTP {exc.code}: {err_body or exc.reason}")
            else:
                raise RuntimeError(f"HTTP {exc.code} from {urllib.parse.urlparse(url).netloc}: {err_body or exc.reason}") from exc
        except (urllib.error.URLError, TimeoutError, socket.timeout, OSError, json.JSONDecodeError) as exc:
            last_error = exc
            if attempt >= retries - 1:
                break
        time.sleep(min(2.0, 0.4 * (2 ** attempt)))

    raise RuntimeError(f"Request failed after {retries} attempts: {last_error}")


# =============================================================================
# WEATHER & AIR QUALITY (OPEN-METEO)
# =============================================================================
def build_forecast_url(lat: float, lon: float, units: str) -> str:
    params = {
        "latitude": f"{lat:.4f}",
        "longitude": f"{lon:.4f}",
        "current": ",".join([
            "temperature_2m",
            "relative_humidity_2m",
            "apparent_temperature",
            "precipitation",
            "weather_code",
            "cloud_cover",
            "wind_speed_10m",
            "wind_direction_10m",
            "wind_gusts_10m",
            "surface_pressure",
            "visibility",
        ]),
        "hourly": ",".join([
            "temperature_2m",
            "precipitation_probability",
            "precipitation",
            "weather_code",
            "wind_speed_10m",
            "wind_gusts_10m",
            "uv_index",
            "visibility",
        ]),
        "daily": ",".join([
            "weather_code",
            "temperature_2m_max",
            "temperature_2m_min",
            "precipitation_probability_max",
            "precipitation_sum",
            "uv_index_max",
            "wind_speed_10m_max",
            "sunrise",
            "sunset",
        ]),
        "timezone": "auto",
        "forecast_days": "7",
        "temperature_unit": "fahrenheit" if units == "imperial" else "celsius",
        "wind_speed_unit": "mph" if units == "imperial" else "kmh",
        "precipitation_unit": "inch" if units == "imperial" else "mm",
    }
    return f"{OPEN_METEO_FORECAST_URL}?{urllib.parse.urlencode(params)}"


def build_aqi_url(lat: float, lon: float) -> str:
    params = {
        "latitude": f"{lat:.4f}",
        "longitude": f"{lon:.4f}",
        "current": "us_aqi,pm2_5,pm10,ozone",
        "timezone": "auto",
    }
    return f"{OPEN_METEO_AQI_URL}?{urllib.parse.urlencode(params)}"


def _safe_idx(seq: Any, idx: int, default: Any = None) -> Any:
    if isinstance(seq, list) and 0 <= idx < len(seq):
        return seq[idx]
    return default


def normalize_weather_bundle(
    location_name: str,
    country: str,
    lat: float,
    lon: float,
    units: str,
    hours_ahead: int,
    forecast_raw: Dict[str, Any],
    aqi_raw: Optional[Dict[str, Any]],
) -> Dict[str, Any]:
    """Convert raw Open-Meteo responses into a clean, consistent weather dictionary."""
    cur_raw = forecast_raw.get("current") or {}
    hourly_raw = forecast_raw.get("hourly") or {}
    daily_raw = forecast_raw.get("daily") or {}

    code = cur_raw.get("weather_code")
    cond_label, cond_icon = describe_weather_code(code)

    hourly_times = hourly_raw.get("time") or []
    cur_time_str = str(cur_raw.get("time") or "")
    start_idx = 0
    if cur_time_str and hourly_times:
        prefix = cur_time_str[:13]
        for idx, t in enumerate(hourly_times):
            if str(t).startswith(prefix) or str(t) >= cur_time_str:
                start_idx = idx
                break

    def build_hour_list(count: int) -> List[Dict[str, Any]]:
        rows: List[Dict[str, Any]] = []
        end_idx = min(len(hourly_times), start_idx + count)
        for i in range(start_idx, end_idx):
            h_code = _safe_idx(hourly_raw.get("weather_code"), i)
            h_label, h_icon = describe_weather_code(h_code)
            t_str = str(hourly_times[i])
            vis_m = _safe_idx(hourly_raw.get("visibility"), i)
            rows.append({
                "time": t_str,
                "hour": t_str[11:16] if len(t_str) >= 16 else t_str,
                "temperature": _safe_idx(hourly_raw.get("temperature_2m"), i),
                "precip_prob": _safe_idx(hourly_raw.get("precipitation_probability"), i),
                "precipitation": _safe_idx(hourly_raw.get("precipitation"), i),
                "weather_code": h_code,
                "condition": h_label,
                "icon": h_icon,
                "wind": _safe_idx(hourly_raw.get("wind_speed_10m"), i),
                "gusts": _safe_idx(hourly_raw.get("wind_gusts_10m"), i),
                "uv_index": _safe_idx(hourly_raw.get("uv_index"), i),
                "visibility_km": round(vis_m / 1000.0, 1) if isinstance(vis_m, (int, float)) else None,
            })
        return rows

    hourly_report = build_hour_list(hours_ahead)
    hourly_dashboard = build_hour_list(max(24, hours_ahead))

    daily_dates = daily_raw.get("time") or []
    daily_list: List[Dict[str, Any]] = []
    for i, d_str in enumerate(daily_dates):
        d_code = _safe_idx(daily_raw.get("weather_code"), i)
        d_label, d_icon = describe_weather_code(d_code)
        try:
            day_dt = datetime.strptime(str(d_str), "%Y-%m-%d")
            day_name = "Today" if i == 0 else day_dt.strftime("%a")
        except ValueError:
            day_name = str(d_str)
        sunrise = str(_safe_idx(daily_raw.get("sunrise"), i, ""))
        sunset = str(_safe_idx(daily_raw.get("sunset"), i, ""))
        daily_list.append({
            "date": str(d_str),
            "day": day_name,
            "weather_code": d_code,
            "condition": d_label,
            "icon": d_icon,
            "high": _safe_idx(daily_raw.get("temperature_2m_max"), i),
            "low": _safe_idx(daily_raw.get("temperature_2m_min"), i),
            "rain_chance_max": _safe_idx(daily_raw.get("precipitation_probability_max"), i),
            "rain_total": _safe_idx(daily_raw.get("precipitation_sum"), i),
            "uv_max": _safe_idx(daily_raw.get("uv_index_max"), i),
            "wind_max": _safe_idx(daily_raw.get("wind_speed_10m_max"), i),
            "sunrise": sunrise[11:16] if len(sunrise) >= 16 else sunrise,
            "sunset": sunset[11:16] if len(sunset) >= 16 else sunset,
        })

    today = daily_list[0] if daily_list else {}
    cur_vis_m = cur_raw.get("visibility")
    if cur_vis_m is None and hourly_report:
        cur_vis_km = hourly_report[0].get("visibility_km")
    else:
        cur_vis_km = round(cur_vis_m / 1000.0, 1) if isinstance(cur_vis_m, (int, float)) else None

    cur_uv = hourly_report[0].get("uv_index") if hourly_report else today.get("uv_max")

    aqi_block: Optional[Dict[str, Any]] = None
    if aqi_raw and isinstance(aqi_raw.get("current"), dict):
        aq_cur = aqi_raw["current"]
        us_aqi = aq_cur.get("us_aqi")
        aqi_block = {
            "us_aqi": us_aqi,
            "category": aqi_category(us_aqi),
            "pm2_5": aq_cur.get("pm2_5"),
            "pm10": aq_cur.get("pm10"),
            "ozone": aq_cur.get("ozone"),
        }

    return {
        "location": {
            "name": location_name,
            "country": country,
            "lat": lat,
            "lon": lon,
            "timezone": forecast_raw.get("timezone", "auto"),
            "timezone_abbr": forecast_raw.get("timezone_abbreviation", ""),
        },
        "units": units,
        "temp_unit": temp_unit_symbol(units),
        "wind_unit": wind_unit_label(units),
        "precip_unit": precip_unit_label(units),
        "current": {
            "time": cur_time_str,
            "temperature": cur_raw.get("temperature_2m"),
            "apparent_temperature": cur_raw.get("apparent_temperature"),
            "humidity": cur_raw.get("relative_humidity_2m"),
            "precipitation": cur_raw.get("precipitation"),
            "weather_code": code,
            "condition": cond_label,
            "icon": cond_icon,
            "cloud_cover": cur_raw.get("cloud_cover"),
            "wind": cur_raw.get("wind_speed_10m"),
            "wind_direction": wind_direction_compass(cur_raw.get("wind_direction_10m")),
            "gusts": cur_raw.get("wind_gusts_10m"),
            "pressure_hpa": cur_raw.get("surface_pressure"),
            "visibility_km": cur_vis_km,
            "uv_index": cur_uv,
            "high": today.get("high"),
            "low": today.get("low"),
        },
        "air_quality": aqi_block,
        "hourly": hourly_report,
        "hourly_dashboard": hourly_dashboard,
        "daily": daily_list,
    }


def fetch_weather_for_location(
    location_name: str,
    lat: float,
    lon: float,
    units: str = "metric",
    hours_ahead: int = 12,
    country: str = "",
) -> Dict[str, Any]:
    """Fetch forecast and air quality in parallel; AQI failure never blocks the report."""
    forecast_url = build_forecast_url(lat, lon, units)
    aqi_url = build_aqi_url(lat, lon)

    with ThreadPoolExecutor(max_workers=2) as pool:
        forecast_future = pool.submit(http_json, forecast_url)
        aqi_future = pool.submit(http_json, aqi_url)

        try:
            forecast_raw = forecast_future.result()
        except Exception as exc:
            raise WeatherFetchError(f"Failed to fetch Open-Meteo forecast for {location_name}: {exc}") from exc

        aqi_raw: Optional[Dict[str, Any]] = None
        try:
            aqi_raw = aqi_future.result()
        except Exception as exc:
            log_msg(f"Air quality fetch failed for {location_name} (continuing without AQI): {exc}", "WARN")

    return normalize_weather_bundle(
        location_name=location_name,
        country=country,
        lat=lat,
        lon=lon,
        units=units,
        hours_ahead=hours_ahead,
        forecast_raw=forecast_raw,
        aqi_raw=aqi_raw,
    )


def search_cities_geocoding(query: str, count: int = 6) -> List[Dict[str, Any]]:
    """Search cities using Open-Meteo Geocoding API."""
    q = query.strip()
    if not q:
        return []
    params = {"name": q, "count": str(count), "language": "en", "format": "json"}
    url = f"{OPEN_METEO_GEOCODE_URL}?{urllib.parse.urlencode(params)}"
    data = http_json(url, timeout=6.0, retries=2)
    results = data.get("results") or []
    cities: List[Dict[str, Any]] = []
    for item in results:
        if "latitude" not in item or "longitude" not in item:
            continue
        admin = item.get("admin1") or ""
        country = item.get("country") or ""
        subtitle = ", ".join(p for p in [admin, country] if p)
        cities.append({
            "name": item.get("name") or q,
            "country": subtitle or country,
            "lat": float(item["latitude"]),
            "lon": float(item["longitude"]),
        })
    return cities


# =============================================================================
# GROQ LLM ADVICE & MODEL CHECK
# =============================================================================
def _build_advice_prompt_data(weather: Dict[str, Any], transport: List[str]) -> Dict[str, Any]:
    return {
        "location": weather["location"],
        "units": {
            "system": weather["units"],
            "temperature": weather["temp_unit"],
            "wind": weather["wind_unit"],
            "precipitation": weather["precip_unit"],
        },
        "current": weather["current"],
        "air_quality": weather["air_quality"],
        "today": weather["daily"][0] if weather["daily"] else {},
        "next_hours": [
            {
                "hour": h["hour"],
                "temp": h["temperature"],
                "condition": h["condition"],
                "rain_prob_pct": h["precip_prob"],
                "precip": h["precipitation"],
                "wind": h["wind"],
                "gusts": h["gusts"],
                "uv": h["uv_index"],
                "visibility_km": h["visibility_km"],
            }
            for h in weather["hourly"]
        ],
        "transport_modes": transport,
    }


def fetch_groq_advice(weather: Dict[str, Any], config: AppConfig) -> Dict[str, Any]:
    """Call Groq chat completions with JSON output. Never raises; returns fallback on failure."""
    if not config.groq_api_key:
        return {
            "available": False,
            "note": "Advice unavailable (GROQ_API_KEY is not configured).",
            "headline": f"Weather update for {weather['location']['name']}",
            "items": [],
        }

    prompt_data = _build_advice_prompt_data(weather, config.transport)
    transport_desc = ", ".join(config.transport) if config.transport else "walking"
    system_prompt = (
        "You are a concise, practical weather advisor. Use ONLY the supplied JSON weather data. "
        "Do not invent measurements or facts. Return ONLY valid JSON with these keys: "
        '"headline" (string, max 14 words), '
        '"summary" (1 concise sentence summarizing the weather period), '
        '"umbrella" (practical umbrella advice under 20 words), '
        '"recommended_mode" (which transport mode is best and why, under 18 words), '
        '"clothing" (practical clothing and sun gear advice under 22 words), '
        '"health" (heat/UV/AQI health guidance under 28 words), '
        '"best_time" (best time window to go out and why, under 18 words), '
        f'"transport_advice" (object with one key per mode in [{transport_desc}], each under 22 words; '
        "for car cover wet roads, visibility, fog, wind; for bike cover rain, gusts, grip, heat/UV), "
        '"precautions" (array of 5 short plain-text action strings, each under 8 words), and '
        '"items" (array of 5 to 7 objects, each with "topic", "advice", "priority" where priority is '
        '"Important" for notable hazards or "Normal" otherwise; each advice under 25 words). '
        "Plain text only, NO emojis anywhere."
    )
    payload = {
        "model": config.groq_model,
        "temperature": 0.2,
        "response_format": {"type": "json_object"},
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": json.dumps(prompt_data)},
        ],
    }

    try:
        resp = http_json(
            GROQ_CHAT_URL,
            method="POST",
            headers={"Authorization": f"Bearer {config.groq_api_key}"},
            payload=payload,
            timeout=12.0,
            retries=2,
        )
        content = resp["choices"][0]["message"]["content"]
        parsed = json.loads(content)
        headline = strip_emojis(parsed.get("headline") or f"Weather update for {weather['location']['name']}")
        raw_items = parsed.get("items") or []
        items: List[Dict[str, str]] = []
        for entry in raw_items:
            if not isinstance(entry, dict):
                continue
            topic = strip_emojis(entry.get("topic") or "General")
            advice_text = strip_emojis(entry.get("advice") or "")
            if not advice_text:
                continue
            prio_raw = strip_emojis(entry.get("priority") or "Normal").lower()
            priority = "Important" if "important" in prio_raw or "high" in prio_raw else "Normal"
            items.append({"topic": topic, "advice": advice_text, "priority": priority})

        raw_transport = parsed.get("transport_advice") if isinstance(parsed.get("transport_advice"), dict) else {}
        transport_map: Dict[str, str] = {}
        for mode in config.transport:
            val = raw_transport.get(mode) or raw_transport.get(mode.lower()) or raw_transport.get(mode.capitalize())
            if not val:
                hit = next((it["advice"] for it in items if mode.lower() in it["topic"].lower()), "")
                val = hit
            if val:
                transport_map[mode] = strip_emojis(val)

        guidance = {
            "summary": strip_emojis(parsed.get("summary") or headline),
            "umbrella": strip_emojis(
                parsed.get("umbrella")
                or next((it["advice"] for it in items if "umbrella" in it["topic"].lower() or "rain" in it["topic"].lower()), "")
            ),
            "transport": transport_map,
            "recommended_mode": strip_emojis(parsed.get("recommended_mode") or ""),
            "clothing": strip_emojis(
                parsed.get("clothing")
                or next((it["advice"] for it in items if "cloth" in it["topic"].lower()), "")
            ),
            "health": strip_emojis(
                parsed.get("health")
                or next((it["advice"] for it in items if "health" in it["topic"].lower() or "sun" in it["topic"].lower() or "air" in it["topic"].lower()), "")
            ),
            "best_time": strip_emojis(
                parsed.get("best_time")
                or next((it["advice"] for it in items if "best time" in it["topic"].lower()), "")
            ),
        }

        if not items:
            # Build items list from structured guidance if model omitted items
            for k, label in [("umbrella", "Umbrella"), ("clothing", "Clothing"), ("health", "Sun & Air Quality"), ("best_time", "Best Time to Go Out")]:
                if guidance[k]:
                    items.append({"topic": label, "advice": guidance[k], "priority": "Normal"})
            for mode, val in transport_map.items():
                items.append({"topic": mode.capitalize(), "advice": val, "priority": "Normal"})
        if not items:
            raise ValueError("Groq returned empty advice items.")

        raw_prec = parsed.get("precautions") or []
        precautions = [strip_emojis(p) for p in raw_prec if strip_emojis(p)][:5]
        return {
            "available": True,
            "note": "",
            "headline": headline,
            "items": items[:7],
            "guidance": guidance,
            "precautions": precautions,
        }
    except Exception as exc:
        log_msg(f"Groq advice failed (sending fallback report): {exc}", "WARN")
        return {
            "available": False,
            "note": f"Advice unavailable ({exc}).",
            "headline": f"Weather update for {weather['location']['name']}",
            "items": [],
            "guidance": {},
            "precautions": [],
        }


def check_groq_models(config: AppConfig) -> Dict[str, Any]:
    """List available Groq models and confirm whether GROQ_MODEL exists."""
    if not config.groq_api_key:
        return {
            "ok": False,
            "configured_model": config.groq_model,
            "configured_found": False,
            "models": [],
            "error": "GROQ_API_KEY is not set in environment variables.",
        }
    try:
        resp = http_json(
            GROQ_MODELS_URL,
            method="GET",
            headers={"Authorization": f"Bearer {config.groq_api_key}"},
            timeout=8.0,
            retries=2,
        )
        models = sorted(
            [str(m["id"]) for m in (resp.get("data") or []) if isinstance(m, dict) and m.get("id")]
        )
        found = config.groq_model in models
        return {
            "ok": True,
            "configured_model": config.groq_model,
            "configured_found": found,
            "models": models,
            "error": "" if found else f"Configured model '{config.groq_model}' was not found in available models.",
        }
    except Exception as exc:
        return {
            "ok": False,
            "configured_model": config.groq_model,
            "configured_found": False,
            "models": [],
            "error": f"Failed to query Groq models: {exc}",
        }


# =============================================================================
# REPORT FORMATTING (PLAIN TEXT & INLINE-STYLED HTML) & GMAIL SMTP
# =============================================================================
def _fmt_num(val: Any, decimals: int = 0, suffix: str = "") -> str:
    if val is None:
        return "N/A"
    if isinstance(val, (int, float)):
        if decimals == 0:
            return f"{round(val)}{suffix}"
        return f"{val:.{decimals}f}{suffix}"
    return f"{val}{suffix}"


def _format_subject_time(cur_time_str: str) -> str:
    if cur_time_str:
        for fmt in ("%Y-%m-%dT%H:%M", "%Y-%m-%d %H:%M"):
            try:
                return datetime.strptime(cur_time_str[:16], fmt).strftime("%a %d %b %H:%M")
            except ValueError:
                pass
    return datetime.now().strftime("%a %d %b %H:%M")


def build_email_report(weather: Dict[str, Any], advice: Dict[str, Any]) -> Dict[str, str]:
    """Build subject, plain-text Weather Briefing, and muted-grey inline-CSS HTML email report."""
    loc = weather["location"]
    cur = weather["current"]
    aq = weather.get("air_quality")
    today = weather["daily"][0] if weather.get("daily") else {}
    tu = weather["temp_unit"]
    tu_plain = "F" if weather["units"] == "imperial" else "C"
    wu = weather["wind_unit"]
    pu = weather["precip_unit"]

    loc_name = strip_emojis(loc["name"])
    cond = strip_emojis(cur["condition"])
    temp_short = _fmt_num(cur["temperature"], 0, tu)
    time_label = _format_subject_time(cur.get("time", ""))

    subject = strip_emojis(f"Weather - {loc_name} - {temp_short}, {cond} - {time_label}")

    observed_str = str(cur.get("time") or "").replace("T", " ")[:16] or datetime.now().strftime("%Y-%m-%d %H:%M")
    tz_id = str(loc.get("timezone") or "")
    tz_abbr = "IST" if tz_id in ("Asia/Kolkata", "Asia/Calcutta") else strip_emojis(loc.get("timezone_abbr") or datetime.now().astimezone().tzname() or "")
    generated_str = datetime.now().strftime("%Y-%m-%d %H:%M:%S") + (f" {tz_abbr}" if tz_abbr else "")
    coords_str = f"{loc['lat']:.4f}, {loc['lon']:.4f}"

    if aq and aq.get("us_aqi") is not None:
        aqi_str = (
            f"US AQI {_fmt_num(aq['us_aqi'], 0)} ({aq['category']}), "
            f"PM2.5 {_fmt_num(aq.get('pm2_5'), 1)}, PM10 {_fmt_num(aq.get('pm10'), 1)}"
        )
    else:
        aqi_str = "Unavailable"

    wind_dir = f" {cur['wind_direction']}" if cur.get("wind_direction") else ""
    wind_line = f"{_fmt_num(cur['wind'], 0, ' ' + wu)}{wind_dir}, gusts {_fmt_num(cur['gusts'], 0, ' ' + wu)}"
    pressure_line = _fmt_num(cur.get("pressure_hpa"), 0, " hPa")

    current_rows = [
        ("Condition", cond),
        ("Temperature", f"{_fmt_num(cur['temperature'], 1, ' ' + tu_plain)} (feels like {_fmt_num(cur['apparent_temperature'], 1, ' ' + tu_plain)})"),
        ("Humidity", _fmt_num(cur["humidity"], 0, " %")),
        ("Rain now", _fmt_num(cur["precipitation"], 1, " " + pu)),
        ("Cloud cover", _fmt_num(cur["cloud_cover"], 0, " %")),
        ("Wind", wind_line),
        ("Pressure", pressure_line),
        ("Air quality", aqi_str),
    ]

    today_rows = [
        ("Outlook", strip_emojis(today.get("condition") or cond)),
        ("High / Low", f"{_fmt_num(today.get('high'), 1, ' ' + tu_plain)} / {_fmt_num(today.get('low'), 1, ' ' + tu_plain)}"),
        ("Rain chance (max) / total", f"{_fmt_num(today.get('rain_chance_max'), 0, ' %')} / {_fmt_num(today.get('rain_total'), 1, ' ' + pu)}"),
        ("UV index (max)", _fmt_num(today.get("uv_max"), 1)),
        ("Max wind", _fmt_num(today.get("wind_max"), 0, " " + wu)),
        ("Sunrise / Sunset", f"{today.get('sunrise') or 'N/A'} / {today.get('sunset') or 'N/A'}"),
    ]

    guidance_rows: List[Tuple[str, str, str]] = []
    precautions_list: List[str] = list(advice.get("precautions") or [])
    if advice.get("available"):
        g = advice.get("guidance") or {}
        items = advice.get("items") or []
        prio_lookup = {it["topic"].lower(): it.get("priority", "Normal") for it in items}

        def _prio_for(label: str) -> str:
            for k, v in prio_lookup.items():
                if label.lower() in k or k in label.lower():
                    return v
            return "Normal"

        if g.get("summary"):
            guidance_rows.append(("Summary", "Normal", strip_emojis(g["summary"])))
        if g.get("umbrella"):
            guidance_rows.append(("Umbrella", _prio_for("umbrella"), strip_emojis(g["umbrella"])))
        for mode, text in (g.get("transport") or {}).items():
            guidance_rows.append((mode.capitalize(), _prio_for(mode), strip_emojis(text)))
        if g.get("recommended_mode"):
            guidance_rows.append(("Recommended mode", "Normal", strip_emojis(g["recommended_mode"])))
        if g.get("clothing"):
            guidance_rows.append(("Clothing", _prio_for("clothing"), strip_emojis(g["clothing"])))
        if g.get("health"):
            guidance_rows.append(("Health", _prio_for("health"), strip_emojis(g["health"])))
        if g.get("best_time"):
            guidance_rows.append(("Best time to go out", _prio_for("best time"), strip_emojis(g["best_time"])))

        if not guidance_rows and items:
            for it in items:
                guidance_rows.append((strip_emojis(it["topic"]), it.get("priority", "Normal"), strip_emojis(it["advice"])))

    # Plain text Weather Briefing
    text_lines = [
        "Weather Briefing",
        f"{loc_name} ({coords_str})",
        f"Observed {observed_str}  |  Generated {generated_str}",
        "",
        "Current conditions",
    ]
    for k, v in current_rows:
        text_lines.append(f"{k}\t{v}")

    text_lines.extend(["", "Today"])
    for k, v in today_rows:
        text_lines.append(f"{k}\t{v}")

    text_lines.extend([
        "",
        f"Next {len(weather['hourly'])} hours",
        "Time\tCondition\tTemp\tRain chance\tRain\tWind\tVisibility",
    ])
    for h in weather["hourly"]:
        vis_str = _fmt_num(h.get("visibility_km"), 1, " km") if h.get("visibility_km") is not None else "N/A"
        text_lines.append(
            f"{h['hour']}\t{strip_emojis(h['condition'])}\t{_fmt_num(h['temperature'], 1, ' ' + tu_plain)}\t"
            f"{_fmt_num(h['precip_prob'], 0, ' %')}\t{_fmt_num(h['precipitation'], 1, ' ' + pu)}\t"
            f"{_fmt_num(h['wind'], 0, ' ' + wu)}\t{vis_str}"
        )

    text_lines.extend(["", "Travel guidance"])
    if advice.get("available") and guidance_rows:
        for topic, prio, rec in guidance_rows:
            prio_tag = " [Important]" if prio == "Important" else ""
            text_lines.append(f"{topic}{prio_tag}\t{rec}")
    else:
        text_lines.append(f"Note\t{strip_emojis(advice.get('note') or 'Advice unavailable.')}")

    if precautions_list:
        text_lines.extend(["", "Precautions"])
        for idx, p_item in enumerate(precautions_list, start=1):
            text_lines.append(f"{idx}\t{strip_emojis(p_item)}")

    text_body = "\n".join(text_lines)

    # HTML report (inline styles only, muted greys, light borders, no emojis, no high-contrast colors)
    e = html.escape
    th_style = (
        "text-align:left;padding:8px 10px;border:1px solid #d5d8dc;background-color:#f2f4f5;"
        "color:#374151;font-size:12px;font-weight:600;"
    )
    td_style = (
        "padding:7px 10px;border:1px solid #e2e5e8;color:#374151;font-size:13px;vertical-align:top;"
    )
    table_style = "width:100%;border-collapse:collapse;margin:8px 0 20px 0;background-color:#ffffff;"
    h2_style = "margin:18px 0 6px 0;font-size:15px;font-weight:600;color:#374151;"

    current_html = "".join(
        f'<tr><td style="{td_style}width:36%;color:#4b5563;background-color:#fafafa;">{e(k)}</td>'
        f'<td style="{td_style}">{e(v)}</td></tr>'
        for k, v in current_rows
    )
    today_html = "".join(
        f'<tr><td style="{td_style}width:36%;color:#4b5563;background-color:#fafafa;">{e(k)}</td>'
        f'<td style="{td_style}">{e(v)}</td></tr>'
        for k, v in today_rows
    )

    hourly_html_rows = "".join(
        f"<tr>"
        f'<td style="{td_style}">{e(h["hour"])}</td>'
        f'<td style="{td_style}">{e(strip_emojis(h["condition"]))}</td>'
        f'<td style="{td_style}">{e(_fmt_num(h["temperature"], 1, " " + tu_plain))}</td>'
        f'<td style="{td_style}">{e(_fmt_num(h["precip_prob"], 0, " %"))}</td>'
        f'<td style="{td_style}">{e(_fmt_num(h["precipitation"], 1, " " + pu))}</td>'
        f'<td style="{td_style}">{e(_fmt_num(h["wind"], 0, " " + wu))}</td>'
        f'<td style="{td_style}">{e(_fmt_num(h.get("visibility_km"), 1, " km"))}</td>'
        f"</tr>"
        for h in weather["hourly"]
    )

    if advice.get("available") and guidance_rows:
        advice_html_rows = "".join(
            f"<tr>"
            f'<td style="{td_style}width:24%;font-weight:600;">{e(topic)}</td>'
            f'<td style="{td_style}width:14%;">{e("Important" if prio == "Important" else "Normal")}</td>'
            f'<td style="{td_style}">{e(rec)}</td>'
            f"</tr>"
            for topic, prio, rec in guidance_rows
        )
    else:
        note_text = strip_emojis(advice.get("note") or "Advice unavailable.")
        advice_html_rows = (
            f'<tr><td colspan="3" style="{td_style}color:#4b5563;">{e(note_text)}</td></tr>'
        )

    precautions_section = ""
    if precautions_list:
        prec_rows = "".join(
            f'<tr><td style="{td_style}width:10%;color:#4b5563;background-color:#fafafa;">{idx}</td>'
            f'<td style="{td_style}">{e(strip_emojis(p_item))}</td></tr>'
            for idx, p_item in enumerate(precautions_list, start=1)
        )
        precautions_section = f"""
    <h2 style="{h2_style}">Precautions</h2>
    <table style="{table_style}">
      <tbody>{prec_rows}</tbody>
    </table>"""

    html_body = f"""<!DOCTYPE html>
<html lang="en">
<head><meta charset="utf-8"><title>{e(subject)}</title></head>
<body style="margin:0;padding:18px;background-color:#f6f7f8;font-family:Arial,Helvetica,sans-serif;color:#374151;">
  <div style="max-width:680px;margin:0 auto;background-color:#ffffff;border:1px solid #d5d8dc;padding:20px;">
    <h1 style="margin:0 0 4px 0;font-size:18px;font-weight:600;color:#2f3742;">Weather Briefing</h1>
    <p style="margin:0 0 4px 0;font-size:14px;font-weight:600;color:#374151;">{e(loc_name)} ({e(coords_str)})</p>
    <p style="margin:0 0 14px 0;font-size:12px;color:#4b5563;">Observed {e(observed_str)} &nbsp;|&nbsp; Generated {e(generated_str)}</p>

    <h2 style="{h2_style}">Current Conditions</h2>
    <table style="{table_style}">
      <thead>
        <tr>
          <th style="{th_style}">Metric</th>
          <th style="{th_style}">Reading</th>
        </tr>
      </thead>
      <tbody>{current_html}</tbody>
    </table>

    <h2 style="{h2_style}">Today</h2>
    <table style="{table_style}">
      <tbody>{today_html}</tbody>
    </table>

    <h2 style="{h2_style}">Next {len(weather['hourly'])} Hours</h2>
    <table style="{table_style}">
      <thead>
        <tr>
          <th style="{th_style}">Time</th>
          <th style="{th_style}">Condition</th>
          <th style="{th_style}">Temp</th>
          <th style="{th_style}">Rain chance</th>
          <th style="{th_style}">Rain</th>
          <th style="{th_style}">Wind</th>
          <th style="{th_style}">Visibility</th>
        </tr>
      </thead>
      <tbody>{hourly_html_rows}</tbody>
    </table>

    <h2 style="{h2_style}">Travel Guidance</h2>
    <table style="{table_style}">
      <thead>
        <tr>
          <th style="{th_style}">Topic</th>
          <th style="{th_style}">Priority</th>
          <th style="{th_style}">Guidance</th>
        </tr>
      </thead>
      <tbody>{advice_html_rows}</tbody>
    </table>{precautions_section}
  </div>
</body>
</html>"""

    return {"subject": subject, "text": text_body, "html": html_body}


def _default_smtp_factory(host: str, port: int) -> smtplib.SMTP_SSL:
    context = ssl.create_default_context()
    return smtplib.SMTP_SSL(host, port, timeout=15, context=context)


def send_email_report(
    subject: str,
    text_body: str,
    html_body: str,
    config: AppConfig,
    smtp_factory: Optional[Callable[[str, int], Any]] = None,
) -> None:
    """Send multipart email via Gmail SMTP_SSL port 465 with up to 3 retries."""
    if not config.gmail_address:
        raise EmailSendError("GMAIL_ADDRESS environment variable is not set.")
    if not config.gmail_app_password:
        raise EmailSendError("GMAIL_APP_PASSWORD environment variable is not set.")
    if not config.recipients:
        raise EmailSendError("No email recipients configured (set EMAIL_RECIPIENT or add recipients).")

    msg = MIMEMultipart("alternative")
    msg["Subject"] = subject
    msg["From"] = config.gmail_address
    msg["To"] = ", ".join(config.recipients)
    msg["Date"] = email.utils.formatdate(localtime=True)
    msg.attach(MIMEText(text_body, "plain", "utf-8"))
    msg.attach(MIMEText(html_body, "html", "utf-8"))

    factory = smtp_factory or _default_smtp_factory
    password = config.gmail_app_password.replace(" ", "").strip()

    last_exc: Optional[Exception] = None
    for attempt in range(3):
        try:
            with factory(GMAIL_SMTP_HOST, GMAIL_SMTP_PORT) as server:
                server.login(config.gmail_address, password)
                server.sendmail(config.gmail_address, config.recipients, msg.as_string())
            return
        except smtplib.SMTPAuthenticationError as exc:
            raise EmailSendError(
                "Gmail authentication failed. Check GMAIL_ADDRESS and verify GMAIL_APP_PASSWORD "
                "is a valid 16-character Google App Password (with 2-Step Verification enabled)."
            ) from exc
        except (smtplib.SMTPException, OSError, TimeoutError) as exc:
            last_exc = exc
            if attempt < 2:
                time.sleep(1.0 * (attempt + 1))

    raise EmailSendError(f"Failed to send email after 3 attempts: {last_exc}")


def test_gmail_login(
    config: AppConfig,
    smtp_factory: Optional[Callable[[str, int], Any]] = None,
) -> Dict[str, Any]:
    """Log into Gmail SMTP_SSL and quit without sending an email."""
    if not config.gmail_address:
        return {"ok": False, "error": "GMAIL_ADDRESS environment variable is not set."}
    if not config.gmail_app_password:
        return {"ok": False, "error": "GMAIL_APP_PASSWORD environment variable is not set."}

    factory = smtp_factory or _default_smtp_factory
    password = config.gmail_app_password.replace(" ", "").strip()
    try:
        server = factory(GMAIL_SMTP_HOST, GMAIL_SMTP_PORT)
        try:
            server.login(config.gmail_address, password)
        finally:
            try:
                server.quit()
            except Exception:
                pass
        return {"ok": True, "message": f"Gmail login succeeded for {config.gmail_address}."}
    except smtplib.SMTPAuthenticationError:
        return {
            "ok": False,
            "error": (
                "Gmail authentication failed. Check GMAIL_ADDRESS and ensure GMAIL_APP_PASSWORD "
                "is a valid 16-character Google App Password."
            ),
        }
    except Exception as exc:
        return {"ok": False, "error": f"Gmail connection failed: {exc}"}


def run_report_pipeline(
    config: AppConfig,
    send_email: bool = True,
    save_preview: bool = False,
    smtp_factory: Optional[Callable[[str, int], Any]] = None,
) -> Dict[str, Any]:
    """Execute weather fetch -> Groq advice -> build report -> optional send."""
    with config.lock:
        loc_name = config.location_name
        lat = config.latitude
        lon = config.longitude
        units = config.units
        hours_ahead = config.hours_ahead

    weather = fetch_weather_for_location(
        location_name=loc_name,
        lat=lat,
        lon=lon,
        units=units,
        hours_ahead=hours_ahead,
    )
    advice = fetch_groq_advice(weather, config)
    report = build_email_report(weather, advice)

    if save_preview:
        PREVIEW_FILE.write_text(report["html"], encoding="utf-8")

    if send_email:
        send_email_report(report["subject"], report["text"], report["html"], config, smtp_factory=smtp_factory)

    return {
        "ok": True,
        "weather": weather,
        "advice": advice,
        "subject": report["subject"],
        "text": report["text"],
        "html": report["html"],
        "advice_available": advice["available"],
        "advice_note": advice["note"],
        "recipients": list(config.recipients),
    }


# =============================================================================
# WALL-CLOCK SCHEDULER
# =============================================================================
def compute_next_run(
    now: datetime,
    schedule_times: List[str],
    interval_minutes: int,
) -> datetime:
    """Compute next wall-clock execution time from interval or HH:MM schedule times."""
    if interval_minutes > 0:
        return now + timedelta(minutes=interval_minutes)

    candidates: List[datetime] = []
    for t_str in schedule_times:
        valid = validate_time_str(t_str)
        hour, minute = int(valid[:2]), int(valid[3:])
        dt = now.replace(hour=hour, minute=minute, second=0, microsecond=0)
        if dt <= now:
            dt += timedelta(days=1)
        candidates.append(dt)
    if not candidates:
        raise ConfigError("No schedule times configured.")
    return min(candidates)


class WeatherScheduler:
    """Background wall-clock scheduler (safe across laptop sleep)."""

    def __init__(self, config: AppConfig, runner: Callable[[], Dict[str, Any]]) -> None:
        self.config = config
        self.runner = runner
        self._lock = threading.RLock()
        self._wake = threading.Event()
        self._thread: Optional[threading.Thread] = None
        self._running = False
        self._next_run: Optional[datetime] = None
        self._last_run: Optional[datetime] = None
        self._last_status: str = "Idle"
        self._last_error: str = ""

    def start(self, run_immediately: bool = False) -> None:
        with self._lock:
            if self._running:
                return
            self._running = True
            self._wake.clear()
            self._recalculate_next_run_locked()
            self._thread = threading.Thread(
                target=self._loop,
                args=(run_immediately,),
                name="SkylineScheduler",
                daemon=True,
            )
            self._thread.start()

    def stop(self) -> None:
        thread: Optional[threading.Thread]
        with self._lock:
            if not self._running:
                return
            self._running = False
            self._next_run = None
            self._wake.set()
            thread = self._thread
        if thread and thread.is_alive() and threading.current_thread() is not thread:
            thread.join(timeout=3.0)

    def refresh_schedule(self) -> None:
        with self._lock:
            if self._running:
                self._recalculate_next_run_locked()
                self._wake.set()

    def _recalculate_next_run_locked(self) -> None:
        with self.config.lock:
            times = list(self.config.schedule_times)
            interval = self.config.schedule_interval_minutes
        self._next_run = compute_next_run(datetime.now(), times, interval)

    def _execute_once(self) -> None:
        try:
            res = self.runner()
            with self._lock:
                self._last_run = datetime.now()
                self._last_status = f"Sent: {res.get('subject', 'Report sent')}"
                self._last_error = ""
        except Exception as exc:
            log_msg(f"Scheduled report failed: {exc}", "ERROR")
            with self._lock:
                self._last_run = datetime.now()
                self._last_status = "Last run failed"
                self._last_error = str(exc)

    def _loop(self, run_immediately: bool) -> None:
        if run_immediately:
            self._execute_once()
            with self._lock:
                if self._running:
                    self._recalculate_next_run_locked()

        while True:
            with self._lock:
                if not self._running:
                    break
                target = self._next_run
                if target is None:
                    self._recalculate_next_run_locked()
                    target = self._next_run

            now = datetime.now()
            if target is not None and now >= target:
                self._execute_once()
                with self._lock:
                    if self._running:
                        self._recalculate_next_run_locked()
                continue

            remaining = (target - now).total_seconds() if target else 15.0
            # Poll wall-clock every 15s max so waking from laptop sleep triggers promptly
            self._wake.wait(timeout=max(0.2, min(remaining, 15.0)))
            self._wake.clear()

    def status(self) -> Dict[str, Any]:
        with self._lock, self.config.lock:
            next_str = self._next_run.strftime("%H:%M") if self._next_run else None
            next_iso = self._next_run.isoformat(timespec="seconds") if self._next_run else None
            last_iso = self._last_run.isoformat(timespec="seconds") if self._last_run else None
            return {
                "running": self._running,
                "next_run": next_iso,
                "next_run_display": next_str,
                "last_run": last_iso,
                "last_status": self._last_status,
                "last_error": self._last_error,
                "schedule_times": list(self.config.schedule_times),
                "schedule_interval_minutes": self.config.schedule_interval_minutes,
                "recipients": list(self.config.recipients),
                "location_name": self.config.location_name,
                "units": self.config.units,
            }


# =============================================================================
# LOCAL DASHBOARD HTML (EMBEDDED SINGLE-STRING UI)
# =============================================================================
DASHBOARD_HTML = r"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>Skyline Weather Agent</title>
  <link rel="preconnect" href="https://fonts.googleapis.com">
  <link rel="preconnect" href="https://fonts.gstatic.com" crossorigin>
  <link href="https://fonts.googleapis.com/css2?family=Nunito:wght@400;600;700;800&display=swap" rel="stylesheet">
  <style>
    :root {
      --bg-gradient: linear-gradient(135deg, #6fdcd9 0%, #b4efeb 52%, #e3fbf8 100%);
      --glass-bg: rgba(255, 255, 255, 0.72);
      --glass-fallback: rgba(244, 253, 252, 0.94);
      --glass-border: rgba(255, 255, 255, 0.8);
      --tile-bg: rgba(255, 255, 255, 0.54);
      --tile-border: rgba(11, 111, 120, 0.14);
      --text-primary: #06353f;
      --text-secondary: #24545f;
      --accent: #0b6f78;
      --accent-hover: #085860;
      --accent-text: #ffffff;
      --shadow-card: 0 14px 34px rgba(6, 53, 63, 0.10);
      --shadow-soft: 0 6px 18px rgba(6, 53, 63, 0.08);
      --danger: #9e2a2b;
      --danger-bg: rgba(158, 42, 43, 0.10);
      --orb-1: rgba(255, 255, 255, 0.48);
      --orb-2: rgba(11, 111, 120, 0.16);
      --radius-card: 24px;
      --focus-ring: 0 0 0 3px rgba(11, 111, 120, 0.45);
    }

    @media (prefers-color-scheme: dark) {
      :root {
        --bg-gradient: linear-gradient(135deg, #06323a 0%, #093039 50%, #0b2d37 100%);
        --glass-bg: rgba(12, 54, 64, 0.72);
        --glass-fallback: rgba(12, 54, 64, 0.96);
        --glass-border: rgba(95, 216, 223, 0.22);
        --tile-bg: rgba(8, 39, 47, 0.65);
        --tile-border: rgba(95, 216, 223, 0.20);
        --text-primary: #e8fcff;
        --text-secondary: #b7e5eb;
        --accent: #5fd8df;
        --accent-hover: #7de2e8;
        --accent-text: #04252b;
        --shadow-card: 0 16px 38px rgba(0, 0, 0, 0.36);
        --shadow-soft: 0 6px 18px rgba(0, 0, 0, 0.28);
        --danger: #ff9e9e;
        --danger-bg: rgba(255, 110, 110, 0.14);
        --orb-1: rgba(95, 216, 223, 0.14);
        --orb-2: rgba(26, 136, 146, 0.20);
        --focus-ring: 0 0 0 3px rgba(95, 216, 223, 0.65);
      }
    }

    *, *::before, *::after {
      box-sizing: border-box;
    }

    [hidden] {
      display: none !important;
    }

    html, body {
      margin: 0;
      padding: 0;
      min-height: 100%;
      font-family: 'Nunito', system-ui, -apple-system, 'Segoe UI', Roboto, sans-serif;
      background: var(--bg-gradient);
      background-attachment: fixed;
      color: var(--text-primary);
      line-height: 1.45;
      -webkit-font-smoothing: antialiased;
    }

    .bg-orbs {
      position: fixed;
      inset: 0;
      overflow: hidden;
      pointer-events: none;
      z-index: 0;
    }

    .orb {
      position: absolute;
      border-radius: 50%;
      filter: blur(46px);
    }

    .orb-1 {
      width: 360px;
      height: 360px;
      background: var(--orb-1);
      top: -90px;
      left: -80px;
    }

    .orb-2 {
      width: 420px;
      height: 420px;
      background: var(--orb-2);
      bottom: -120px;
      right: -100px;
    }

    .orb-3 {
      width: 260px;
      height: 260px;
      background: var(--orb-1);
      top: 42%;
      left: 52%;
    }

    .page-shell {
      position: relative;
      z-index: 1;
      max-width: 1240px;
      margin: 0 auto;
      padding: 20px 18px 44px;
    }

    .dashboard-grid {
      display: grid;
      grid-template-columns: repeat(12, minmax(0, 1fr));
      gap: 18px;
    }

    .glass-card {
      background: var(--glass-bg);
      border: 1px solid var(--glass-border);
      border-radius: var(--radius-card);
      box-shadow: var(--shadow-card);
      backdrop-filter: blur(14px);
      -webkit-backdrop-filter: blur(14px);
      padding: 22px;
      min-width: 0;
      transition: transform 0.22s ease, box-shadow 0.22s ease;
    }

    @supports not (backdrop-filter: blur(1px)) {
      .glass-card {
        background: var(--glass-fallback);
      }
    }

    .glass-card:hover {
      transform: translateY(-2px);
    }

    .app-header {
      grid-column: 1 / -1;
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      padding: 16px 22px;
    }

    .brand-wrap {
      display: flex;
      align-items: center;
      gap: 12px;
      min-width: 0;
    }

    .brand-wrap > div {
      min-width: 0;
    }

    .brand-badge {
      width: 42px;
      height: 42px;
      border-radius: 14px;
      background: var(--accent);
      color: var(--accent-text);
      display: grid;
      place-items: center;
      font-weight: 800;
      font-size: 18px;
      box-shadow: var(--shadow-soft);
      flex-shrink: 0;
    }

    .brand-title {
      margin: 0;
      font-size: 1.35rem;
      font-weight: 800;
      letter-spacing: -0.01em;
    }

    .brand-sub {
      margin: 0;
      font-size: 0.88rem;
      color: var(--text-secondary);
      font-weight: 600;
    }

    .header-meta {
      display: flex;
      align-items: center;
      gap: 10px;
      flex-wrap: wrap;
    }

    .date-pill, .status-pill {
      display: inline-flex;
      align-items: center;
      gap: 8px;
      padding: 8px 14px;
      border-radius: 999px;
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      font-size: 0.9rem;
      font-weight: 700;
      color: var(--text-primary);
    }

    .status-dot {
      width: 9px;
      height: 9px;
      border-radius: 50%;
      background: #14967f;
      flex-shrink: 0;
    }

    .status-dot.stopped {
      background: #8a9ea3;
    }

    .demo-banner {
      grid-column: 1 / -1;
      padding: 12px 18px;
      border-radius: 16px;
      background: var(--tile-bg);
      border: 1px dashed var(--accent);
      color: var(--text-primary);
      font-weight: 700;
      font-size: 0.92rem;
    }

    /* Hero card */
    .hero-card {
      grid-column: span 8;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 20px;
      padding: 26px 28px;
    }

    .hero-copy {
      min-width: 0;
      flex: 1;
    }

    .hero-location {
      display: flex;
      align-items: baseline;
      flex-wrap: wrap;
      gap: 8px;
      margin-bottom: 4px;
    }

    .hero-city {
      margin: 0;
      font-size: 1.7rem;
      font-weight: 800;
    }

    .hero-country {
      font-size: 1rem;
      font-weight: 700;
      color: var(--text-secondary);
    }

    .hero-temp-row {
      display: flex;
      align-items: baseline;
      flex-wrap: wrap;
      gap: 16px;
      margin: 6px 0;
    }

    .hero-temp {
      font-size: clamp(4.5rem, 8vw, 6.8rem);
      font-weight: 800;
      line-height: 0.98;
      letter-spacing: -0.03em;
    }

    .hero-condition {
      font-size: 1.3rem;
      font-weight: 700;
      color: var(--text-primary);
    }

    .hero-stats {
      display: flex;
      flex-wrap: wrap;
      gap: 10px 18px;
      margin-top: 10px;
      font-size: 0.98rem;
      font-weight: 700;
      color: var(--text-secondary);
    }

    .hero-visual {
      flex-shrink: 0;
      width: 170px;
      height: 170px;
      display: grid;
      place-items: center;
    }

    /* Air Quality card */
    .aqi-card {
      grid-column: span 4;
      display: flex;
      flex-direction: column;
      justify-content: space-between;
      gap: 14px;
    }

    .card-head {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 10px;
      margin-bottom: 8px;
    }

    .card-title {
      margin: 0;
      font-size: 1.1rem;
      font-weight: 800;
    }

    .aqi-main {
      display: flex;
      align-items: baseline;
      gap: 12px;
      flex-wrap: wrap;
    }

    .aqi-number {
      font-size: 2.6rem;
      font-weight: 800;
      line-height: 1;
    }

    .aqi-label {
      font-size: 1rem;
      font-weight: 800;
      padding: 4px 12px;
      border-radius: 999px;
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      color: var(--text-primary);
    }

    .aqi-scale-wrap {
      position: relative;
      padding: 10px 0 4px;
    }

    .aqi-bar {
      height: 12px;
      border-radius: 999px;
      background: linear-gradient(90deg, #2fb380 0%, #d4b92c 28%, #e07a2f 52%, #cf3e4f 75%, #7c3a8e 100%);
      border: 1px solid var(--tile-border);
    }

    .aqi-marker {
      position: absolute;
      top: 6px;
      width: 18px;
      height: 18px;
      border-radius: 50%;
      background: #ffffff;
      border: 3px solid var(--text-primary);
      transform: translateX(-50%);
      box-shadow: 0 2px 6px rgba(0, 0, 0, 0.25);
    }

    .aqi-scale-labels {
      display: flex;
      justify-content: space-between;
      font-size: 0.78rem;
      font-weight: 700;
      color: var(--text-secondary);
      margin-top: 6px;
    }

    .aqi-chips {
      display: grid;
      grid-template-columns: repeat(3, minmax(0, 1fr));
      gap: 8px;
    }

    .chip {
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      border-radius: 14px;
      padding: 8px 10px;
      text-align: center;
    }

    .chip-label {
      display: block;
      font-size: 0.76rem;
      font-weight: 700;
      color: var(--text-secondary);
    }

    .chip-val {
      display: block;
      font-size: 0.98rem;
      font-weight: 800;
      margin-top: 2px;
    }

    /* Weather details */
    .details-card {
      grid-column: span 12;
    }

    .details-grid {
      display: grid;
      grid-template-columns: repeat(4, minmax(0, 1fr));
      gap: 12px;
    }

    .detail-tile {
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      border-radius: 18px;
      padding: 14px 16px;
      transition: transform 0.2s ease;
    }

    .detail-tile:hover {
      transform: translateY(-2px);
    }

    .detail-label {
      font-size: 0.85rem;
      font-weight: 700;
      color: var(--text-secondary);
      margin-bottom: 4px;
    }

    .detail-value {
      font-size: 1.45rem;
      font-weight: 800;
    }

    .detail-sub {
      font-size: 0.82rem;
      font-weight: 600;
      color: var(--text-secondary);
      margin-top: 2px;
    }

    /* Forecast card */
    .forecast-card {
      grid-column: span 7;
    }

    .tablist {
      display: inline-flex;
      gap: 6px;
      padding: 4px;
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      border-radius: 14px;
    }

    .tab-btn {
      min-height: 44px;
      padding: 8px 16px;
      border: none;
      border-radius: 10px;
      background: transparent;
      color: var(--text-secondary);
      font-family: inherit;
      font-size: 0.92rem;
      font-weight: 800;
      cursor: pointer;
    }

    .tab-btn[aria-selected="true"] {
      background: var(--accent);
      color: var(--accent-text);
    }

    .hourly-strip {
      display: flex;
      gap: 10px;
      overflow-x: auto;
      max-width: 100%;
      padding: 8px 2px 10px;
      scrollbar-width: thin;
    }

    #panel-hourly, #panel-weekly {
      min-width: 0;
      max-width: 100%;
    }

    .hour-item {
      flex: 0 0 88px;
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      border-radius: 18px;
      padding: 12px 8px;
      text-align: center;
      display: flex;
      flex-direction: column;
      align-items: center;
      gap: 6px;
    }

    .hour-time {
      font-size: 0.84rem;
      font-weight: 700;
      color: var(--text-secondary);
    }

    .hour-temp {
      font-size: 1.15rem;
      font-weight: 800;
    }

    .hour-rain {
      font-size: 0.78rem;
      font-weight: 700;
      color: var(--text-secondary);
    }

    .weekly-list {
      display: flex;
      flex-direction: column;
      gap: 10px;
      margin-top: 6px;
    }

    .week-row {
      display: grid;
      grid-template-columns: 62px 34px 44px 1fr 44px;
      align-items: center;
      gap: 10px;
      padding: 10px 12px;
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      border-radius: 16px;
    }

    .week-day {
      font-weight: 800;
      font-size: 0.94rem;
    }

    .week-low {
      font-weight: 700;
      color: var(--text-secondary);
      text-align: right;
      font-size: 0.92rem;
    }

    .week-high {
      font-weight: 800;
      text-align: left;
      font-size: 0.92rem;
    }

    .range-track {
      position: relative;
      height: 8px;
      border-radius: 999px;
      background: rgba(11, 111, 120, 0.16);
      overflow: hidden;
    }

    .range-fill {
      position: absolute;
      top: 0;
      bottom: 0;
      border-radius: 999px;
      background: var(--accent);
    }

    /* Other cities card */
    .cities-card {
      grid-column: span 5;
      display: flex;
      flex-direction: column;
      gap: 12px;
    }

    .search-row {
      display: flex;
      gap: 8px;
      align-items: stretch;
    }

    .search-label {
      display: block;
      font-size: 0.86rem;
      font-weight: 700;
      color: var(--text-secondary);
      margin-bottom: 6px;
    }

    .text-input {
      width: 100%;
      min-height: 44px;
      padding: 10px 14px;
      border-radius: 14px;
      border: 1px solid var(--tile-border);
      background: var(--tile-bg);
      color: var(--text-primary);
      font-family: inherit;
      font-size: 0.95rem;
      font-weight: 600;
    }

    .text-input::placeholder {
      color: var(--text-secondary);
      opacity: 0.8;
    }

    .cities-list {
      display: flex;
      flex-direction: column;
      gap: 8px;
      max-height: 310px;
      overflow-y: auto;
    }

    .city-item {
      width: 100%;
      min-height: 52px;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 10px;
      padding: 10px 14px;
      border-radius: 16px;
      border: 1px solid var(--tile-border);
      background: var(--tile-bg);
      color: var(--text-primary);
      font-family: inherit;
      text-align: left;
      cursor: pointer;
      transition: transform 0.16s ease, border-color 0.16s ease;
    }

    .city-item:hover {
      transform: translateY(-1px);
      border-color: var(--accent);
    }

    .city-item.active {
      border: 2px solid var(--accent);
    }

    .city-item > div:first-child {
      min-width: 0;
    }

    .city-item-name {
      font-weight: 800;
      font-size: 0.96rem;
    }

    .city-item-cond {
      font-size: 0.82rem;
      font-weight: 700;
      color: var(--text-secondary);
    }

    .city-item-right {
      display: flex;
      align-items: center;
      gap: 10px;
      flex-shrink: 0;
    }

    .city-item-temp {
      font-size: 1.15rem;
      font-weight: 800;
    }

    .empty-state {
      padding: 18px;
      border-radius: 16px;
      background: var(--tile-bg);
      border: 1px dashed var(--tile-border);
      text-align: center;
      color: var(--text-secondary);
      font-weight: 700;
    }

    /* Actions card */
    .actions-card {
      grid-column: span 12;
    }

    .actions-head {
      display: flex;
      flex-wrap: wrap;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      margin-bottom: 16px;
    }

    .actions-groups {
      display: grid;
      grid-template-columns: repeat(4, minmax(0, 1fr));
      gap: 14px;
    }

    .action-group {
      background: var(--tile-bg);
      border: 1px solid var(--tile-border);
      border-radius: 18px;
      padding: 14px;
      display: flex;
      flex-direction: column;
      gap: 10px;
    }

    .group-title {
      margin: 0;
      font-size: 0.84rem;
      font-weight: 800;
      text-transform: uppercase;
      letter-spacing: 0.05em;
      color: var(--text-secondary);
    }

    .btn {
      min-height: 44px;
      padding: 10px 16px;
      border-radius: 14px;
      border: 1px solid var(--tile-border);
      background: var(--glass-bg);
      color: var(--text-primary);
      font-family: inherit;
      font-size: 0.93rem;
      font-weight: 800;
      cursor: pointer;
      display: inline-flex;
      align-items: center;
      justify-content: center;
      gap: 8px;
      text-align: center;
      transition: transform 0.16s ease, background-color 0.16s ease;
    }

    .btn:hover:not(:disabled) {
      transform: translateY(-1px);
    }

    .btn:disabled {
      opacity: 0.62;
      cursor: wait;
    }

    .btn-primary {
      background: var(--accent);
      color: var(--accent-text);
      border-color: transparent;
    }

    .btn-primary:hover:not(:disabled) {
      background: var(--accent-hover);
    }

    .btn-danger {
      border-color: var(--danger);
      color: var(--danger);
      background: var(--danger-bg);
    }

    button:focus-visible, input:focus-visible, textarea:focus-visible {
      outline: none;
      box-shadow: var(--focus-ring);
    }

    .error-inline {
      margin-top: 10px;
      padding: 10px 14px;
      border-radius: 12px;
      background: var(--danger-bg);
      color: var(--danger);
      font-weight: 700;
      font-size: 0.9rem;
    }

    /* Toast */
    .toast-wrap {
      position: fixed;
      bottom: 20px;
      right: 20px;
      left: 20px;
      display: flex;
      justify-content: flex-end;
      pointer-events: none;
      z-index: 40;
    }

    .toast {
      pointer-events: auto;
      max-width: 440px;
      padding: 14px 18px;
      border-radius: 16px;
      background: var(--glass-fallback);
      border: 1px solid var(--accent);
      color: var(--text-primary);
      box-shadow: var(--shadow-card);
      font-weight: 700;
      font-size: 0.94rem;
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
    }

    .toast.is-error {
      border-color: var(--danger);
      color: var(--danger);
    }

    /* Modal */
    .modal-backdrop {
      position: fixed;
      inset: 0;
      background: rgba(4, 24, 29, 0.56);
      backdrop-filter: blur(5px);
      display: grid;
      place-items: center;
      padding: 18px;
      z-index: 50;
      animation: modalFade 0.18s ease-out;
    }

    .modal-backdrop[hidden] {
      display: none;
    }

    .modal-dialog {
      width: min(720px, 100%);
      max-height: 90vh;
      overflow-y: auto;
      background: var(--glass-fallback);
      border: 1px solid var(--glass-border);
      border-radius: 24px;
      box-shadow: var(--shadow-card);
      padding: 22px;
      color: var(--text-primary);
      animation: modalPop 0.2s ease-out;
    }

    .modal-head {
      display: flex;
      align-items: center;
      justify-content: space-between;
      gap: 12px;
      margin-bottom: 14px;
    }

    .modal-title {
      margin: 0;
      font-size: 1.25rem;
      font-weight: 800;
    }

    .modal-actions {
      display: flex;
      justify-content: flex-end;
      gap: 10px;
      margin-top: 16px;
      flex-wrap: wrap;
    }

    .settings-table {
      width: 100%;
      border-collapse: collapse;
    }

    .settings-table th, .settings-table td {
      text-align: left;
      padding: 8px 10px;
      border-bottom: 1px solid var(--tile-border);
      font-size: 0.92rem;
    }

    .settings-table th {
      color: var(--text-secondary);
      width: 42%;
    }

    .preview-frame {
      width: 100%;
      height: 400px;
      border: 1px solid var(--tile-border);
      border-radius: 14px;
      background: #ffffff;
    }

    /* Subtle animations */
    @keyframes floatCloud {
      0%, 100% { transform: translateY(0px); }
      50% { transform: translateY(-6px); }
    }

    @keyframes pulseSun {
      0%, 100% { transform: scale(1); opacity: 0.85; }
      50% { transform: scale(1.06); opacity: 1; }
    }

    @keyframes fallDrop {
      0% { transform: translateY(-4px); opacity: 0; }
      30% { opacity: 1; }
      100% { transform: translateY(14px); opacity: 0; }
    }

    @keyframes modalFade {
      from { opacity: 0; }
      to { opacity: 1; }
    }

    @keyframes modalPop {
      from { opacity: 0; transform: scale(0.96) translateY(6px); }
      to { opacity: 1; transform: scale(1) translateY(0); }
    }

    .anim-float { animation: floatCloud 4.5s ease-in-out infinite; }
    .anim-sun { animation: pulseSun 3.8s ease-in-out infinite; transform-origin: center; }
    .anim-drop-1 { animation: fallDrop 1.4s linear infinite; }
    .anim-drop-2 { animation: fallDrop 1.4s linear 0.45s infinite; }
    .anim-drop-3 { animation: fallDrop 1.4s linear 0.9s infinite; }

    @media (prefers-reduced-motion: reduce) {
      *, *::before, *::after {
        animation: none !important;
        transition: none !important;
      }
    }

    @media (max-width: 900px) {
      .page-shell {
        padding: 14px 12px 36px;
      }
      .dashboard-grid {
        grid-template-columns: minmax(0, 1fr);
        gap: 14px;
      }
      .glass-card {
        padding: 18px 16px;
        max-width: 100%;
      }
      .card-head {
        flex-wrap: wrap;
      }
      .status-pill {
        max-width: 100%;
        white-space: normal;
        border-radius: 16px;
      }
      .hero-card, .aqi-card, .details-card, .forecast-card, .cities-card, .actions-card {
        grid-column: 1 / -1;
      }
      .hero-card {
        flex-direction: column;
        align-items: flex-start;
        padding: 20px 18px;
      }
      .hero-visual {
        order: -1;
        width: 140px;
        height: 140px;
        align-self: center;
      }
      .details-grid {
        grid-template-columns: repeat(2, minmax(0, 1fr));
      }
      .actions-groups {
        grid-template-columns: minmax(0, 1fr);
      }
      .week-row {
        grid-template-columns: 54px 30px 40px 1fr 40px;
        gap: 8px;
      }
    }
  </style>
</head>
<body>
  <div class="bg-orbs" aria-hidden="true">
    <div class="orb orb-1"></div>
    <div class="orb orb-2"></div>
    <div class="orb orb-3"></div>
  </div>

  <div class="page-shell">
    <main class="dashboard-grid">
      <header class="glass-card app-header">
        <div class="brand-wrap">
          <div class="brand-badge" aria-hidden="true">SW</div>
          <div>
            <h1 class="brand-title">Skyline Weather Agent</h1>
            <p class="brand-sub">Open-Meteo forecasts, Groq advisor, and Gmail scheduler</p>
          </div>
        </div>
        <div class="header-meta">
          <span class="date-pill" id="today-date">Loading date...</span>
        </div>
      </header>

      <div class="demo-banner" id="demo-banner" hidden>
        Offline Demo Mode active: displaying simulated weather data for testing.
      </div>

      <section class="glass-card hero-card" aria-labelledby="hero-city">
        <div class="hero-copy">
          <div class="hero-location">
            <h2 class="hero-city" id="hero-city">Loading...</h2>
            <span class="hero-country" id="hero-country"></span>
          </div>
          <div class="hero-temp-row">
            <span class="hero-temp" id="hero-temp">--</span>
            <span class="hero-condition" id="hero-condition">Fetching weather</span>
          </div>
          <div class="hero-stats">
            <span id="hero-feels">Feels like --</span>
            <span id="hero-highlow">H: -- / L: --</span>
          </div>
          <div class="error-inline" id="weather-error" hidden></div>
        </div>
        <div class="hero-visual" id="hero-illustration" aria-hidden="true"></div>
      </section>

      <section class="glass-card aqi-card" aria-labelledby="aqi-title">
        <div>
          <div class="card-head">
            <h2 class="card-title" id="aqi-title">Air Quality</h2>
          </div>
          <div class="aqi-main">
            <span class="aqi-number" id="aqi-number">--</span>
            <span class="aqi-label" id="aqi-label">Unavailable</span>
          </div>
          <div class="aqi-scale-wrap">
            <div class="aqi-bar" aria-hidden="true"></div>
            <div class="aqi-marker" id="aqi-marker" style="left: 0%;" hidden></div>
            <div class="aqi-scale-labels">
              <span>0 Good</span>
              <span>150</span>
              <span>300+</span>
            </div>
          </div>
        </div>
        <div class="aqi-chips">
          <div class="chip">
            <span class="chip-label">PM2.5</span>
            <span class="chip-val" id="aqi-pm25">--</span>
          </div>
          <div class="chip">
            <span class="chip-label">PM10</span>
            <span class="chip-val" id="aqi-pm10">--</span>
          </div>
          <div class="chip">
            <span class="chip-label">Ozone</span>
            <span class="chip-val" id="aqi-ozone">--</span>
          </div>
        </div>
      </section>

      <section class="glass-card details-card" aria-labelledby="details-title">
        <div class="card-head">
          <h2 class="card-title" id="details-title">Weather Details</h2>
        </div>
        <div class="details-grid">
          <div class="detail-tile">
            <div class="detail-label">Humidity</div>
            <div class="detail-value" id="detail-humidity">--</div>
            <div class="detail-sub" id="detail-cloud">Cloud cover: --</div>
          </div>
          <div class="detail-tile">
            <div class="detail-label">Wind</div>
            <div class="detail-value" id="detail-wind">--</div>
            <div class="detail-sub" id="detail-gusts">Gusts: --</div>
          </div>
          <div class="detail-tile">
            <div class="detail-label">Visibility</div>
            <div class="detail-value" id="detail-visibility">--</div>
            <div class="detail-sub" id="detail-precip">Precipitation: --</div>
          </div>
          <div class="detail-tile">
            <div class="detail-label">UV Index</div>
            <div class="detail-value" id="detail-uv">--</div>
            <div class="detail-sub" id="detail-sun">Sun: --</div>
          </div>
        </div>
      </section>

      <section class="glass-card forecast-card" aria-labelledby="forecast-title">
        <div class="card-head">
          <h2 class="card-title" id="forecast-title">Forecast</h2>
          <div class="tablist" role="tablist" aria-label="Forecast timeframe">
            <button
              type="button"
              class="tab-btn"
              id="tab-hourly"
              role="tab"
              aria-selected="true"
              aria-controls="panel-hourly"
              tabindex="0"
            >Hourly</button>
            <button
              type="button"
              class="tab-btn"
              id="tab-weekly"
              role="tab"
              aria-selected="false"
              aria-controls="panel-weekly"
              tabindex="-1"
            >Weekly</button>
          </div>
        </div>
        <div id="panel-hourly" role="tabpanel" aria-labelledby="tab-hourly">
          <div class="hourly-strip" id="hourly-strip"></div>
        </div>
        <div id="panel-weekly" role="tabpanel" aria-labelledby="tab-weekly" hidden>
          <div class="weekly-list" id="weekly-list"></div>
        </div>
      </section>

      <section class="glass-card cities-card" aria-labelledby="cities-title">
        <div class="card-head">
          <h2 class="card-title" id="cities-title">Other Cities</h2>
          <button type="button" class="btn" id="btn-home-city" style="min-height: 44px;">Home city</button>
        </div>
        <div>
          <label class="search-label" for="city-search">Search cities</label>
          <div class="search-row">
            <input
              id="city-search"
              class="text-input"
              type="search"
              placeholder="Type a city name (e.g. Paris, Toronto)..."
              autocomplete="off"
            >
          </div>
        </div>
        <div class="cities-list" id="cities-list" aria-live="polite"></div>
      </section>

      <section class="glass-card actions-card" aria-labelledby="actions-title">
        <div class="actions-head">
          <h2 class="card-title" id="actions-title">Actions</h2>
          <span class="status-pill" id="scheduler-pill">
            <span class="status-dot stopped" id="scheduler-dot" aria-hidden="true"></span>
            <span id="scheduler-status-text">Checking scheduler...</span>
          </span>
        </div>

        <div class="actions-groups">
          <div class="action-group">
            <h3 class="group-title">Report</h3>
            <button type="button" class="btn btn-primary" id="btn-send-now">Send weather report now</button>
            <button type="button" class="btn" id="btn-preview">Preview report</button>
          </div>
          <div class="action-group">
            <h3 class="group-title">Scheduler</h3>
            <button type="button" class="btn" id="btn-toggle-scheduler">Start scheduler</button>
            <button type="button" class="btn" id="btn-edit-schedule">Edit schedule times</button>
          </div>
          <div class="action-group">
            <h3 class="group-title">Connections</h3>
            <button type="button" class="btn" id="btn-check-groq">Check Groq models</button>
            <button type="button" class="btn" id="btn-test-gmail">Test Gmail login</button>
          </div>
          <div class="action-group">
            <h3 class="group-title">Configuration</h3>
            <button type="button" class="btn" id="btn-edit-recipients">Edit recipients</button>
            <button type="button" class="btn" id="btn-view-settings">View settings</button>
            <button type="button" class="btn btn-danger" id="btn-exit">Exit</button>
          </div>
        </div>
      </section>
    </main>
  </div>

  <div class="toast-wrap">
    <div class="toast" id="toast" role="status" aria-live="polite" hidden>
      <span id="toast-msg"></span>
      <button type="button" class="btn" id="toast-close" style="min-height:44px;padding:6px 12px;">Dismiss</button>
    </div>
  </div>

  <div class="modal-backdrop" id="modal-backdrop" hidden>
    <div class="modal-dialog" id="modal-dialog" role="dialog" aria-modal="true" aria-labelledby="modal-title">
      <div class="modal-head">
        <h2 class="modal-title" id="modal-title">Dialog</h2>
        <button type="button" class="btn" id="modal-close" aria-label="Close dialog">Close</button>
      </div>
      <div id="modal-body"></div>
    </div>
  </div>

  <script>
    (function () {
      const uid = () => Math.random().toString(36).slice(2, 8);

      function esc(val) {
        return String(val == null ? "" : val)
          .replace(/&/g, "&amp;")
          .replace(/</g, "&lt;")
          .replace(/>/g, "&gt;")
          .replace(/"/g, "&quot;")
          .replace(/'/g, "&#39;");
      }

      function renderWeatherSvg(kind, large) {
        const size = large ? 164 : 30;
        const gId = uid();
        if (kind === "sun") {
          return `
            <svg width="${size}" height="${size}" viewBox="0 0 120 120" fill="none" aria-hidden="true">
              <defs>
                <radialGradient id="sunG${gId}" cx="35%" cy="30%" r="70%">
                  <stop offset="0%" stop-color="#fff4b8"/>
                  <stop offset="55%" stop-color="#ffd154"/>
                  <stop offset="100%" stop-color="#f59e0b"/>
                </radialGradient>
                <filter id="sh${gId}" x="-20%" y="-20%" width="140%" height="140%">
                  <feDropShadow dx="0" dy="8" stdDeviation="6" flood-color="#06353f" flood-opacity="0.22"/>
                </filter>
              </defs>
              <circle class="anim-sun" cx="60" cy="60" r="44" fill="rgba(255,220,100,0.28)"/>
              <circle cx="60" cy="60" r="31" fill="url(#sunG${gId})" filter="url(#sh${gId})"/>
              <ellipse cx="49" cy="48" rx="10" ry="6" fill="rgba(255,255,255,0.45)" transform="rotate(-25 49 48)"/>
            </svg>`;
        }
        if (kind === "partly-cloudy") {
          return `
            <svg width="${size}" height="${size}" viewBox="0 0 120 120" fill="none" aria-hidden="true">
              <defs>
                <radialGradient id="psG${gId}" cx="35%" cy="30%" r="70%">
                  <stop offset="0%" stop-color="#fff4b8"/>
                  <stop offset="100%" stop-color="#f59e0b"/>
                </radialGradient>
                <linearGradient id="pcG${gId}" x1="0" y1="0" x2="0" y2="1">
                  <stop offset="0%" stop-color="#ffffff"/>
                  <stop offset="100%" stop-color="#cde9ee"/>
                </linearGradient>
                <filter id="sh${gId}" x="-20%" y="-20%" width="140%" height="140%">
                  <feDropShadow dx="0" dy="8" stdDeviation="5" flood-color="#06353f" flood-opacity="0.20"/>
                </filter>
              </defs>
              <circle class="anim-sun" cx="44" cy="46" r="22" fill="url(#psG${gId})"/>
              <g class="anim-float" filter="url(#sh${gId})">
                <path d="M35 84h52a16 16 0 0 0 2-31.8A22 22 0 0 0 46 47a18 18 0 0 0-11 37Z" fill="url(#pcG${gId})"/>
                <ellipse cx="58" cy="54" rx="14" ry="5" fill="rgba(255,255,255,0.75)"/>
              </g>
            </svg>`;
        }
        if (kind === "rain" || kind === "storm") {
          return `
            <svg width="${size}" height="${size}" viewBox="0 0 120 120" fill="none" aria-hidden="true">
              <defs>
                <linearGradient id="rcG${gId}" x1="0" y1="0" x2="0" y2="1">
                  <stop offset="0%" stop-color="#eef9fb"/>
                  <stop offset="100%" stop-color="#9bc4cd"/>
                </linearGradient>
                <filter id="sh${gId}" x="-20%" y="-20%" width="140%" height="140%">
                  <feDropShadow dx="0" dy="8" stdDeviation="5" flood-color="#06353f" flood-opacity="0.22"/>
                </filter>
              </defs>
              <g class="anim-float" filter="url(#sh${gId})">
                <path d="M30 72h58a16 16 0 0 0 2-31.8A23 23 0 0 0 45 35a18 18 0 0 0-15 37Z" fill="url(#rcG${gId})"/>
              </g>
              <g fill="#2b9eb3">
                <rect class="anim-drop-1" x="39" y="78" width="5" height="14" rx="2.5"/>
                <rect class="anim-drop-2" x="58" y="80" width="5" height="14" rx="2.5"/>
                <rect class="anim-drop-3" x="77" y="78" width="5" height="14" rx="2.5"/>
              </g>
              ${kind === "storm" ? '<path d="M62 72l-8 16h8l-5 15 15-19h-8l6-12Z" fill="#f59e0b"/>' : ""}
            </svg>`;
        }
        if (kind === "snow") {
          return `
            <svg width="${size}" height="${size}" viewBox="0 0 120 120" fill="none" aria-hidden="true">
              <defs>
                <linearGradient id="scG${gId}" x1="0" y1="0" x2="0" y2="1">
                  <stop offset="0%" stop-color="#ffffff"/>
                  <stop offset="100%" stop-color="#c4e2ea"/>
                </linearGradient>
                <filter id="sh${gId}" x="-20%" y="-20%" width="140%" height="140%">
                  <feDropShadow dx="0" dy="8" stdDeviation="5" flood-color="#06353f" flood-opacity="0.18"/>
                </filter>
              </defs>
              <g class="anim-float" filter="url(#sh${gId})">
                <path d="M30 74h58a16 16 0 0 0 2-31.8A23 23 0 0 0 45 37a18 18 0 0 0-15 37Z" fill="url(#scG${gId})"/>
              </g>
              <circle class="anim-drop-1" cx="42" cy="85" r="4" fill="#ffffff"/>
              <circle class="anim-drop-2" cx="60" cy="88" r="4" fill="#ffffff"/>
              <circle class="anim-drop-3" cx="78" cy="85" r="4" fill="#ffffff"/>
            </svg>`;
        }
        return `
          <svg width="${size}" height="${size}" viewBox="0 0 120 120" fill="none" aria-hidden="true">
            <defs>
              <linearGradient id="clG${gId}" x1="0" y1="0" x2="0" y2="1">
                <stop offset="0%" stop-color="#ffffff"/>
                <stop offset="100%" stop-color="#bddde5"/>
              </linearGradient>
              <filter id="sh${gId}" x="-20%" y="-20%" width="140%" height="140%">
                <feDropShadow dx="0" dy="8" stdDeviation="5" flood-color="#06353f" flood-opacity="0.18"/>
              </filter>
            </defs>
            <g class="anim-float" filter="url(#sh${gId})">
              <path d="M28 80h62a17 17 0 0 0 2-33.8A24 24 0 0 0 44 41a19 19 0 0 0-16 39Z" fill="url(#clG${gId})"/>
              <ellipse cx="58" cy="48" rx="16" ry="5" fill="rgba(255,255,255,0.7)"/>
            </g>
            ${kind === "fog" ? '<rect x="30" y="88" width="60" height="5" rx="2.5" fill="rgba(255,255,255,0.7)"/><rect x="38" y="97" width="44" height="5" rx="2.5" fill="rgba(255,255,255,0.55)"/>' : ""}
          </svg>`;
      }

      const state = {
        activeCityQuery: null,
        presetCities: [],
        lastTrigger: null,
        toastTimer: null,
        schedulerRunning: false,
      };

      const el = (id) => document.getElementById(id);

      function showToast(message, isError) {
        const toast = el("toast");
        const msg = el("toast-msg");
        msg.textContent = message;
        toast.classList.toggle("is-error", Boolean(isError));
        toast.hidden = false;
        if (state.toastTimer) clearTimeout(state.toastTimer);
        state.toastTimer = setTimeout(() => { toast.hidden = true; }, 6000);
      }

      el("toast-close").addEventListener("click", () => {
        el("toast").hidden = true;
      });

      async function apiFetch(url, options) {
        const resp = await fetch(url, {
          headers: { "Content-Type": "application/json" },
          ...options,
        });
        const data = await resp.json().catch(() => ({}));
        if (!resp.ok || data.ok === false) {
          throw new Error(data.error || `Request failed (${resp.status})`);
        }
        return data;
      }

      function formatRound(val, suffix) {
        if (val == null || Number.isNaN(Number(val))) return "--";
        return `${Math.round(Number(val))}${suffix || ""}`;
      }

      function formatDec(val, suffix) {
        if (val == null || Number.isNaN(Number(val))) return "--";
        return `${Number(val).toFixed(1)}${suffix || ""}`;
      }

      function renderWeather(payload) {
        const w = payload.weather;
        const loc = w.location;
        const cur = w.current;
        const aq = w.air_quality;
        const tu = w.temp_unit;
        const wu = w.wind_unit;
        const pu = w.precip_unit;

        el("demo-banner").hidden = !payload.demo_mode;
        el("weather-error").hidden = true;

        el("hero-city").textContent = loc.name;
        el("hero-country").textContent = loc.country || "";
        el("hero-temp").textContent = formatRound(cur.temperature, tu);
        el("hero-condition").textContent = cur.condition || "Unknown";
        el("hero-feels").textContent = `Feels like ${formatRound(cur.apparent_temperature, tu)}`;
        el("hero-highlow").textContent = `H: ${formatRound(cur.high, tu)} / L: ${formatRound(cur.low, tu)}`;
        el("hero-illustration").innerHTML = renderWeatherSvg(cur.icon, true);

        if (aq && aq.us_aqi != null) {
          el("aqi-number").textContent = Math.round(aq.us_aqi);
          el("aqi-label").textContent = aq.category;
          const pct = Math.max(0, Math.min(100, (Number(aq.us_aqi) / 300) * 100));
          const marker = el("aqi-marker");
          marker.style.left = `${pct}%`;
          marker.hidden = false;
          el("aqi-pm25").textContent = aq.pm2_5 != null ? `${Number(aq.pm2_5).toFixed(1)}` : "--";
          el("aqi-pm10").textContent = aq.pm10 != null ? `${Number(aq.pm10).toFixed(1)}` : "--";
          el("aqi-ozone").textContent = aq.ozone != null ? `${Number(aq.ozone).toFixed(0)}` : "--";
        } else {
          el("aqi-number").textContent = "--";
          el("aqi-label").textContent = "Unavailable";
          el("aqi-marker").hidden = true;
          el("aqi-pm25").textContent = "--";
          el("aqi-pm10").textContent = "--";
          el("aqi-ozone").textContent = "--";
        }

        el("detail-humidity").textContent = formatRound(cur.humidity, "%");
        el("detail-cloud").textContent = `Cloud cover: ${formatRound(cur.cloud_cover, "%")}`;
        el("detail-wind").textContent = `${formatDec(cur.wind, " " + wu)}`;
        el("detail-gusts").textContent = `Gusts: ${formatDec(cur.gusts, " " + wu)}`;
        el("detail-visibility").textContent = cur.visibility_km != null ? `${Number(cur.visibility_km).toFixed(1)} km` : "--";
        el("detail-precip").textContent = `Precipitation: ${formatDec(cur.precipitation, " " + pu)}`;
        el("detail-uv").textContent = cur.uv_index != null ? Number(cur.uv_index).toFixed(1) : "--";
        const today = (w.daily && w.daily[0]) || {};
        el("detail-sun").textContent = today.sunrise ? `${today.sunrise} - ${today.sunset}` : "Sun: --";

        // Hourly strip
        const hours = w.hourly_dashboard || w.hourly || [];
        el("hourly-strip").innerHTML = hours.map((h) => `
          <div class="hour-item">
            <span class="hour-time">${esc(h.hour)}</span>
            ${renderWeatherSvg(h.icon, false)}
            <span class="hour-temp">${esc(formatRound(h.temperature, tu))}</span>
            <span class="hour-rain">${esc(h.precip_prob != null ? Math.round(h.precip_prob) + "% rain" : "")}</span>
          </div>
        `).join("");

        // Weekly list
        const daily = w.daily || [];
        const lows = daily.map((d) => d.low).filter((v) => v != null);
        const highs = daily.map((d) => d.high).filter((v) => v != null);
        const minAll = lows.length ? Math.min(...lows) : 0;
        const maxAll = highs.length ? Math.max(...highs) : 1;
        const span = Math.max(1, maxAll - minAll);
        el("weekly-list").innerHTML = daily.map((d) => {
          const leftPct = d.low != null ? ((d.low - minAll) / span) * 100 : 0;
          const rightPct = d.high != null ? ((d.high - minAll) / span) * 100 : 100;
          const widthPct = Math.max(8, rightPct - leftPct);
          return `
            <div class="week-row">
              <span class="week-day">${esc(d.day)}</span>
              <span>${renderWeatherSvg(d.icon, false)}</span>
              <span class="week-low">${esc(formatRound(d.low, tu))}</span>
              <div class="range-track" aria-hidden="true">
                <div class="range-fill" style="left:${leftPct.toFixed(1)}%;width:${widthPct.toFixed(1)}%;"></div>
              </div>
              <span class="week-high">${esc(formatRound(d.high, tu))}</span>
            </div>`;
        }).join("");

        if (Array.isArray(payload.cities)) {
          state.presetCities = payload.cities;
          if (!el("city-search").value.trim()) {
            renderCityList(state.presetCities, loc.name);
          }
        }
      }

      function renderCityList(cities, activeName) {
        const listEl = el("cities-list");
        if (!cities || !cities.length) {
          listEl.innerHTML = '<div class="empty-state">No matching cities found. Try another search term.</div>';
          return;
        }
        listEl.innerHTML = cities.map((c) => {
          const isActive = activeName && c.name.toLowerCase() === activeName.toLowerCase();
          return `
            <button
              type="button"
              class="city-item ${isActive ? "active" : ""}"
              data-city="${esc(c.name)}"
              data-lat="${esc(c.lat)}"
              data-lon="${esc(c.lon)}"
              data-country="${esc(c.country || "")}"
            >
              <div>
                <div class="city-item-name">${esc(c.name)}${c.country ? ", " + esc(c.country) : ""}</div>
                <div class="city-item-cond">${esc(c.condition || "Select to view weather")}</div>
              </div>
              <div class="city-item-right">
                ${c.icon ? renderWeatherSvg(c.icon, false) : ""}
                <span class="city-item-temp">${c.temperature != null ? esc(formatRound(c.temperature, c.temp_unit || "°")) : "--"}</span>
              </div>
            </button>`;
        }).join("");
      }

      el("cities-list").addEventListener("click", async (evt) => {
        const btn = evt.target.closest(".city-item");
        if (!btn) return;
        const params = new URLSearchParams({
          city: btn.dataset.city,
          lat: btn.dataset.lat,
          lon: btn.dataset.lon,
          country: btn.dataset.country || "",
        });
        await loadWeather(params);
      });

      el("btn-home-city").addEventListener("click", async () => {
        el("city-search").value = "";
        await loadWeather(null);
      });

      let searchDebounce = null;
      el("city-search").addEventListener("input", () => {
        const q = el("city-search").value.trim();
        if (searchDebounce) clearTimeout(searchDebounce);
        if (!q) {
          renderCityList(state.presetCities, el("hero-city").textContent);
          return;
        }
        searchDebounce = setTimeout(async () => {
          try {
            const data = await apiFetch(`/api/weather?q=${encodeURIComponent(q)}`);
            renderCityList(data.search_results || [], el("hero-city").textContent);
          } catch (err) {
            el("cities-list").innerHTML = `<div class="empty-state">${esc(err.message)}</div>`;
          }
        }, 320);
      });

      async function loadWeather(params) {
        try {
          const url = params ? `/api/weather?${params.toString()}` : "/api/weather";
          const data = await apiFetch(url);
          renderWeather(data);
        } catch (err) {
          const errBox = el("weather-error");
          errBox.textContent = err.message;
          errBox.hidden = false;
        }
      }

      async function refreshStatus() {
        try {
          const data = await apiFetch("/api/status");
          state.schedulerRunning = Boolean(data.running);
          const dot = el("scheduler-dot");
          const pillText = el("scheduler-status-text");
          const toggleBtn = el("btn-toggle-scheduler");

          if (data.running) {
            dot.classList.remove("stopped");
            const nextAt = data.next_run_display || "--:--";
            pillText.textContent = `Scheduler running. Next report at ${nextAt}`;
            toggleBtn.textContent = "Stop scheduler";
          } else {
            dot.classList.add("stopped");
            pillText.textContent = "Scheduler stopped";
            toggleBtn.textContent = "Start scheduler";
          }
        } catch (err) {
          el("scheduler-status-text").textContent = "Status unavailable";
        }
      }

      // Accessible forecast tabs
      const tabs = [el("tab-hourly"), el("tab-weekly")];
      const panels = [el("panel-hourly"), el("panel-weekly")];

      function activateTab(idx) {
        tabs.forEach((tab, i) => {
          const selected = i === idx;
          tab.setAttribute("aria-selected", selected ? "true" : "false");
          tab.setAttribute("tabindex", selected ? "0" : "-1");
          panels[i].hidden = !selected;
        });
      }

      tabs.forEach((tab, idx) => {
        tab.addEventListener("click", () => activateTab(idx));
        tab.addEventListener("keydown", (e) => {
          let next = null;
          if (e.key === "ArrowRight") next = (idx + 1) % tabs.length;
          else if (e.key === "ArrowLeft") next = (idx - 1 + tabs.length) % tabs.length;
          else if (e.key === "Home") next = 0;
          else if (e.key === "End") next = tabs.length - 1;
          if (next !== null) {
            e.preventDefault();
            activateTab(next);
            tabs[next].focus();
          }
        });
      });

      // Modal management with focus trapping and restoration
      const backdrop = el("modal-backdrop");
      const modalDialog = el("modal-dialog");
      const modalTitle = el("modal-title");
      const modalBody = el("modal-body");

      function openModal(title, htmlContent, triggerBtn) {
        state.lastTrigger = triggerBtn || document.activeElement;
        modalTitle.textContent = title;
        modalBody.innerHTML = htmlContent;
        backdrop.hidden = false;
        const focusable = modalDialog.querySelectorAll(
          'button, [href], input, select, textarea, [tabindex]:not([tabindex="-1"])'
        );
        if (focusable.length) focusable[0].focus();
      }

      function closeModal() {
        backdrop.hidden = true;
        modalBody.innerHTML = "";
        if (state.lastTrigger && typeof state.lastTrigger.focus === "function") {
          state.lastTrigger.focus();
        }
      }

      el("modal-close").addEventListener("click", closeModal);
      backdrop.addEventListener("click", (e) => {
        if (e.target === backdrop) closeModal();
      });

      document.addEventListener("keydown", (e) => {
        if (backdrop.hidden) return;
        if (e.key === "Escape") {
          e.preventDefault();
          closeModal();
          return;
        }
        if (e.key === "Tab") {
          const focusable = Array.from(modalDialog.querySelectorAll(
            'button:not([disabled]), [href], input:not([disabled]), select:not([disabled]), textarea:not([disabled]), [tabindex]:not([tabindex="-1"])'
          ));
          if (!focusable.length) return;
          const first = focusable[0];
          const last = focusable[focusable.length - 1];
          if (e.shiftKey && document.activeElement === first) {
            e.preventDefault();
            last.focus();
          } else if (!e.shiftKey && document.activeElement === last) {
            e.preventDefault();
            first.focus();
          }
        }
      });

      async function withLoading(btn, labelDuring, fn) {
        const orig = btn.textContent;
        btn.disabled = true;
        btn.textContent = labelDuring;
        try {
          await fn();
        } finally {
          btn.disabled = false;
          if (btn.textContent === labelDuring) btn.textContent = orig;
        }
      }

      // Action handlers
      el("btn-send-now").addEventListener("click", (e) => {
        const btn = e.currentTarget;
        withLoading(btn, "Sending...", async () => {
          try {
            const data = await apiFetch("/api/send", { method: "POST" });
            showToast(`Report sent: ${data.subject}`, false);
          } catch (err) {
            showToast(err.message, true);
          }
        });
      });

      el("btn-preview").addEventListener("click", (e) => {
        const btn = e.currentTarget;
        withLoading(btn, "Generating preview...", async () => {
          try {
            const data = await apiFetch("/api/preview", { method: "POST" });
            const noteHtml = data.advice_available
              ? ""
              : `<div class="error-inline">${esc(data.advice_note || "Groq advice unavailable.")}</div>`;
            openModal(
              "Report Preview",
              `<p style="margin-top:0;font-weight:700;">Subject: ${esc(data.subject)}</p>
               ${noteHtml}
               <iframe id="preview-iframe" class="preview-frame" title="Email report preview" sandbox=""></iframe>`,
              btn
            );
            el("preview-iframe").srcdoc = data.html;
          } catch (err) {
            showToast(err.message, true);
          }
        });
      });

      el("btn-toggle-scheduler").addEventListener("click", (e) => {
        const btn = e.currentTarget;
        const endpoint = state.schedulerRunning ? "/api/scheduler/stop" : "/api/scheduler/start";
        withLoading(btn, "Updating...", async () => {
          try {
            await apiFetch(endpoint, { method: "POST" });
            await refreshStatus();
            showToast(state.schedulerRunning ? "Scheduler started." : "Scheduler stopped.", false);
          } catch (err) {
            showToast(err.message, true);
          }
        });
      });

      el("btn-edit-schedule").addEventListener("click", async (e) => {
        const btn = e.currentTarget;
        try {
          const st = await apiFetch("/api/status");
          openModal(
            "Edit Schedule Times",
            `<form id="schedule-form">
               <label class="search-label" for="sched-times-input">Schedule times (comma-separated HH:MM)</label>
               <input id="sched-times-input" class="text-input" type="text" value="${esc((st.schedule_times || []).join(", "))}">
               <label class="search-label" for="sched-interval-input" style="margin-top:12px;">Interval in minutes (0 uses schedule times)</label>
               <input id="sched-interval-input" class="text-input" type="number" min="0" value="${esc(st.schedule_interval_minutes)}">
               <div class="error-inline" id="sched-error" hidden></div>
               <div class="modal-actions">
                 <button type="button" class="btn" id="sched-cancel">Cancel</button>
                 <button type="submit" class="btn btn-primary" id="sched-save">Save schedule</button>
               </div>
             </form>`,
            btn
          );
          el("sched-cancel").addEventListener("click", closeModal);
          el("schedule-form").addEventListener("submit", async (ev) => {
            ev.preventDefault();
            const rawTimes = el("sched-times-input").value;
            const interval = Number(el("sched-interval-input").value || 0);
            const times = rawTimes.split(",").map((s) => s.trim()).filter(Boolean);
            try {
              await apiFetch("/api/schedule", {
                method: "PUT",
                body: JSON.stringify({ schedule_times: times, schedule_interval_minutes: interval }),
              });
              closeModal();
              await refreshStatus();
              showToast("Schedule updated and saved to settings.json.", false);
            } catch (err) {
              const errEl = el("sched-error");
              errEl.textContent = err.message;
              errEl.hidden = false;
            }
          });
        } catch (err) {
          showToast(err.message, true);
        }
      });

      el("btn-check-groq").addEventListener("click", (e) => {
        const btn = e.currentTarget;
        withLoading(btn, "Checking Groq...", async () => {
          try {
            const data = await apiFetch("/api/groq/check", { method: "POST" });
            const status = data.configured_found
              ? `Groq connected. Model '${data.configured_model}' is available (${data.models.length} models listed).`
              : `Groq connected, but '${data.configured_model}' was not found.`;
            showToast(status, !data.configured_found);
          } catch (err) {
            showToast(err.message, true);
          }
        });
      });

      el("btn-test-gmail").addEventListener("click", (e) => {
        const btn = e.currentTarget;
        withLoading(btn, "Testing Gmail...", async () => {
          try {
            const data = await apiFetch("/api/gmail/test", { method: "POST" });
            showToast(data.message || "Gmail login succeeded.", false);
          } catch (err) {
            showToast(err.message, true);
          }
        });
      });

      el("btn-edit-recipients").addEventListener("click", async (e) => {
        const btn = e.currentTarget;
        try {
          const st = await apiFetch("/api/status");
          openModal(
            "Edit Recipients",
            `<form id="recipients-form">
               <label class="search-label" for="rec-input">Recipient email addresses (comma-separated)</label>
               <input id="rec-input" class="text-input" type="text" value="${esc((st.recipients || []).join(", "))}" placeholder="you@example.com, team@example.com">
               <div class="error-inline" id="rec-error" hidden></div>
               <div class="modal-actions">
                 <button type="button" class="btn" id="rec-cancel">Cancel</button>
                 <button type="submit" class="btn btn-primary">Save recipients</button>
               </div>
             </form>`,
            btn
          );
          el("rec-cancel").addEventListener("click", closeModal);
          el("recipients-form").addEventListener("submit", async (ev) => {
            ev.preventDefault();
            try {
              await apiFetch("/api/recipients", {
                method: "PUT",
                body: JSON.stringify({ recipients: el("rec-input").value }),
              });
              closeModal();
              await refreshStatus();
              showToast("Recipients updated and saved to settings.json.", false);
            } catch (err) {
              const errEl = el("rec-error");
              errEl.textContent = err.message;
              errEl.hidden = false;
            }
          });
        } catch (err) {
          showToast(err.message, true);
        }
      });

      el("btn-view-settings").addEventListener("click", async (e) => {
        const btn = e.currentTarget;
        try {
          const s = await apiFetch("/api/settings");
          const rows = [
            ["Location", `${s.location_name} (${s.latitude}, ${s.longitude})`],
            ["Units", s.units],
            ["Hours ahead", s.hours_ahead],
            ["Transport", (s.transport || []).join(", ") || "None"],
            ["Schedule times", (s.schedule_times || []).join(", ")],
            ["Interval (min)", s.schedule_interval_minutes],
            ["Send on start", String(s.send_on_start)],
            ["Groq model", s.groq_model],
            ["Recipients", (s.recipients || []).join(", ") || "None"],
            ["GROQ_API_KEY", s.groq_api_key_masked],
            ["GMAIL_ADDRESS", s.gmail_address_masked],
            ["GMAIL_APP_PASSWORD", s.gmail_app_password_masked],
          ].map(([k, v]) => `<tr><th>${esc(k)}</th><td>${esc(v)}</td></tr>`).join("");
          openModal("Current Settings", `<table class="settings-table">${rows}</table>`, btn);
        } catch (err) {
          showToast(err.message, true);
        }
      });

      el("btn-exit").addEventListener("click", (e) => {
        const btn = e.currentTarget;
        openModal(
          "Confirm Exit",
          `<p>Are you sure you want to shut down the Skyline Weather Agent web server and scheduler?</p>
           <div class="modal-actions">
             <button type="button" class="btn" id="exit-cancel">Cancel</button>
             <button type="button" class="btn btn-danger" id="exit-confirm">Shut down</button>
           </div>`,
          btn
        );
        el("exit-cancel").addEventListener("click", closeModal);
        el("exit-confirm").addEventListener("click", async () => {
          try {
            await apiFetch("/api/exit", { method: "POST" });
            closeModal();
            showToast("Skyline Weather Agent is shutting down. You may close this tab.", false);
          } catch (err) {
            showToast(err.message, true);
          }
        });
      });

      // Initialize page
      const now = new Date();
      el("today-date").textContent = now.toLocaleDateString(undefined, {
        weekday: "short",
        day: "numeric",
        month: "short",
        year: "numeric",
      });

      loadWeather(null);
      refreshStatus();
    })();
  </script>
</body>
</html>
"""


# =============================================================================
# LOCALHOST WEB SERVER & API
# =============================================================================
class AgentRuntime:
    """Coordinates config, scheduler, weather lookups, and optional offline demo mode."""

    def __init__(
        self,
        config: AppConfig,
        demo_mode: bool = False,
        smtp_factory: Optional[Callable[[str, int], Any]] = None,
    ) -> None:
        self.config = config
        self.demo_mode = demo_mode
        self.smtp_factory = smtp_factory
        self.scheduler = WeatherScheduler(config, self.send_report)
        self.shutdown_callback: Optional[Callable[[], None]] = None

    def get_weather_dashboard_payload(
        self,
        city: Optional[str] = None,
        lat: Optional[float] = None,
        lon: Optional[float] = None,
        country: str = "",
        search_q: Optional[str] = None,
    ) -> Dict[str, Any]:
        with self.config.lock:
            units = self.config.units
            hours_ahead = self.config.hours_ahead
            home_name = self.config.location_name
            home_lat = self.config.latitude
            home_lon = self.config.longitude

        if search_q is not None:
            matched = search_cities_geocoding(search_q, count=5)
            enriched: List[Dict[str, Any]] = []
            if matched:
                with ThreadPoolExecutor(max_workers=min(5, len(matched))) as pool:
                    futures = [
                        (
                            c,
                            pool.submit(
                                fetch_weather_for_location,
                                c["name"],
                                c["lat"],
                                c["lon"],
                                units,
                                6,
                                c["country"],
                            ),
                        )
                        for c in matched
                    ]
                    for c, fut in futures:
                        try:
                            w = fut.result()
                            enriched.append({
                                "name": c["name"],
                                "country": c["country"],
                                "lat": c["lat"],
                                "lon": c["lon"],
                                "temperature": w["current"]["temperature"],
                                "temp_unit": w["temp_unit"],
                                "condition": w["current"]["condition"],
                                "icon": w["current"]["icon"],
                            })
                        except Exception:
                            enriched.append({
                                "name": c["name"],
                                "country": c["country"],
                                "lat": c["lat"],
                                "lon": c["lon"],
                            })
            return {"ok": True, "search_results": enriched, "demo_mode": self.demo_mode}

        target_name = home_name
        target_lat = home_lat
        target_lon = home_lon
        target_country = country

        if lat is not None and lon is not None:
            target_name = city or home_name
            target_lat = lat
            target_lon = lon
        elif city and city.strip().lower() != home_name.lower():
            q = city.strip()
            preset_hit = next((c for c in PRESET_CITIES if c["name"].lower() == q.lower()), None)
            if preset_hit:
                target_name = preset_hit["name"]
                target_lat = preset_hit["lat"]
                target_lon = preset_hit["lon"]
                target_country = preset_hit["country"]
            else:
                hits = search_cities_geocoding(q, count=1)
                if not hits:
                    raise WeatherFetchError(f"City '{q}' not found.")
                target_name = hits[0]["name"]
                target_lat = hits[0]["lat"]
                target_lon = hits[0]["lon"]
                target_country = hits[0]["country"]

        with ThreadPoolExecutor(max_workers=6) as pool:
            main_fut = pool.submit(
                fetch_weather_for_location,
                target_name,
                target_lat,
                target_lon,
                units,
                hours_ahead,
                target_country,
            )
            city_futs = [
                (
                    c,
                    pool.submit(
                        fetch_weather_for_location,
                        c["name"],
                        c["lat"],
                        c["lon"],
                        units,
                        6,
                        c["country"],
                    ),
                )
                for c in PRESET_CITIES
            ]

            main_weather = main_fut.result()
            cities_summary: List[Dict[str, Any]] = []
            for c, fut in city_futs:
                try:
                    cw = fut.result()
                    cities_summary.append({
                        "name": c["name"],
                        "country": c["country"],
                        "lat": c["lat"],
                        "lon": c["lon"],
                        "temperature": cw["current"]["temperature"],
                        "temp_unit": cw["temp_unit"],
                        "condition": cw["current"]["condition"],
                        "icon": cw["current"]["icon"],
                    })
                except Exception:
                    cities_summary.append({
                        "name": c["name"],
                        "country": c["country"],
                        "lat": c["lat"],
                        "lon": c["lon"],
                    })

        return {
            "ok": True,
            "weather": main_weather,
            "cities": cities_summary,
            "demo_mode": self.demo_mode,
        }

    def send_report(self) -> Dict[str, Any]:
        return run_report_pipeline(
            self.config,
            send_email=True,
            save_preview=False,
            smtp_factory=self.smtp_factory,
        )

    def preview_report(self) -> Dict[str, Any]:
        return run_report_pipeline(
            self.config,
            send_email=False,
            save_preview=False,
            smtp_factory=self.smtp_factory,
        )


def make_handler(runtime: AgentRuntime) -> type:
    """Create a request handler bound to the given AgentRuntime."""

    class DashboardHandler(BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.1"

        def log_message(self, format: str, *args: Any) -> None:
            # Suppress noisy default HTTP logs in tests; keep console clean
            pass

        def _is_local_request(self) -> bool:
            client_ip = self.client_address[0] if self.client_address else ""
            if client_ip not in ("127.0.0.1", "::1"):
                return False
            host_hdr = (self.headers.get("Host") or "").strip().lower()
            if host_hdr:
                host_only = host_hdr.split(":")[0]
                if host_only not in ("127.0.0.1", "localhost", "[::1]"):
                    return False
            return True

        def _send_bytes(self, status: int, content_type: str, body: bytes) -> None:
            self.send_response(status)
            self.send_header("Content-Type", content_type)
            self.send_header("Content-Length", str(len(body)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(body)

        def _send_json(self, status: int, payload: Dict[str, Any]) -> None:
            body = json.dumps(payload).encode("utf-8")
            self._send_bytes(status, "application/json; charset=utf-8", body)

        def _read_json_body(self) -> Dict[str, Any]:
            length = int(self.headers.get("Content-Length") or "0")
            if length <= 0:
                return {}
            if length > 1_000_000:
                raise ConfigError("Request body too large.")
            raw = self.rfile.read(length).decode("utf-8")
            data = json.loads(raw)
            if not isinstance(data, dict):
                raise ConfigError("JSON body must be an object.")
            return data

        def _dispatch(self, method: str) -> None:
            if not self._is_local_request():
                self._send_json(403, {"ok": False, "error": "Forbidden: localhost access only."})
                return

            parsed = urllib.parse.urlparse(self.path)
            path = parsed.path
            qs = urllib.parse.parse_qs(parsed.query)

            try:
                if method == "GET" and path == "/":
                    self._send_bytes(200, "text/html; charset=utf-8", DASHBOARD_HTML.encode("utf-8"))
                    return

                if method == "GET" and path == "/api/weather":
                    city = qs.get("city", [None])[0]
                    search_q = qs.get("q", [None])[0]
                    lat_s = qs.get("lat", [None])[0]
                    lon_s = qs.get("lon", [None])[0]
                    country = qs.get("country", [""])[0]
                    lat_v = float(lat_s) if lat_s is not None else None
                    lon_v = float(lon_s) if lon_s is not None else None
                    if lat_v is not None and not (-90.0 <= lat_v <= 90.0):
                        raise ConfigError("Invalid latitude.")
                    if lon_v is not None and not (-180.0 <= lon_v <= 180.0):
                        raise ConfigError("Invalid longitude.")
                    data = runtime.get_weather_dashboard_payload(
                        city=city, lat=lat_v, lon=lon_v, country=country, search_q=search_q
                    )
                    self._send_json(200, data)
                    return

                if method == "GET" and path == "/api/status":
                    st = runtime.scheduler.status()
                    st["ok"] = True
                    st["demo_mode"] = runtime.demo_mode
                    self._send_json(200, st)
                    return

                if method == "GET" and path == "/api/settings":
                    snap = runtime.config.snapshot()
                    snap["ok"] = True
                    self._send_json(200, snap)
                    return

                if method == "POST" and path == "/api/send":
                    res = runtime.send_report()
                    self._send_json(200, {
                        "ok": True,
                        "subject": res["subject"],
                        "recipients": res["recipients"],
                        "advice_available": res["advice_available"],
                        "advice_note": res["advice_note"],
                    })
                    return

                if method == "POST" and path == "/api/preview":
                    res = runtime.preview_report()
                    self._send_json(200, {
                        "ok": True,
                        "subject": res["subject"],
                        "text": res["text"],
                        "html": res["html"],
                        "advice_available": res["advice_available"],
                        "advice_note": res["advice_note"],
                    })
                    return

                if method == "POST" and path == "/api/scheduler/start":
                    runtime.scheduler.start(run_immediately=False)
                    st = runtime.scheduler.status()
                    st["ok"] = True
                    self._send_json(200, st)
                    return

                if method == "POST" and path == "/api/scheduler/stop":
                    runtime.scheduler.stop()
                    st = runtime.scheduler.status()
                    st["ok"] = True
                    self._send_json(200, st)
                    return

                if method == "POST" and path == "/api/groq/check":
                    res = check_groq_models(runtime.config)
                    status_code = 200 if res["ok"] else 400
                    self._send_json(status_code, res)
                    return

                if method == "POST" and path == "/api/gmail/test":
                    res = test_gmail_login(runtime.config, smtp_factory=runtime.smtp_factory)
                    status_code = 200 if res["ok"] else 400
                    self._send_json(status_code, res)
                    return

                if method == "PUT" and path == "/api/schedule":
                    body = self._read_json_body()
                    times = body.get("schedule_times")
                    interval = body.get("schedule_interval_minutes")
                    if times is None and interval is None:
                        raise ConfigError("Provide 'schedule_times' and/or 'schedule_interval_minutes'.")
                    if times is not None and not isinstance(times, list):
                        raise ConfigError("'schedule_times' must be a list of HH:MM strings.")
                    if interval is not None:
                        if isinstance(interval, bool) or not isinstance(interval, (int, float)):
                            raise ConfigError("'schedule_interval_minutes' must be an integer.")
                        interval = int(interval)
                    runtime.config.update_schedule(times, interval)
                    runtime.scheduler.refresh_schedule()
                    st = runtime.scheduler.status()
                    st["ok"] = True
                    self._send_json(200, st)
                    return

                if method == "PUT" and path == "/api/recipients":
                    body = self._read_json_body()
                    if "recipients" not in body:
                        raise ConfigError("Provide 'recipients' in request body.")
                    runtime.config.update_recipients(body["recipients"])
                    st = runtime.scheduler.status()
                    st["ok"] = True
                    self._send_json(200, st)
                    return

                if method == "POST" and path == "/api/exit":
                    self._send_json(200, {"ok": True, "message": "Shutting down."})
                    if runtime.shutdown_callback:
                        threading.Thread(target=runtime.shutdown_callback, daemon=True).start()
                    return

                self._send_json(404, {"ok": False, "error": f"Unknown endpoint: {method} {path}"})
            except (ConfigError, ValueError, json.JSONDecodeError) as exc:
                self._send_json(400, {"ok": False, "error": str(exc)})
            except (WeatherFetchError, EmailSendError) as exc:
                self._send_json(502, {"ok": False, "error": str(exc)})
            except Exception as exc:
                self._send_json(500, {"ok": False, "error": f"Server error: {exc}"})

        def do_GET(self) -> None:
            self._dispatch("GET")

        def do_POST(self) -> None:
            self._dispatch("POST")

        def do_PUT(self) -> None:
            self._dispatch("PUT")

    return DashboardHandler


class _LocalHTTPServer(ThreadingHTTPServer):
    """HTTP server that prevents silent port sharing on Windows."""

    allow_reuse_address = False

    def server_bind(self) -> None:
        if hasattr(socket, "SO_EXCLUSIVEADDRUSE"):
            self.socket.setsockopt(socket.SOL_SOCKET, socket.SO_EXCLUSIVEADDRUSE, 1)
        super().server_bind()


def start_web_server(
    runtime: AgentRuntime,
    port: int = 8000,
) -> ThreadingHTTPServer:
    """Start the localhost-only ThreadingHTTPServer."""
    handler_cls = make_handler(runtime)
    server = _LocalHTTPServer(("127.0.0.1", port), handler_cls)

    def shutdown_all() -> None:
        time.sleep(0.15)
        runtime.scheduler.stop()
        server.shutdown()

    runtime.shutdown_callback = shutdown_all
    return server


# =============================================================================
# OFFLINE SELF-TEST SUITE (--selftest)
# =============================================================================
def _sample_forecast_json(temp: float = 28.6) -> Dict[str, Any]:
    now_hour = "2026-12-16T07:00"
    hours = [f"2026-12-16T{h:02d}:00" for h in range(24)]
    return {
        "timezone": "Asia/Kolkata",
        "current": {
            "time": now_hour,
            "temperature_2m": temp,
            "relative_humidity_2m": 62,
            "apparent_temperature": temp + 1.2,
            "precipitation": 0.0,
            "weather_code": 2,
            "cloud_cover": 40,
            "wind_speed_10m": 14.5,
            "wind_gusts_10m": 24.0,
            "visibility": 10000,
        },
        "hourly": {
            "time": hours,
            "temperature_2m": [temp - 2 + (i % 6) for i in range(24)],
            "precipitation_probability": [10 if i < 12 else 55 for i in range(24)],
            "precipitation": [0.0 if i < 12 else 1.4 for i in range(24)],
            "weather_code": [2 if i < 12 else 61 for i in range(24)],
            "wind_speed_10m": [12.0 + (i % 5) for i in range(24)],
            "wind_gusts_10m": [20.0 + (i % 7) for i in range(24)],
            "uv_index": [max(0.0, 7.0 - abs(12 - i) * 0.8) for i in range(24)],
            "visibility": [10000 for _ in range(24)],
        },
        "daily": {
            "time": ["2026-12-16", "2026-12-17", "2026-12-18"],
            "weather_code": [2, 61, 0],
            "temperature_2m_max": [30.0, 27.0, 29.0],
            "temperature_2m_min": [20.0, 19.0, 18.5],
            "precipitation_probability_max": [55, 75, 10],
            "uv_index_max": [7.5, 5.0, 8.0],
            "sunrise": ["2026-12-16T06:35", "2026-12-17T06:36", "2026-12-18T06:36"],
            "sunset": ["2026-12-16T17:58", "2026-12-17T17:58", "2026-12-18T17:59"],
        },
    }


def _sample_aqi_json() -> Dict[str, Any]:
    return {
        "current": {
            "us_aqi": 42,
            "pm2_5": 10.2,
            "pm10": 18.4,
            "ozone": 61.0,
        }
    }


def run_selftest() -> bool:
    """Run comprehensive offline unit and API tests with mocked external services."""
    import tempfile

    class FakeSMTP:
        sent_records: List[Dict[str, Any]] = []
        login_records: List[Tuple[str, str]] = []
        quit_called = 0

        def __init__(self, host: str, port: int) -> None:
            self.host = host
            self.port = port

        def __enter__(self) -> "FakeSMTP":
            return self

        def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
            return None

        def login(self, user: str, password: str) -> None:
            FakeSMTP.login_records.append((user, password))

        def sendmail(self, from_addr: str, to_addrs: List[str], msg_str: str) -> None:
            FakeSMTP.sent_records.append({
                "from": from_addr,
                "to": list(to_addrs),
                "msg": msg_str,
            })

        def quit(self) -> None:
            FakeSMTP.quit_called += 1

    class SkylineSelfTests(unittest.TestCase):
        def setUp(self) -> None:
            self.tmpdir = tempfile.TemporaryDirectory()
            self.settings_path = Path(self.tmpdir.name) / "settings.json"
            FakeSMTP.sent_records.clear()
            FakeSMTP.login_records.clear()
            FakeSMTP.quit_called = 0

            self.env_patch = patch.dict(
                os.environ,
                {
                    "GROQ_API_KEY": "gsk_test_secret_1234567890",
                    "GMAIL_ADDRESS": "sender@example.com",
                    "GMAIL_APP_PASSWORD": "abcd efgh ijkl mnop",
                    "EMAIL_RECIPIENT": "alice@example.com, bob@example.com",
                },
                clear=False,
            )
            self.env_patch.start()
            self.config = AppConfig(settings_path=self.settings_path)

        def tearDown(self) -> None:
            self.env_patch.stop()
            self.tmpdir.cleanup()

        def _mock_http(self, fail_groq: bool = False, fail_forecast: bool = False) -> Callable[..., Dict[str, Any]]:
            def handler(url: str, **kwargs: Any) -> Dict[str, Any]:
                if OPEN_METEO_FORECAST_URL in url:
                    if fail_forecast:
                        raise RuntimeError("Open-Meteo timeout")
                    return _sample_forecast_json()
                if OPEN_METEO_AQI_URL in url:
                    return _sample_aqi_json()
                if OPEN_METEO_GEOCODE_URL in url:
                    return {
                        "results": [
                            {"name": "Paris", "country": "France", "admin1": "Ile-de-France", "latitude": 48.8566, "longitude": 2.3522}
                        ]
                    }
                if GROQ_CHAT_URL in url:
                    if fail_groq:
                        raise RuntimeError("Groq 503 error")
                    advice_json = {
                        "headline": "Warm morning ☀️, showers later <script>alert(1)</script>",
                        "items": [
                            {"topic": "Umbrella & Rain Gear ☔", "advice": "Carry a compact umbrella after noon 🌧️.", "priority": "Important"},
                            {"topic": "Clothing", "advice": "Light cotton layers suit 29°C.", "priority": "Normal"},
                            {"topic": "Sun & Air Quality", "advice": "Good AQI 42; use SPF near midday.", "priority": "Normal"},
                            {"topic": "Best Time to Go Out", "advice": "Morning 07:00 to 11:00 is driest.", "priority": "Normal"},
                            {"topic": "Car", "advice": "Watch for wet roads after 12:00.", "priority": "Normal"},
                            {"topic": "Bike 🚲", "advice": "Gusts up to 26 km/h require steady grip.", "priority": "Important"},
                        ],
                    }
                    return {"choices": [{"message": {"content": json.dumps(advice_json)}}]}
                if GROQ_MODELS_URL in url:
                    return {"data": [{"id": self.config.groq_model}, {"id": "llama-3.1-8b-instant"}]}
                raise AssertionError(f"Unexpected URL in mock: {url}")

            return handler

        def test_full_flow_emoji_strip_spaces_and_multi_recipients(self) -> None:
            with patch.object(sys.modules[__name__], "http_json", side_effect=self._mock_http()):
                res = run_report_pipeline(self.config, send_email=True, smtp_factory=FakeSMTP)

            self.assertTrue(res["advice_available"])
            self.assertEqual(len(FakeSMTP.login_records), 1)
            # Spaces stripped from Gmail app password
            self.assertEqual(FakeSMTP.login_records[0], ("sender@example.com", "abcdefghijklmnop"))
            # Multiple recipients
            self.assertEqual(len(FakeSMTP.sent_records), 1)
            self.assertEqual(FakeSMTP.sent_records[0]["to"], ["alice@example.com", "bob@example.com"])
            # Emojis stripped and XSS escaped in HTML
            self.assertNotIn("☀", res["text"])
            self.assertNotIn("☔", res["html"])
            self.assertNotIn("🚲", res["html"])
            self.assertNotIn("<script>alert(1)</script>", res["html"])
            self.assertIn("&lt;script&gt;alert(1)&lt;/script&gt;", res["html"])
            self.assertIn("Important", res["html"])

        def test_fallback_when_groq_fails(self) -> None:
            with patch.object(sys.modules[__name__], "http_json", side_effect=self._mock_http(fail_groq=True)):
                res = run_report_pipeline(self.config, send_email=True, smtp_factory=FakeSMTP)

            self.assertFalse(res["advice_available"])
            self.assertIn("Advice unavailable", res["text"])
            self.assertIn("Advice unavailable", res["html"])
            self.assertEqual(len(FakeSMTP.sent_records), 1)

        def test_no_email_sent_when_weather_fails(self) -> None:
            with patch.object(sys.modules[__name__], "http_json", side_effect=self._mock_http(fail_forecast=True)):
                with self.assertRaises(WeatherFetchError):
                    run_report_pipeline(self.config, send_email=True, smtp_factory=FakeSMTP)
            self.assertEqual(len(FakeSMTP.sent_records), 0)

        def test_scheduler_next_run_logic(self) -> None:
            # Same-day slot
            t1 = datetime(2026, 12, 16, 6, 30, 0)
            self.assertEqual(compute_next_run(t1, ["07:00", "18:00"], 0), datetime(2026, 12, 16, 7, 0, 0))
            # Later same-day slot
            t2 = datetime(2026, 12, 16, 9, 0, 0)
            self.assertEqual(compute_next_run(t2, ["07:00", "18:00"], 0), datetime(2026, 12, 16, 18, 0, 0))
            # Next-day rollover
            t3 = datetime(2026, 12, 16, 19, 15, 0)
            self.assertEqual(compute_next_run(t3, ["07:00", "18:00"], 0), datetime(2026, 12, 17, 7, 0, 0))
            # Interval overrides times
            self.assertEqual(compute_next_run(t3, ["07:00", "18:00"], 45), datetime(2026, 12, 16, 20, 0, 0))

        def test_all_api_endpoints_and_validation(self) -> None:
            runtime = AgentRuntime(self.config, demo_mode=True, smtp_factory=FakeSMTP)
            server = start_web_server(runtime, port=0)
            port = server.server_address[1]
            t = threading.Thread(target=server.serve_forever, daemon=True)
            t.start()

            def call(path: str, method: str = "GET", body: Optional[Dict[str, Any]] = None, host: Optional[str] = None) -> Tuple[int, str]:
                data_b = json.dumps(body).encode("utf-8") if body is not None else None
                headers = {"Content-Type": "application/json"} if body is not None else {}
                if host:
                    headers["Host"] = host
                req = urllib.request.Request(f"http://127.0.0.1:{port}{path}", data=data_b, headers=headers, method=method)
                try:
                    with urllib.request.urlopen(req, timeout=5) as r:
                        return r.status, r.read().decode("utf-8")
                except urllib.error.HTTPError as exc:
                    return exc.code, exc.read().decode("utf-8")

            try:
                with patch.object(sys.modules[__name__], "http_json", side_effect=self._mock_http()):
                    # Dashboard HTML
                    code, body = call("/")
                    self.assertEqual(code, 200)
                    self.assertIn("Skyline Weather Agent", body)

                    # Non-localhost Host rejected
                    code, _ = call("/api/status", host="evil.example.com")
                    self.assertEqual(code, 403)

                    # Weather & city search
                    code, body = call("/api/weather")
                    self.assertEqual(code, 200)
                    self.assertEqual(json.loads(body)["weather"]["location"]["name"], self.config.location_name)

                    code, body = call("/api/weather?city=Paris")
                    self.assertEqual(code, 200)
                    self.assertEqual(json.loads(body)["weather"]["location"]["name"], "Paris")

                    code, body = call("/api/weather?q=Paris")
                    self.assertEqual(code, 200)
                    self.assertEqual(len(json.loads(body)["search_results"]), 1)

                    # Status
                    code, body = call("/api/status")
                    self.assertEqual(code, 200)
                    self.assertFalse(json.loads(body)["running"])

                    # Start & stop scheduler
                    code, body = call("/api/scheduler/start", method="POST")
                    self.assertEqual(code, 200)
                    self.assertTrue(json.loads(body)["running"])

                    code, body = call("/api/scheduler/stop", method="POST")
                    self.assertEqual(code, 200)
                    self.assertFalse(json.loads(body)["running"])

                    # Preview & send
                    code, body = call("/api/preview", method="POST")
                    self.assertEqual(code, 200)
                    self.assertIn("html", json.loads(body))

                    code, body = call("/api/send", method="POST")
                    self.assertEqual(code, 200)
                    self.assertTrue(json.loads(body)["ok"])

                    # Groq check & Gmail test
                    code, body = call("/api/groq/check", method="POST")
                    self.assertEqual(code, 200)
                    self.assertTrue(json.loads(body)["configured_found"])

                    code, body = call("/api/gmail/test", method="POST")
                    self.assertEqual(code, 200)
                    self.assertGreaterEqual(FakeSMTP.quit_called, 1)

                    # Schedule validation & persistence
                    code, _ = call("/api/schedule", method="PUT", body={"schedule_times": ["25:99"], "schedule_interval_minutes": 0})
                    self.assertEqual(code, 400)
                    code, _ = call("/api/schedule", method="PUT", body={"schedule_times": ["08:30"], "schedule_interval_minutes": -5})
                    self.assertEqual(code, 400)
                    code, body = call("/api/schedule", method="PUT", body={"schedule_times": ["08:30", "19:45"], "schedule_interval_minutes": 0})
                    self.assertEqual(code, 200)
                    self.assertEqual(json.loads(body)["schedule_times"], ["08:30", "19:45"])

                    # Recipients validation & persistence
                    code, _ = call("/api/recipients", method="PUT", body={"recipients": ["bad-email"]})
                    self.assertEqual(code, 400)
                    code, body = call("/api/recipients", method="PUT", body={"recipients": "one@example.com, two@example.com"})
                    self.assertEqual(code, 200)
                    self.assertEqual(json.loads(body)["recipients"], ["one@example.com", "two@example.com"])

                    # Settings masking check
                    code, body = call("/api/settings")
                    self.assertEqual(code, 200)
                    self.assertNotIn("gsk_test_secret_1234567890", body)
                    self.assertNotIn("abcdefghijklmnop", body)

                    # Exit endpoint
                    code, body = call("/api/exit", method="POST")
                    self.assertEqual(code, 200)
                    self.assertTrue(json.loads(body)["ok"])
            finally:
                time.sleep(0.25)
                runtime.scheduler.stop()
                server.shutdown()
                server.server_close()

    suite = unittest.defaultTestLoader.loadTestsFromTestCase(SkylineSelfTests)
    result = unittest.TextTestRunner(verbosity=2).run(suite)
    return result.wasSuccessful()


# =============================================================================
# CLI ENTRYPOINT
# =============================================================================
def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description="Skyline Weather Agent")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--now", action="store_true", help="Fetch weather, generate advice, send one report, and exit.")
    mode.add_argument("--dry-run", action="store_true", help="Fetch weather + Groq advice, print report, save weather_preview.html, send nothing.")
    mode.add_argument("--selftest", action="store_true", help="Run offline test suite with mocked Open-Meteo, Groq, and SMTP.")
    mode.add_argument("--web", action="store_true", help="Start the local dashboard server on http://127.0.0.1:<port>.")
    parser.add_argument("--port", type=int, default=8000, help="Port for --web server (default: 8000).")
    return parser.parse_args(argv)


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)

    if args.selftest:
        ok = run_selftest()
        return 0 if ok else 1

    try:
        config = AppConfig()
    except ConfigError as exc:
        log_msg(f"Configuration error: {exc}", "ERROR")
        return 2

    if not (1 <= args.port <= 65535):
        log_msg(f"Invalid --port {args.port}. Must be 1..65535.", "ERROR")
        return 2

    if args.dry_run:
        log_msg(f"Running dry-run for {config.location_name} ({config.latitude}, {config.longitude})...")
        try:
            res = run_report_pipeline(config, send_email=False, save_preview=True)
            print("\n" + "=" * 60)
            print(res["text"])
            print("=" * 60)
            log_msg(f"Saved HTML preview to {PREVIEW_FILE}")
            return 0
        except Exception as exc:
            log_msg(f"Dry-run failed: {exc}", "ERROR")
            return 1

    if args.now:
        log_msg(f"Sending immediate weather report for {config.location_name}...")
        try:
            res = run_report_pipeline(config, send_email=True, save_preview=False)
            log_msg(f"Sent report '{res['subject']}' to {', '.join(res['recipients'])}.")
            return 0
        except Exception as exc:
            log_msg(f"Report send failed: {exc}", "ERROR")
            return 1

    runtime = AgentRuntime(config)

    if args.web:
        try:
            server = start_web_server(runtime, port=args.port)
        except OSError as exc:
            log_msg(f"Could not bind web server to 127.0.0.1:{args.port}: {exc}", "ERROR")
            return 1

        runtime.scheduler.start(run_immediately=config.send_on_start)
        log_msg(f"Dashboard running at http://127.0.0.1:{args.port} (localhost only)")
        log_msg(f"Scheduler active: times={config.schedule_times}, interval={config.schedule_interval_minutes}m")

        def handle_sig(signum: int, frame: Any) -> None:
            threading.Thread(target=lambda: (runtime.scheduler.stop(), server.shutdown()), daemon=True).start()

        signal.signal(signal.SIGINT, handle_sig)
        if hasattr(signal, "SIGTERM"):
            signal.signal(signal.SIGTERM, handle_sig)

        try:
            server.serve_forever()
        finally:
            runtime.scheduler.stop()
            server.server_close()
            log_msg("Skyline Weather Agent stopped.")
        return 0

    # Default console scheduler mode
    log_msg(f"Starting Skyline Weather Agent scheduler for {config.location_name} ({config.units}).")
    if config.schedule_interval_minutes > 0:
        log_msg(f"Schedule: every {config.schedule_interval_minutes} minutes.")
    else:
        log_msg(f"Schedule times: {', '.join(config.schedule_times)}")

    if not config.gmail_address or not config.gmail_app_password or not config.recipients:
        log_msg("Warning: Gmail credentials or recipients are incomplete; scheduled sends will fail until configured.", "WARN")

    runtime.scheduler.start(run_immediately=config.send_on_start)
    stop_event = threading.Event()

    def handle_console_sig(signum: int, frame: Any) -> None:
        stop_event.set()

    signal.signal(signal.SIGINT, handle_console_sig)
    if hasattr(signal, "SIGTERM"):
        signal.signal(signal.SIGTERM, handle_console_sig)

    try:
        while not stop_event.is_set():
            stop_event.wait(timeout=1.0)
    finally:
        runtime.scheduler.stop()
        log_msg("Scheduler stopped.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
