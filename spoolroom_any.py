# /// script
# requires-python = ">=3.10"
# dependencies = []
#
# [tool.orcaslicer.plugin]
# name = "Spoolroom"
# description = "Your Spoolroom spools in OrcaSlicer: after every slice, see whether each filament's spool has enough left."
# author = "Ironstone Foundry"
# version = "0.23.3"
# ///
"""Spoolroom for OrcaSlicer 2.5.

A "Spoolroom" tab that lists the member's spools (grams left, color,
material, where it is) and, after every slice, says per filament slot whether
the spool chosen for it finishes with grams to spare or is short.

How it talks to Spoolroom:

- Connecting: the member makes a code in Spoolroom (Settings → Printers &
  connections → OrcaSlicer) and types it here. POST /api/orcaslicer/pair
  exchanges it, once, for an API key that reads. The key is kept in this
  plugin's own storage folder (orca.host.plugin.storage()); OrcaSlicer has no
  secret store for plugins, so the key can write only two things and can be
  disconnected in Spoolroom at any time.
- Reading: GET /api/v1/spools and the linked printer's slots with that key.
  Its two writes: "Set loaded filament" (PUT /api/v1/printers/{id}/loaded,
  only when the member saves it) and the plan (PUT
  /api/v1/printers/{id}/orcaslicer-plan, the roll chosen for each filament).
  Spoolroom charges a print sent from here by the plan and, where the printer
  says which tool fed each filament, sets its loaded filament from it.
  Nothing else is ever written.
- Slicing: the grams per filament come from the comments OrcaSlicer writes into
  the sliced G-code ("; filament used [g] = …"), read from the path
  GCodeExportFinished reports. OrcaSlicer asks once before the plugin may read
  it.

The logic below the "OrcaSlicer glue" line is the only part that touches the
`orca` module; everything above it is plain Python with its own tests.
"""

from __future__ import annotations

import json
import math
import os
import platform
import re
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from dataclasses import dataclass, field
from typing import Any, Callable, Iterable, Optional

PLUGIN_VERSION = "0.23.3"
BASE_URL = os.environ.get("SPOOLROOM_URL", "https://spoolroom.app").rstrip("/")
STATE_FILE = "spoolroom.json"
HTTP_TIMEOUT_S = 15

# Sliced G-code is read at its head (Orca's HEADER_BLOCK) and its tail (the
# "; filament used" footer), never whole: a sliced file can run to hundreds of
# megabytes, and the comments this needs are in the first and last few KB.
GCODE_HEAD_BYTES = 128 * 1024
GCODE_TAIL_BYTES = 512 * 1024
# A .gcode.3mf is a ZIP; only its slice_info.config is read, and only when it
# is small. The same refusal the app's file reader makes.
MAX_SLICE_INFO_BYTES = 4 * 1024 * 1024


# ---------------------------------------------------------------------------
# Reading a sliced file
# ---------------------------------------------------------------------------


@dataclass
class SlotUsage:
    slot: int  # 1-based, the filament's position in OrcaSlicer
    grams: float


def _number_list(text: str, pattern: str) -> list[float]:
    match = re.search(pattern, text, re.MULTILINE)
    if not match:
        return []
    out: list[float] = []
    for part in match.group(1).split(","):
        try:
            out.append(float(part.strip()))
        except ValueError:
            out.append(0.0)
    return out


def parse_gcode_usage(text: str) -> list[SlotUsage]:
    """Grams per filament slot from OrcaSlicer's G-code comments.

    The same reading as the app's parseGcode: the footer's
    "; filament used [g] = a,b,c" first, else the HEADER_BLOCK's
    "; total filament weight [g] : a,b,c", else the single total as slot 1.
    Slots that use nothing are left out.
    """
    grams = _number_list(text, r"^;\s*filament used \[g\]\s*[=:]\s*(.+)$")
    if not grams:
        grams = _number_list(text, r"^;\s*total filament weight \[g\]\s*[=:]\s*(.+)$")
    slots = [SlotUsage(i + 1, round(g, 2)) for i, g in enumerate(grams) if g > 0]
    if not slots:
        total = re.search(r"^;\s*total filament used \[g\]\s*[=:]\s*([\d.]+)", text, re.MULTILINE)
        if total:
            g = round(float(total.group(1)), 2)
            if g > 0:
                slots = [SlotUsage(1, g)]
    return slots


def parse_slice_info_usage(xml: str) -> list[SlotUsage]:
    """Grams per filament from a .gcode.3mf's Metadata/slice_info.config."""
    slots: list[SlotUsage] = []
    for match in re.finditer(r"<filament\s+([^>]*)/?>", xml):
        attrs = dict(re.findall(r'([\w:-]+)\s*=\s*"([^"]*)"', match.group(1)))
        try:
            grams = float(attrs.get("used_g", ""))
        except ValueError:
            continue
        if grams <= 0:
            continue
        try:
            slot = int(attrs.get("id", "0")) or len(slots) + 1
        except ValueError:
            slot = len(slots) + 1
        slots.append(SlotUsage(slot, round(grams, 2)))
    return slots


def read_head_and_tail(path: str) -> str:
    with open(path, "rb") as handle:
        size = os.fstat(handle.fileno()).st_size
        if size <= GCODE_HEAD_BYTES + GCODE_TAIL_BYTES:
            data = handle.read()
        else:
            head = handle.read(GCODE_HEAD_BYTES)
            handle.seek(size - GCODE_TAIL_BYTES)
            data = head + b"\n" + handle.read()
    return data.decode("utf-8", errors="replace")


def read_sliced_file(path: str) -> list[SlotUsage]:
    """Grams per slot from a sliced .gcode or .gcode.3mf; [] when none found."""
    if path.lower().endswith(".3mf"):
        with zipfile.ZipFile(path) as archive:
            for info in archive.infolist():
                name = info.filename.lower()
                if name.endswith("slice_info.config") and info.file_size <= MAX_SLICE_INFO_BYTES:
                    return parse_slice_info_usage(archive.read(info).decode("utf-8", "replace"))
        return []
    return parse_gcode_usage(read_head_and_tail(path))


# ---------------------------------------------------------------------------
# Spools and the check
# ---------------------------------------------------------------------------


def spool_title(spool: dict) -> str:
    """"Polymaker PolyTerra PLA, Charcoal": vendor, filament, color, each
    said once. Catalog names often carry the vendor or the color already
    ("Elegoo PLA Black" + "Black"), so neither is repeated."""
    vendor = (spool.get("vendorName") or "").strip()
    filament = (spool.get("filamentName") or "").strip()
    if vendor and filament.lower().startswith(vendor.lower()):
        vendor = ""
    name = " ".join(p for p in [vendor, filament] if p) or spool.get("material") or "Spool"
    color = (spool.get("colorName") or "").strip()
    if color and color.lower() not in name.lower():
        return f"{name}, {color}"
    return name


def fill_fraction(spool: dict) -> Optional[float]:
    """How full the spool is, 0 to 1, against its net weight; None unknown."""
    try:
        net = float(spool.get("netWeightG") or spool.get("initialNetG") or 0)
        left = float(spool.get("remainingG") or 0)
    except (TypeError, ValueError):
        return None
    if net <= 0:
        return None
    return max(0.0, min(1.0, left / net))


# Low: under 15% of the spool, or under 100 g. The same feel as the app's
# low-stock line, without its per-workspace threshold (which the API does not
# expose), so the plugin says "low" and never "reorder".
LOW_FRACTION = 0.15
LOW_GRAMS = 100.0


def is_low(spool: dict) -> bool:
    left = float(spool.get("remainingG") or 0)
    frac = fill_fraction(spool)
    return left < LOW_GRAMS or (frac is not None and frac < LOW_FRACTION)


def spool_place(spool: dict) -> Optional[str]:
    place = spool.get("locationName") or spool.get("location")
    spot = spool.get("spotName")
    if place and spot:
        return f"{place} · {spot}"
    return place or None


def in_use(spool: dict) -> bool:
    """A spool worth offering: not finished, archived or given away."""
    return str(spool.get("status", "")).lower() not in {"empty", "archived", "finished", "gone"}


def _hex_rgb(value: Any) -> Optional[tuple[int, int, int]]:
    """A six-digit sRGB hex ("#" optional), or None. An eight-digit
    #RRGGBBAA from OrcaSlicer is read as its color unless it is fully
    transparent (alpha 00), which is no color at all (the app's hexToLab)."""
    text = str(value or "").strip().lstrip("#")
    if len(text) == 8:
        if text[6:].lower() == "00":
            return None
        text = text[:6]
    if len(text) != 6:
        return None
    try:
        return (int(text[0:2], 16), int(text[2:4], 16), int(text[4:6], 16))
    except ValueError:
        return None


# Color difference: CIEDE2000, the app's rule, ported line for line (Sharma,
# Wu & Dalal 2005, kL = kC = kH = 1, sRGB -> XYZ D65 -> CIELAB). RGB distance
# rates near-black pairs as far apart and saturated neighbors as close, the
# opposite of what an eye sees.

_RAD = math.pi / 180
_POW25_7 = 25**7


def _linear(channel: int) -> float:
    c = channel / 255
    return c / 12.92 if c <= 0.04045 else ((c + 0.055) / 1.055) ** 2.4


def _lab_f(t: float) -> float:
    return t ** (1 / 3) if t > 216 / 24389 else ((24389 / 27) * t + 16) / 116


def hex_to_lab(value: Any) -> Optional[tuple[float, float, float]]:
    rgb = _hex_rgb(value)
    if rgb is None:
        return None
    r, g, b = (_linear(c) for c in rgb)
    x = (0.4124564 * r + 0.3575761 * g + 0.1804375 * b) / 0.95047
    y = 0.2126729 * r + 0.7151522 * g + 0.072175 * b
    z = (0.0193339 * r + 0.119192 * g + 0.9503041 * b) / 1.08883
    fx, fy, fz = _lab_f(x), _lab_f(y), _lab_f(z)
    return (116 * fy - 16, 500 * (fx - fy), 200 * (fy - fz))


def _hue_deg(a: float, b: float) -> float:
    if a == 0 and b == 0:
        return 0.0
    h = math.atan2(b, a) / _RAD
    return h + 360 if h < 0 else h


def ciede2000(lab1: tuple[float, float, float], lab2: tuple[float, float, float]) -> float:
    """CIEDE2000 delta E between two CIELAB colors."""
    l1, a1, b1 = lab1
    l2, a2, b2 = lab2
    c_bar = (math.hypot(a1, b1) + math.hypot(a2, b2)) / 2
    g = 0.5 * (1 - math.sqrt(c_bar**7 / (c_bar**7 + _POW25_7)))
    ap1, ap2 = (1 + g) * a1, (1 + g) * a2
    cp1, cp2 = math.hypot(ap1, b1), math.hypot(ap2, b2)
    hp1, hp2 = _hue_deg(ap1, b1), _hue_deg(ap2, b2)

    d_l = l2 - l1
    d_c = cp2 - cp1
    dh = 0.0
    if cp1 * cp2 != 0:
        dh = hp2 - hp1
        if dh > 180:
            dh -= 360
        elif dh < -180:
            dh += 360
    d_h = 2 * math.sqrt(cp1 * cp2) * math.sin((dh * _RAD) / 2)

    l_bar = (l1 + l2) / 2
    cp_bar = (cp1 + cp2) / 2
    h_bar = hp1 + hp2
    if cp1 * cp2 != 0:
        if abs(hp1 - hp2) > 180:
            h_bar = (hp1 + hp2 + (360 if hp1 + hp2 < 360 else -360)) / 2
        else:
            h_bar = (hp1 + hp2) / 2
    t = (
        1
        - 0.17 * math.cos((h_bar - 30) * _RAD)
        + 0.24 * math.cos(2 * h_bar * _RAD)
        + 0.32 * math.cos((3 * h_bar + 6) * _RAD)
        - 0.2 * math.cos((4 * h_bar - 63) * _RAD)
    )
    d_theta = 30 * math.exp(-(((h_bar - 275) / 25) ** 2))
    r_c = 2 * math.sqrt(cp_bar**7 / (cp_bar**7 + _POW25_7))
    s_l = 1 + (0.015 * (l_bar - 50) ** 2) / math.sqrt(20 + (l_bar - 50) ** 2)
    s_c = 1 + 0.045 * cp_bar
    s_h = 1 + 0.015 * cp_bar * t
    r_t = -math.sin(2 * d_theta * _RAD) * r_c
    return math.sqrt(
        (d_l / s_l) ** 2 + (d_c / s_c) ** 2 + (d_h / s_h) ** 2 + r_t * (d_c / s_c) * (d_h / s_h)
    )


def color_distance(a: Any, b: Any) -> Optional[float]:
    """CIEDE2000 between two hex colors; None when either is not a color."""
    la, lb = hex_to_lab(a), hex_to_lab(b)
    return ciede2000(la, lb) if la is not None and lb is not None else None


# Material families, by the text they were read from. By hand: functools is
# not among the imports the public export allows.
# As many as the most spools one shelf may have (SPOOLS_MAX_PAGES), so one
# shelf never makes the store start over.
KEPT_MAX = 100_000
_FAMILIES: dict = {}
_MATERIAL_KEYS: dict = {}


def _kept(store: dict, key: Any, work: Callable) -> Any:
    """work(key), worked out once. The store starts over when full."""
    try:
        return store[key]
    except KeyError:
        pass
    if len(store) >= KEPT_MAX:
        store.clear()
    answer = store[key] = work(key)
    return answer


# The app's color match bands, under the app's own name:
# upper delta E of each, inclusive; above "similar" is "far".
MATCH_BAND_MAX_DELTA_E = (("match", 2.0), ("close", 5.0), ("similar", 12.0))


def match_band(delta_e: float) -> str:
    for name, limit in MATCH_BAND_MAX_DELTA_E:
        if delta_e <= limit:
            return name
    return "far"


# Two more of the app's limits. The farthest delta E at which a shared color
# family alone may put a spool forward: sky blue and navy are both Blue and 67
# apart.
FAMILY_ALONE_MAX_DELTA_E = 25.0
# A color picks a spool, or a printer's slot, only when nothing else is within
# this much of it; nearer, the two are a coin flip and the member is asked.
COLOR_MATCH_AMBIGUITY_DELTA_E = 3.0


def _oklch(rgb: tuple[int, int, int]) -> tuple[float, float, float]:
    """OKLCH (Björn Ottosson's OKLab in polar form): lightness 0 to 1, chroma
    from 0, hue in degrees. An equal step looks about equally big anywhere."""
    r, g, b = (_linear(c) for c in rgb)
    long = (0.4122214708 * r + 0.5363325363 * g + 0.0514459929 * b) ** (1 / 3)
    mid = (0.2119034982 * r + 0.6806995451 * g + 0.1073969566 * b) ** (1 / 3)
    short = (0.0883024619 * r + 0.2817188376 * g + 0.6299787005 * b) ** (1 / 3)
    red_green = 1.9779984951 * long - 2.428592205 * mid + 0.4505937099 * short
    yellow_blue = 0.0259040371 * long + 0.7827717662 * mid - 0.808675766 * short
    return (
        0.2104542553 * long + 0.793617785 * mid - 0.0040720468 * short,
        math.hypot(red_green, yellow_blue),
        (math.atan2(yellow_blue, red_green) / _RAD + 360) % 360,
    )


def color_family(value: Any) -> Optional[str]:
    """The family a person would name one color by ("Blue", "Grey"), the app's
    borders ported line for line; None when it is no color. Only for comparing
    here: the app's families are never shown or stored by the plugin."""
    rgb = _hex_rgb(value)
    if rgb is None:
        return None
    l, c, h = _oklch(rgb)
    # Too dark for a tint to show.
    if l < 0.18:
        return "Black"
    # Neutrals: too little chroma to have a hue. Pale warm colors get more room.
    warm = 50 <= h < 115
    dark = l < 0.34
    if c < (0.025 if dark else 0.03 if l < 0.85 else 0.045 if warm else 0.025):
        if dark:
            return "Black"
        return "White" if l >= (0.8 if warm and c >= 0.01 else 0.88) else "Grey"
    # Brown is a muted or a dark orange.
    if 10 <= h < 35 and c < 0.07 and l < 0.65:
        return "Brown"
    if 35 <= h < 100:
        muted = c < (0.08 if h < 65 and l >= 0.8 else 0.1) and l < (0.72 if h < 45 else 0.85)
        if muted or (c < 0.15 and l < 0.65) or l < 0.5:
            return "Brown"
    # Red, and its light side pink.
    if h >= 345 or h < (45 if c < 0.1 else 35):
        if l >= (0.72 if 15 <= h < 45 else 0.54):
            return "Pink"
        return "Purple" if 345 <= h < 355 else "Red"
    if h < 75:
        return "Orange"
    # A bright yellow may lean green, a dark one is olive.
    if h < (118 if l >= 0.9 else 111 if l >= 0.7 else 100):
        return "Yellow"
    if h < 185:
        return "Green"
    if h < 212:
        return "Cyan"
    # Navy leans further toward purple than a lighter blue does.
    if h < (288 if dark else 282):
        return "Blue"
    return "Pink" if h >= 325 and l >= 0.62 else "Purple"


def spool_color(spool: dict) -> Any:
    """The color to match against: the colorimeter-measured one when the
    spool's product has one (`measuredHex`, Spoolroom 2026-11-21), else the
    maker's `colorHex`. The app's matcher makes the same choice."""
    return spool.get("measuredHex") or spool.get("colorHex")


_LISTED_HEX = re.compile(r"(?<![0-9a-f])[0-9a-f]{6}(?![0-9a-f])", re.I)


def color_key(spool: dict) -> tuple[str, str]:
    """(its color, its list of colors when it is multicolor): what decides how
    a spool compares, so spools of one color are worked out once."""
    return (str(spool_color(spool) or ""), str(spool.get("multiColorHexes") or ""))


def read_color(color: Any, several: str = "") -> tuple[list, Optional[str]]:
    """(every color as CIELAB, its family). A multicolor spool has no family."""
    labs = [hex_to_lab(c) for c in _LISTED_HEX.findall(several) or [color]]
    return [lab for lab in labs if lab is not None], None if several else color_family(color)


def compare_read(asked: tuple, roll: tuple) -> tuple[float, Optional[str]]:
    """(delta E to the roll's nearest color, the family both share) of two
    colors from read_color. Infinity when either has no color; no family when
    they differ, or when either is multicolor or unknown."""
    delta_e = min((ciede2000(a, b) for a in asked[0] for b in roll[0]), default=math.inf)
    return delta_e, asked[1] if asked[1] == roll[1] else None


def compare_colors(asked: Any, spool: dict) -> tuple[float, Optional[str]]:
    """The color a slicer or a printer names, beside a spool's (compare_read)."""
    return compare_read(read_color(asked), read_color(*color_key(spool)))


def family_may_place(delta_e: float, family: Optional[str]) -> bool:
    """Whether the shared family alone is reason enough to put a spool forward.
    The caller still has to know that no other spool fits."""
    return family is not None and delta_e <= FAMILY_ALONE_MAX_DELTA_E


def color_tier(delta_e: float, family: Optional[str]) -> int:
    """0 is listed before 1, nearest first within each: a spool of the same
    family goes before any other, and so does a "close" one across a family's
    border, since the borders are lines."""
    return 0 if family is not None or match_band(delta_e) in ("match", "close") else 1


@dataclass(frozen=True)
class Suggestion:
    """What a filament's color says about the shelf. `basis`: "near" (within
    the similar band), "family" (further off, but the only product of that
    color family), "tied" (two products or more fit: ask) or "none"."""

    spool_id: Optional[int]
    basis: str


def suggest_spool(
    slot_color: Any, slot_material: Any, spools: list[dict], compare: Callable = compare_colors
) -> Suggestion:
    """The spool that most likely feeds this slot, by the app's rule for a
    slicer file's color, over spools of the slot's material family:

    1. "near": the product of the nearest color within the "similar" band,
       first among rolls of the very material named (PLA for "PLA"); when that
       places nothing, among the whole family (PLA+, PLA HF, Matte PLA too).
    2. "family": with none that near, the only product of the color's family,
       within FAMILY_ALONE_MAX_DELTA_E. The whole material family counts here:
       a PLA+ of that color is as much a rival as a PLA.

    Never one when another product is as good an answer, never a multicolor
    spool by its color, never "the only PLA". Of the product's rolls, the one
    with the most left. `spools` is the whole shelf: what makes the pick safe
    is that nothing else fits. A suggestion only: the tab offers it and the
    member accepts it; it is never used on its own. `compare` answers
    compare_colors (Shelf keeps the answers)."""
    material, named = material_family(slot_material), material_key(slot_material)
    scored, exact = [], []
    for spool in spools:
        if not in_use(spool) or spool.get("multiColorHexes"):
            continue
        if material and material_family(spool.get("material")) != material:
            continue
        delta_e, family = compare(slot_color, spool)
        if delta_e == math.inf:
            continue
        # With no product id, each roll is its own product.
        product = spool.get("filamentId") or ("roll", spool["id"])
        entry = (delta_e, -float(spool.get("remainingG") or 0), product, family, int(spool["id"]))
        scored.append(entry)
        if named and material_key(spool.get("material")) == named:
            exact.append(entry)

    def rivaled(best: tuple, rolls: list) -> bool:
        return any(r[2] != best[2] and r[0] - best[0] < COLOR_MATCH_AMBIGUITY_DELTA_E for r in rolls)

    for rolls in (exact, scored):
        best = min(rolls, key=lambda r: r[:2], default=None)
        if best is not None and match_band(best[0]) != "far" and not rivaled(best, rolls):
            return Suggestion(best[4], "near")
    if any(match_band(r[0]) != "far" for r in scored):
        return Suggestion(None, "tied")
    fits = [r for r in scored if r[3] is not None]
    best = min(fits, key=lambda r: r[:2], default=None)
    if best is None or not family_may_place(best[0], best[3]):
        return Suggestion(None, "none")
    # Any other product of the family leaves it unsaid which was meant, however
    # far off: sky blue and navy are both "blue".
    if any(r[2] != best[2] for r in fits) or rivaled(best, scored):
        return Suggestion(None, "tied")
    return Suggestion(best[4], "family")


@dataclass
class SlotVerdict:
    slot: int
    grams: float
    spool_id: Optional[int]
    remaining_g: Optional[float]
    left_after_g: Optional[float]
    # "ok" (enough) | "short" | "close" (too close to call) | "likely_ok" |
    # "likely_short" | "unknown" (can't tell) | "unassigned" | "missing".
    # The app's print check results.
    status: str
    text: str
    # Set when the slot's filament preset and the spool are different
    # materials ("The preset is PETG; this spool is PLA.").
    mismatch: Optional[str] = None
    # What the grams cost at the spool's price per gram; None when unpriced.
    cost: Optional[float] = None
    # Where the slot's spool came from (Controller.source): "chosen" (the
    # member's pick) and "loaded" (the printer's loadout) are trusted; "guess"
    # (a color/material match nobody confirmed) never gives a definitive
    # "every spool has enough" or "won't last" (summary_line, presend_line).
    source: Optional[str] = None


def cost_per_gram(spool: dict) -> Optional[float]:
    """The spool's price over the net grams it bought (the app's
    costPerGram); None when it has no price or no weight."""
    try:
        price = spool.get("pricePaid")
        net = float(spool.get("initialNetG") or spool.get("netWeightG") or 0)
        if price is None or net <= 0:
            return None
        return float(price) / net
    except (TypeError, ValueError):
        return None


def plate_cost(verdicts: list["SlotVerdict"]) -> tuple[Optional[float], int]:
    """The plate's filament cost and how many filaments had no price. None
    when nothing is priced; a total with unpriced filaments is a minimum."""
    priced = [v.cost for v in verdicts if v.cost is not None]
    unpriced = len(verdicts) - len(priced)
    if not priced:
        return None, unpriced
    return round(sum(priced), 2), unpriced


def read_currency(value: Any) -> Optional[dict]:
    """How the workspace writes a cost, as Spoolroom sends it with the spools:
    what goes before the digits, what goes after, and how many follow the
    point. None when it isn't said or can't be read, and the page then writes
    the number alone: a guessed sign would be a wrong price."""
    if not isinstance(value, dict):
        return None
    prefix, suffix, digits = value.get("prefix"), value.get("suffix"), value.get("digits")
    if not isinstance(prefix, str) or not isinstance(suffix, str) or not (prefix + suffix).strip():
        return None
    if type(digits) is not int or digits not in (0, 2):  # costs are rounded to 2 here
        return None
    return {"prefix": prefix, "suffix": suffix, "digits": digits}


# The app's material family (baseFamily), ported: the
# functional markers are stripped, then the first family rule that matches.
_FAMILY_RULES = (
    (re.compile(r"PETG|\bPET\b"), "PETG"),
    (re.compile(r"PLA"), "PLA"),
    (re.compile(r"TPU|TPE"), "TPU"),
    (re.compile(r"ASA"), "ASA"),
    (re.compile(r"ABS"), "ABS"),
    (re.compile(r"NYLON|\bPA\b"), "PA"),
    (re.compile(r"\bPC\b"), "PC"),
    (re.compile(r"PVA"), "PVA"),
    (re.compile(r"HIPS"), "HIPS"),
)


def material_family(value: Any) -> str:
    """The base polymer family, the app's baseFamily: "PLA" for "PLA",
    "PLA+", "PLA HF", "PLA2", "PLA Pro", "Matte PLA", "PLA-CF". Families, not
    exact names, so a base-type preset ("PLA", all a U1 offers) never warns
    against a PLA+ roll. "" for no material."""
    return _kept(_FAMILIES, str(value or ""), _material_family)


def _material_family(value: str) -> str:
    cleaned = value.strip().upper()
    cleaned = re.sub(r"\bTOUGH\b", "", cleaned)
    cleaned = re.sub(r"\bPRO\b", "", cleaned)
    cleaned = cleaned.replace("+", "")
    cleaned = re.sub(r"-?\b(CF|GF|HF)\b", "", cleaned)
    cleaned = re.sub(r"\s*\d+(\.\d+)?", "", cleaned)
    cleaned = re.sub(r"[-\s]+", " ", cleaned).strip()
    for rule, family in _FAMILY_RULES:
        if rule.search(cleaned):
            return family
    return cleaned


def material_key(value: Any) -> str:
    """One material's name whatever its case and separators, the app's
    materialKey: "pla +" is "PLA+", and not "PLA". "" for no material."""
    return _kept(_MATERIAL_KEYS, str(value or ""), _material_key)


def _material_key(value: str) -> str:
    return "".join(c for c in value.upper() if c.isalnum() or c == "+")


def material_mismatch(slot_material: Any, spool_material: Any) -> Optional[str]:
    a, b = material_family(slot_material), material_family(spool_material)
    if not a or not b or a == b:
        return None
    return f"The preset is {str(slot_material).strip()}; this spool is {str(spool_material).strip()}."


def format_grams(g: float) -> str:
    return f"{g:,.0f} g" if abs(g) >= 10 else f"{g:,.1f} g"


# How much is on a spool, and whether it covers a print: the app's print
# check (spoolAmount and checkAmount), ported. A
# plain "enough" or "short" only for a known amount; an estimate only ever
# answers "likely"; nothing known answers "can't tell".
SHORT_MARGIN_PCT = 10  # the app's FILAMENT_SHORT_MARGIN_PCT


def _grams(value: Any) -> Optional[float]:
    try:
        return None if value is None else float(value)
    except (TypeError, ValueError):
        return None


def spool_amount(spool: dict) -> tuple:
    """("exact", grams) | ("range", low_g, high_g) | ("unknown",). A stored
    range is an estimate (a whole-spool range is "Not sure"); with none, the
    balance is the amount, except an opened roll that still shows its full
    net weight and was never weighed."""
    low, high = _grams(spool.get("estimateLowG")), _grams(spool.get("estimateHighG"))
    net = _grams(spool.get("initialNetG")) or 0
    remaining = _grams(spool.get("remainingG"))
    if low is not None and high is not None:
        if low <= 0 and net > 0 and high >= net:
            return ("unknown",)
        return ("range", low, high)
    if remaining is None:
        return ("unknown",)
    if (
        str(spool.get("status", "")).lower() == "open"
        and spool.get("lastWeighedAt") is None
        and net > 0
        and remaining >= net
    ):
        return ("unknown",)
    return ("exact", max(0.0, remaining))


def needed_with_margin(grams: float, margin_pct: float = SHORT_MARGIN_PCT) -> float:
    return round(grams * (1 + max(0.0, margin_pct) / 100), 2)


def check_amount(amount: tuple, grams: float, margin_pct: float = SHORT_MARGIN_PCT) -> str:
    """The app's checkAmount, with the plugin's status names."""
    need = needed_with_margin(grams, margin_pct)
    if amount[0] == "unknown":
        return "unknown"
    if amount[0] == "exact":
        if amount[1] >= need:
            return "ok"
        if amount[1] < grams:
            return "short"
        return "close"
    low, high = amount[1], amount[2]
    if low >= need:
        return "likely_ok"
    if high < grams:
        return "likely_short"
    return "close"


def _about(low: float, high: float) -> str:
    return f"about {low:,.0f} to {format_grams(high)}"


def _verdict_text(status: str, amount: tuple, total_g: float) -> str:
    """The words of the app's file check (readinessView). `total_g` is
    what the print takes from this spool, every slot on it together."""
    if status == "ok":
        return f"Finishes with {format_grams(amount[1] - total_g)} to spare."
    if status == "short":
        return f"Short by {format_grams(total_g - amount[1])}."
    if status == "close":
        if amount[0] == "range":
            return (f"Too close to call: {_about(amount[1], amount[2])} by your guess. "
                    "Weigh it to know for sure.")
        return f"Too close to call: {format_grams(amount[1])} on it. That leaves almost nothing spare."
    if status == "likely_ok":
        return f"Likely enough: {_about(amount[1], amount[2])} (estimate)."
    if status == "likely_short":
        return f"Likely short: even at best, about {format_grams(amount[2])}."
    return "Can't tell yet: nothing says how much is on it. Weigh it to know for sure."


SHELF_UNREAD_TEXT = "Your spools aren't loaded yet, so this can't be checked."
# Spoolroom named the spool in the printer after this list was read, so its
# absence says the list is old, not that the spool is gone.
LOADED_UNLISTED_TEXT = "The spool loaded for it isn't in the list read here. Refresh to check it."


def check_slots(
    usage: list[SlotUsage],
    assignments: dict,
    spools: list[dict],
    slot_materials: Optional[dict] = None,
    sources: Optional[dict] = None,
    shelf_read: bool = True,
) -> list[SlotVerdict]:
    """For each slot the slice uses: the spool assigned to it, and whether it
    has enough. Slots that share one physical spool are checked together:
    the spool must cover all of them (the app's Check a file sums them the
    same way). Words match the app's print check. `sources` is
    {slot: "chosen" | "loaded" | "guess"}, carried onto each verdict.
    `shelf_read` is False until the shelf was read once: a spool can't be
    called gone from a list nobody has."""
    by_id = {int(s["id"]): s for s in spools if "id" in s}
    picks: dict[int, Optional[int]] = {}
    for use in usage:
        raw = assignments.get(str(use.slot))
        picks[use.slot] = int(raw) if raw not in (None, "") else None
    # Demand per physical spool, over every slot assigned to it.
    demand: dict[int, float] = {}
    sharing: dict[int, list[int]] = {}
    for use in usage:
        sid = picks[use.slot]
        if sid is not None and sid in by_id:
            demand[sid] = demand.get(sid, 0.0) + use.grams
            sharing.setdefault(sid, []).append(use.slot)

    verdicts: list[SlotVerdict] = []
    for use in usage:
        spool_id = picks[use.slot]
        spool = by_id.get(spool_id) if spool_id is not None else None
        if spool_id is None:
            verdicts.append(
                SlotVerdict(use.slot, use.grams, None, None, None, "unassigned",
                            f"Needs {format_grams(use.grams)}. Choose its spool.")
            )
            continue
        source = (sources or {}).get(use.slot)
        if spool is None and (not shelf_read or source == "loaded"):
            verdicts.append(
                SlotVerdict(use.slot, use.grams, spool_id, None, None, "unknown",
                            LOADED_UNLISTED_TEXT if shelf_read else SHELF_UNREAD_TEXT, source=source)
            )
            continue
        if spool is None:
            verdicts.append(
                SlotVerdict(use.slot, use.grams, spool_id, None, None, "missing",
                            "That spool isn't on your shelf any more. Choose another.")
            )
            continue
        total = round(demand[spool_id], 2)
        amount = spool_amount(spool)
        status = check_amount(amount, total)
        text = _verdict_text(status, amount, total)
        others = [n for n in sharing[spool_id] if n != use.slot]
        if others:
            names = " and ".join(str(n) for n in others)
            noun = "filament" if len(others) == 1 else "filaments"
            text += f" Shares this spool with {noun} {names}: {format_grams(total)} in all."
        exact = amount[0] == "exact"
        remaining = amount[1] if exact else None
        after = round(amount[1] - total, 2) if exact else None
        mismatch = material_mismatch((slot_materials or {}).get(use.slot), spool.get("material"))
        per_g = cost_per_gram(spool)
        cost = round(use.grams * per_g, 2) if per_g is not None else None
        verdicts.append(
            SlotVerdict(use.slot, use.grams, spool_id, remaining, after, status, text, mismatch, cost,
                        (sources or {}).get(use.slot))
        )
    return verdicts


def is_guess(v: SlotVerdict) -> bool:
    """A slot whose spool is only a color/material match nobody confirmed."""
    return v.source == "guess" and v.status not in ("unassigned", "missing")


def presend_line(verdicts: list[SlotVerdict]) -> Optional[str]:
    """The warning when a sliced plate goes to a printer: each filament that
    is short or on a spool of another material. None when there is nothing to
    say. OrcaSlicer lets a plugin warn here, never stop the send."""
    problems: list[str] = []
    for v in verdicts:
        if is_guess(v):
            # A guessed spool: no "short by", no all-clear; ask to check it.
            if v.status in WARN_STATUSES + UNSURE_STATUSES:
                problems.append(f"filament {v.slot}'s spool is matched by color and may not last: check the matched spool")
            else:
                problems.append(f"filament {v.slot}'s spool is matched by color: check the matched spool")
            if v.mismatch:
                problems.append(f"filament {v.slot}: {v.mismatch[0].lower()}{v.mismatch[1:].rstrip('.')}")
            continue
        if v.status == "short" and v.left_after_g is not None:
            problems.append(f"filament {v.slot} is short by {format_grams(-v.left_after_g)}")
        if v.status == "likely_short":
            problems.append(f"filament {v.slot} is likely short")
        if v.status == "close":
            problems.append(f"filament {v.slot} is too close to call")
        if v.mismatch:
            problems.append(f"filament {v.slot}: {v.mismatch[0].lower()}{v.mismatch[1:].rstrip('.')}")
        if v.status == "missing":
            problems.append(f"filament {v.slot}'s spool isn't on your shelf any more")
    if not problems:
        return None
    return "Spoolroom, before this print: " + "; ".join(problems) + "."


WARN_STATUSES = ("short", "likely_short")
UNSURE_STATUSES = ("close", "unknown")


def summary_line(verdicts: list[SlotVerdict]) -> tuple[str, str]:
    """One notification line, and whether it is a warning ("warning") or not.
    "Every spool has enough" only when every slot is a known amount that
    covers it, on a spool the member chose or the printer has loaded; an
    estimate only ever says "likely". A spool matched by color alone
    (is_guess) never gives "won't last" or "has enough": at best "likely",
    with a request to confirm the matched spool."""
    def slots(vs: list[SlotVerdict]) -> str:
        return ("Filament " if len(vs) == 1 else "Filaments ") + ", ".join(str(v.slot) for v in vs)

    guessed = [v for v in verdicts if is_guess(v)]
    trusted = [v for v in verdicts if not is_guess(v)]
    short = [v for v in trusted if v.status == "short"]
    likely_short = [v for v in trusted if v.status == "likely_short"]
    unsure = [v for v in trusted if v.status in UNSURE_STATUSES]
    unassigned = [v for v in trusted if v.status in ("unassigned", "missing")]
    guessed_doubt = [v for v in guessed if v.status in WARN_STATUSES + UNSURE_STATUSES]
    if short:
        return (f"Spoolroom: {slots(short)} won't last this print.", "warning")
    if likely_short:
        return (f"Spoolroom: {slots(likely_short)} likely won't last this print.", "warning")
    if unassigned:
        return ("Spoolroom: choose the spool for each filament to check this print.", "info")
    if guessed_doubt:
        return (f"Spoolroom: {slots(guessed_doubt)} may not last on the spool matched by color. "
                "Check the matched spool on the Spoolroom tab.", "info")
    if any(v.text == SHELF_UNREAD_TEXT for v in unsure):
        return ("Spoolroom: your spools aren't loaded yet, so this print can't be checked.", "info")
    unlisted = [v for v in unsure if v.text == LOADED_UNLISTED_TEXT]
    if unlisted:
        return (f"Spoolroom: {slots(unlisted)} can't be checked. Refresh your spools on the Spoolroom tab.", "info")
    if unsure:
        return (f"Spoolroom: {slots(unsure)} can't be confirmed. Weigh the spool to know for sure.", "info")
    if guessed:
        return (f"Spoolroom: every spool likely has enough for this print. {slots(guessed)} "
                "matched by color: confirm the spool on the Spoolroom tab.", "info")
    if verdicts and all(v.status == "ok" for v in verdicts):
        return ("Spoolroom: every spool has enough for this print.", "info")
    if verdicts:
        return ("Spoolroom: every spool likely has enough for this print.", "info")
    return ("", "info")


def slice_banner(verdicts: list[SlotVerdict]) -> tuple[str, str]:
    """The tab's banner: its text without the "Spoolroom: " prefix, and its
    tone ("short" | "warn" | "info" | "ok"), from the same answers."""
    text, _ = summary_line(verdicts)
    text = text.removeprefix("Spoolroom: ")
    text = text[:1].upper() + text[1:]
    trusted = [v for v in verdicts if not is_guess(v)]
    mismatched = [v for v in verdicts if v.mismatch and (is_guess(v) or v.status not in WARN_STATUSES)]
    if any(v.status in WARN_STATUSES for v in trusted):
        return (text, "short")
    if mismatched:
        n = mismatched[0].slot
        return (f"Filament {n} is on a spool of another material." if len(mismatched) == 1
                else f"{len(mismatched)} filaments are on spools of another material.", "short")
    if any(v.status in ("unassigned", "missing") for v in verdicts):
        return (text, "info")
    guessed = [v for v in verdicts if is_guess(v)]
    if any(v.status in UNSURE_STATUSES for v in trusted) or any(
        v.status in WARN_STATUSES + UNSURE_STATUSES for v in guessed
    ):
        return (text, "warn")
    if guessed:
        return (text, "info")
    return (text, "ok")


# The order a spool picker lists rolls in: the ones loaded in the linked
# printer, then rolls of the filament's material family, then the rest; the same
# color family first within each group, nearest first.
PICKER_GROUPS = ("printer", "material", "other")


def order_spools(
    spools: list[dict],
    material: Any = None,
    color: Any = None,
    in_printer: Any = (),
) -> list[tuple[str, list[int]]]:
    """[(group, [spool ids])] for a picker, empty groups left out:
    "printer" (loaded in the linked Spoolroom printer, `in_printer` ids),
    "material" (the same family as `material`: "PLA" takes PLA+ and PLA HF),
    "other". Within a group the color family of `color` first (color_tier),
    the nearest color first (CIEDE2000), then the most grams left; with no
    color, by name. Only spools in use."""
    return group_spools(rank_spools(spools, color), material, in_printer)


def rank_spools(spools: list[dict], color: Any = None, compare: Callable = compare_colors) -> list[dict]:
    """The spools in use, in the order every group of a picker lists them."""

    def rank(spool: dict) -> tuple:
        delta_e, family = compare(color, spool) if color else (math.inf, None)
        return (
            color_tier(delta_e, family),
            delta_e,
            -float(spool.get("remainingG") or 0) if delta_e != math.inf else 0.0,
            spool_title(spool).lower(),
        )

    return sorted((s for s in spools if "id" in s and in_use(s)), key=rank)


def group_spools(ranked: list[dict], material: Any = None, in_printer: Any = ()) -> list[tuple[str, list[int]]]:
    """Ranked spools as a picker's groups (order_spools), each still ranked."""
    loaded = {int(i) for i in in_printer or ()}
    family = material_family(material)
    groups: dict[str, list[int]] = {g: [] for g in PICKER_GROUPS}
    for spool in ranked:
        sid = int(spool["id"])
        if sid in loaded:
            groups["printer"].append(sid)
        elif family and material_family(spool.get("material")) == family:
            groups["material"].append(sid)
        else:
            groups["other"].append(sid)
    return [(name, groups[name]) for name in PICKER_GROUPS if groups[name]]


def shortfall_lines(verdicts: list[SlotVerdict], spools: list[dict]) -> list[str]:
    """One warning line per filament its chosen roll will not cover, with the
    shortfall: "Filament 2 runs 35 g short on Black PLA (85 g left)". Only a
    known amount says grams; an estimate says "likely". A spool matched by
    color alone is not said to run short (it may not be the roll). Never a
    reason to stop: the print still sends."""
    titles = {int(s["id"]): spool_title(s) for s in spools if "id" in s}
    out = []
    for v in verdicts:
        if is_guess(v) or v.spool_id is None:
            continue
        name = titles.get(v.spool_id, "its spool")
        if v.status == "short" and v.left_after_g is not None and v.remaining_g is not None:
            out.append(
                f"Filament {v.slot} runs {format_grams(-v.left_after_g)} short on {name} "
                f"({format_grams(v.remaining_g)} left)."
            )
        elif v.status == "likely_short":
            out.append(f"Filament {v.slot} likely runs short on {name}.")
    return out


def print_promise(
    printer_name: Optional[str],
    verdicts: list[SlotVerdict],
    linked: bool = True,
) -> Optional[str]:
    """The line that says what happens when this plate prints. None before a
    slice. Loaded filament follows only where the printer proves which tool
    fed each filament, which the plugin cannot know beforehand, so it says
    "where"."""
    if not verdicts:
        return None
    name = printer_name or "the printer"
    if not linked:
        return "Link a Spoolroom printer above so this print is charged to the spools chosen here."
    set_ = [v for v in verdicts if v.spool_id is not None and v.status != "missing" and not is_guess(v)]
    open_ = [v.slot for v in verdicts if v not in set_]
    if not set_:
        return "Choose a spool for each filament and Spoolroom charges them when this prints."
    text = "When this prints, Spoolroom charges " + ("these spools" if not open_ else "the spools chosen here")
    text += f". Where {name} reports which tool fed each filament, its loaded filament follows."
    remembered = [v.slot for v in set_ if v.source == "remembered"]
    if remembered:
        noun = "Filament " if len(remembered) == 1 else "Filaments "
        text += (
            f" {noun}{', '.join(str(n) for n in remembered)} "
            f"{'uses' if len(remembered) == 1 else 'use'} the spool from your last print: "
            "confirm it for this print, or Spoolroom goes by the printer's loaded filament."
        )
    if open_:
        noun = "Filament " if len(open_) == 1 else "Filaments "
        text += f" {noun}{', '.join(str(n) for n in open_)} {'has' if len(open_) == 1 else 'have'} no spool chosen: Spoolroom will ask you after the print."
    return text


# ---------------------------------------------------------------------------
# The print check: one result behind the tab and the dock panel
# ---------------------------------------------------------------------------
#
# Every headline, count, row and action the two pages show comes from
# print_check, so they cannot disagree. Its states:
#
#   connect, expired       not connected; the connection stopped working
#   no_slice, slicing, reading, cancelled, failed, unreadable
#                           nothing checked for the slice OrcaSlicer holds
#   short                  a spool will not cover its filament (known amount)
#   possible               may not: an estimate, too close, or never weighed
#   unmatched              a filament has no spool, one not confirmed for this
#                           print, one no longer on the shelf, or one of
#                           another material
#   unlinked               every filament is fine, but no Spoolroom printer is
#                           chosen, so the choices go nowhere
#   stale                  every filament is fine by amounts Spoolroom could
#                           not refresh
#   ready, likely_ready    checked, nothing unresolved ("likely": an estimate)
#
# "Filament ready" is said only for `ready`: the current slice, read, every
# spool a known amount that covers it. It says nothing about the printer.

# The worst first: what leads the headline when several filaments need a look.
ISSUE_ORDER = ("short", "mismatch", "likely_short", "missing", "unassigned", "close", "unknown", "unconfirmed")
ISSUE_STATE = {
    "short": ("short", "bad"),
    "mismatch": ("unmatched", "bad"),
    "likely_short": ("possible", "warn"),
    "close": ("possible", "warn"),
    "unknown": ("possible", "warn"),
    "missing": ("unmatched", "warn"),
    "unassigned": ("unmatched", "warn"),
    "unconfirmed": ("unmatched", "warn"),
}
SUGGESTED_LABEL = "Suggested from slicer file"
SOURCE_LABELS = {"chosen": "Your choice for this print", "remembered": "From your last print, not confirmed"}
SLICE_STATES = {
    "none": ("no_slice", "Slice to check filament",
             "Slice a plate. Each filament then shows here with its spool and whether it has enough."),
    "slicing": ("slicing", "Slicing",
                "Filament is checked when the slice finishes. Nothing here is for the new slice yet."),
    "reading": ("reading", "Reading the slice", "The sliced file is being read."),
    "cancelled": ("cancelled", "Slice cancelled", "Nothing is checked. Slice again to check filament."),
    "failed": ("failed", "Slice failed", "Nothing is checked. Slice again to check filament."),
    "unreadable": ("unreadable", "Couldn't read the sliced file",
                   "Allow Spoolroom to read it when OrcaSlicer asks, then slice again."),
}


def amount_view(spool: Optional[dict]) -> Optional[dict]:
    """A spool's amount as the pages draw it: exact grams, a range (an
    estimate) or unknown. None for no spool."""
    if spool is None:
        return None
    amount = spool_amount(spool)
    if amount[0] == "exact":
        return {"kind": "exact", "g": amount[1]}
    if amount[0] == "range":
        return {"kind": "range", "low": amount[1], "high": amount[2]}
    return {"kind": "unknown"}


def amount_words(amount: Optional[dict]) -> str:
    """"85 g", "about 850 to 950 g", "an unknown amount"."""
    if not amount or amount["kind"] == "unknown":
        return "an unknown amount"
    if amount["kind"] == "range":
        return _about(amount["low"], amount["high"])
    return format_grams(amount["g"])


def ago_words(seconds: Optional[float]) -> str:
    """"just now", "12 min ago", "3 h ago"; "" for unknown."""
    if seconds is None:
        return ""
    if seconds < 90:
        return "just now"
    if seconds < 5400:
        return f"{round(seconds / 60)} min ago"
    return f"{round(seconds / 3600)} h ago"


def _net(spool: Optional[dict]) -> Optional[float]:
    return _grams((spool or {}).get("netWeightG")) or _grams((spool or {}).get("initialNetG"))


def acceptable_suggestions(
    usage: list[SlotUsage],
    assignments: dict,
    suggested: dict,
    spools: list[dict],
    slot_materials: Optional[dict] = None,
    by_family: Iterable[int] = (),
) -> dict:
    """{slot: spool id}: the suggestions one press may take together. Only a
    spool suggested for exactly one filament and feeding no other (one spool
    is never allocated twice), and only where taking it settles that
    filament: enough or likely enough, the same material. Never one of the
    `by_family` slots, whose spool is another shade of the filament's color:
    what is taken here is charged whatever the color, so a person looks at
    that one by itself. Anything else stays for the member to decide, one row
    at a time."""
    taken = {int(v) for v in assignments.values() if v not in (None, "")}
    counts: dict = {}
    for sid in suggested.values():
        counts[sid] = counts.get(sid, 0) + 1
    out = {}
    for slot, sid in suggested.items():
        if counts[sid] != 1 or sid in taken or slot in by_family:
            continue
        trial = dict(assignments)
        trial[str(slot)] = sid
        verdict = next((v for v in check_slots(usage, trial, spools, slot_materials) if v.slot == slot), None)
        if verdict is not None and verdict.status in ("ok", "likely_ok") and not verdict.mismatch:
            out[slot] = sid
    return out


def _filament_words(slots: list[int]) -> str:
    if len(slots) == 1:
        return f"Filament {slots[0]}"
    return "Filaments " + ", ".join(str(n) for n in slots[:-1]) + f" and {slots[-1]}"


def _row_issues(v: SlotVerdict, title: Optional[str], amount: Optional[dict], total_g: float,
                shared: list[int], material: Any) -> list[tuple]:
    """[(kind, title, reason)] for one filament, worst first; [] when its
    spool covers it."""
    n, need, out = v.slot, format_grams(v.grams), []
    left = amount_words(amount)
    together = (
        f" {_filament_words(sorted([n, *shared]))} take {format_grams(total_g)} from it together."
        if shared else ""
    )
    if v.status == "unassigned":
        of = f" of {material}" if material else ""
        out.append(("unassigned", f"Filament {n} has no spool", f"Needs {need}{of}."))
    elif v.status == "missing":
        out.append(("missing", f"Filament {n} has no spool",
                    "The spool chosen for it is no longer on your shelf."))
    elif v.status == "short":
        gap = format_grams(total_g - amount["g"])
        out.append(("short", f"Filament {n} is short",
                    f"Needs {need}; {title} has {left}, {gap} short.{together}"))
    elif v.status == "likely_short":
        out.append(("likely_short", f"Filament {n} may run short",
                    f"Needs {need}; {title} has {left} at best (an estimate).{together}"))
    elif v.status == "close":
        tail = ("an estimate. Weigh it to know." if amount and amount["kind"] == "range"
                else "almost nothing to spare.")
        out.append(("close", f"Filament {n} may run short",
                    f"Needs {need}; {title} has {left}, {tail}{together}"))
    elif v.text in (SHELF_UNREAD_TEXT, LOADED_UNLISTED_TEXT):
        out.append(("unknown", f"Filament {n} can't be checked", v.text))
    elif v.status == "unknown":
        out.append(("unknown", f"Filament {n} can't be checked",
                    f"Needs {need}; nothing says how much is on {title}. Weigh it in Spoolroom to know."))
    if v.mismatch:
        out.append(("mismatch", f"Filament {n} is on another material", v.mismatch))
    if v.source == "remembered" and not out:
        out.append(("unconfirmed", f"Filament {n} needs confirming",
                    f"{title} is the spool from your last print. Confirm it for this print, or change it."))
    out.sort(key=lambda issue: ISSUE_ORDER.index(issue[0]))
    return out


def _verdict_words(v: SlotVerdict, total_g: float, amount: Optional[dict], kinds: list[str]) -> str:
    """The row's status in words, so it never rests on color."""
    if "unconfirmed" in kinds:
        return "Not confirmed"
    if kinds and kinds[0] == "mismatch":
        # Never grams to spare beside a spool of another material.
        return "Another material"
    if v.status == "ok":
        return f"Enough: {format_grams(amount['g'] - total_g)} to spare"
    if v.status == "short":
        return f"{format_grams(total_g - amount['g'])} short"
    return {
        "likely_ok": "Estimate: likely enough",
        "likely_short": "Estimate: likely short",
        "close": "Too close to call",
        "unknown": "Can't tell yet",
    }.get(v.status, "No spool")


def print_check(
    *,
    connection: str = "ok",
    slice_state: str = "current",
    verdicts: Optional[list[SlotVerdict]] = None,
    spools: Optional[list[dict]] = None,
    slot_info: Optional[dict] = None,
    suggested: Optional[dict] = None,
    acceptable: Optional[dict] = None,
    tied: Iterable[int] = (),
    loaded_labels: Optional[dict] = None,
    printer_name: Optional[str] = None,
    linked: bool = True,
    offline_age_s: Optional[float] = None,
    shelf_unreadable: bool = False,
    detail: Optional[str] = None,
    shelf_read: bool = True,
) -> dict:
    """The one result the tab and the dock both draw (see the states above).

    `connection` is "ok", "none" or "expired"; `slice_state` the
    Controller's; `verdicts` the current slice's (check_slots, with sources);
    `slot_info` {slot: {name, color, material}}; `suggested` {slot: spool id}
    (color matches, never assigned); `acceptable` the subset one press may
    take (acceptable_suggestions); `tied` the slots whose color fits more than
    one product, so none is suggested; `loaded_labels` {slot: "Tool 2"} for
    filaments on the printer's loaded spool; `offline_age_s` how old the
    spool amounts are when Spoolroom could not be reached, else None;
    `shelf_unreadable` says it was reached, and its spools couldn't be read;
    `shelf_read` is False until the shelf was read once, so there are none.

    Returns {state, tone, headline, detail, count, more, action, notices,
    rows, acceptAll, totalG}. `count` is the number of rows with an issue,
    which is also the tab's badge; `action` is the one next step."""
    verdicts, spools = verdicts or [], spools or []
    slot_info, suggested, acceptable = slot_info or {}, suggested or {}, acceptable or {}
    loaded_labels = loaded_labels or {}

    def result(state, tone, headline, text, action=None, rows=None, **extra):
        base = {"state": state, "tone": tone, "headline": headline, "detail": text, "count": 0,
                "more": None, "action": action, "notices": [], "rows": rows or [], "acceptAll": None,
                "totalG": 0.0}
        base.update(extra)
        return base

    if connection == "expired":
        return result("expired", "warn", "Connection expired",
                      "Spoolroom no longer accepts this computer's connection. Connect again to check filament.",
                      {"kind": "connect", "label": "Connect Spoolroom"})
    if connection != "ok":
        return result("connect", "info", "Connect Spoolroom",
                      "Connect this computer to your Spoolroom shelf to check filament before a print.",
                      {"kind": "connect", "label": "Connect Spoolroom"})
    if slice_state != "current" or not verdicts:
        state, headline, text = SLICE_STATES.get(slice_state, SLICE_STATES["none"])
        if slice_state == "unreadable" and detail:
            text = detail
        tone = "warn" if state in ("cancelled", "failed", "unreadable") else "info"
        return result(state, tone, headline, text)

    by_id = {int(s["id"]): s for s in spools if "id" in s}
    demand: dict = {}
    for v in verdicts:
        if v.spool_id in by_id:
            demand[v.spool_id] = demand.get(v.spool_id, 0.0) + v.grams
    rows, flagged = [], []
    for v in verdicts:
        spool = by_id.get(v.spool_id) if v.spool_id is not None else None
        info = slot_info.get(v.slot, {})
        title = spool_title(spool) if spool else None
        amount = amount_view(spool)
        total = round(demand.get(v.spool_id, v.grams), 2)
        shared = [o.slot for o in verdicts if spool and o.spool_id == v.spool_id and o.slot != v.slot]
        issues = _row_issues(v, title, amount, total, shared, info.get("material"))
        kinds = [k for k, _, _ in issues]
        sug_id = suggested.get(v.slot) if v.spool_id is None else None
        sug = by_id.get(sug_id) if sug_id is not None else None
        if v.source == "loaded":
            where = loaded_labels.get(v.slot)
            source_label = "Loaded in " + (where or "the printer") + (f" on {printer_name}" if printer_name and where else "")
        else:
            source_label = SOURCE_LABELS.get(v.source or "")
        issue = None
        if issues:
            kind, issue_title, reason = issues[0]
            # The action stays with the row: confirm what is remembered, take
            # the suggestion, else choose (no spool) or change (one is set).
            if kind == "unconfirmed":
                act = {"kind": "confirm", "label": "Confirm spool", "spoolId": v.spool_id}
            elif sug is not None:
                act = {"kind": "use", "label": "Use suggested spool", "spoolId": sug_id}
            else:
                act = {"kind": "pick", "label": "Change spool" if spool else "Choose spool"}
            issue = {"kind": kind, "tone": ISSUE_STATE[kind][1], "title": issue_title, "reason": reason,
                     "also": [r for _, _, r in issues[1:]], "action": act}
            flagged.append((ISSUE_ORDER.index(kind), v.slot, issue))
        rows.append({
            "slot": v.slot, "grams": v.grams, "material": info.get("material"), "preset": info.get("name"),
            "color": info.get("color"), "cost": v.cost,
            "spoolId": v.spool_id if spool else None, "spoolTitle": title,
            "spoolHex": spool_color(spool) if spool else None, "amount": amount, "netG": _net(spool),
            "totalG": total, "sharedWith": shared, "source": v.source if spool else None,
            "sourceLabel": source_label if spool else None, "status": v.status,
            "verdict": _verdict_words(v, total, amount, kinds), "issue": issue,
            "pickLabel": "Change spool" if spool else "Choose spool",
            "suggestion": (
                {"spoolId": sug_id, "title": spool_title(sug), "amount": amount_view(sug), "label": SUGGESTED_LABEL}
                if sug is not None else None
            ),
            "tied": v.spool_id is None and v.slot in tied,
        })
    flagged.sort(key=lambda item: (item[0], item[1]))
    total_g = round(sum(v.grams for v in verdicts), 2)
    notices = []
    if offline_age_s is not None:
        age = ago_words(offline_age_s)
        failed = "Couldn't read your shelf" if shelf_unreadable else "Can't reach Spoolroom"
        notices.append({"kind": "offline", "text": f"{failed}. " + (
            f"Spool amounts are from {age if age else 'earlier'}, so this check may be out of date."
            if shelf_read else "Your spools aren't loaded yet.")})
    if not linked:
        notices.append({"kind": "unlinked", "text": "Choose which Spoolroom printer this is, so the print "
                        "comes off the spools chosen here."})
    accept_all = None
    if len(acceptable) >= 2:
        accept_all = {"label": f"Use {len(acceptable)} suggested spools",
                      "picks": [[slot, acceptable[slot]] for slot in sorted(acceptable)]}
    common = {"rows": rows, "notices": notices, "acceptAll": accept_all, "totalG": total_g, "count": len(flagged)}
    if flagged:
        _, slot, lead = flagged[0]
        state, tone = ISSUE_STATE[lead["kind"]]
        if any(issue["tone"] == "bad" for _, _, issue in flagged):
            tone = "bad"
        more = len(flagged) - 1
        return result(state, tone, lead["title"], lead["reason"],
                      {"kind": "review", "slot": slot, "label": f"Review filament {slot}"},
                      more=(f"and {more} more filament{'s' if more != 1 else ''} to review" if more else None),
                      **common)
    if offline_age_s is not None:
        return result("stale", "warn", failed, notices[0]["text"].split(". ", 1)[1],
                      {"kind": "refresh", "label": "Try again"}, **common)
    if not linked:
        return result("unlinked", "warn", "Choose your Spoolroom printer", notices[-1]["text"],
                      {"kind": "link", "label": "Choose printer"}, **common)
    n = len(verdicts)
    count_words = f"{n} filament{'s' if n != 1 else ''}, {format_grams(total_g)} in all."
    estimates = sum(1 for v in verdicts if v.status == "likely_ok")
    if estimates:
        return result("likely_ready", "ok", "Filament likely ready",
                      f"{count_words} {estimates} spool amount{'s are estimates' if estimates != 1 else ' is an estimate'}, "
                      "so this is likely, not certain.", **common)
    return result("ready", "ok", "Filament ready",
                  f"{count_words} Every spool has enough for this slice.", **common)


# ---------------------------------------------------------------------------
# Filament presets from your spools
# ---------------------------------------------------------------------------

# OrcaSlicer's local preset bundle this plugin owns: files under
# <data_dir>/user/<folder>/_local/spoolroom/filament/, loaded with
# orca.host.preset.bundles.reload_local (the mechanism OrcaSlicer's own
# sandboxes/orca_reload_local_bundle_demo.py uses). Presets there are named
# "_local/spoolroom/<name>" inside OrcaSlicer.
PRESET_BUNDLE_ID = "spoolroom"
PRESET_PREFIX = "Spoolroom "
# The most presets one press writes: OrcaSlicer's window waits while they are
# written and loaded. Never a limit on how many there can be: the rest are
# counted, said, and made by the next press.
PRESETS_PER_RUN = 200
_UNSAFE_NAME = re.compile(r'[\\/:*?"<>|\x00-\x1f]+')


def preset_file_name(title: str) -> str:
    """A preset's name, safe as a file name on every system."""
    name = _UNSAFE_NAME.sub("-", PRESET_PREFIX + title)
    name = re.sub(r"\s+", " ", name).strip(" .-")
    return name[:90].rstrip(" .-") or "Spoolroom filament"


def _num(value: Any) -> Optional[float]:
    try:
        n = float(value)
    except (TypeError, ValueError):
        return None
    return n if n == n and n > 0 else None  # NaN and non-positive are unknown


def _fmt(n: float) -> str:
    return f"{n:.4f}".rstrip("0").rstrip(".")


def preset_overrides(spool: dict) -> dict:
    """The fields a Spoolroom preset sets over its parent, each as OrcaSlicer
    stores a filament setting (a one-item list of strings). Only what the
    spool knows: an unknown temperature keeps the parent's."""
    out: dict = {}
    color = _hex_rgb(spool.get("colorHex"))
    if color:
        out["filament_colour"] = ["#%02X%02X%02X" % color]
    if spool.get("material"):
        out["filament_type"] = [str(spool["material"]).strip().upper()]
    if spool.get("vendorName"):
        out["filament_vendor"] = [str(spool["vendorName"]).strip()]
    per_g = cost_per_gram(spool)
    if per_g is not None:
        out["filament_cost"] = [_fmt(per_g * 1000)]  # per kg, as OrcaSlicer counts it
    for key, field_name in (("densityGCm3", "filament_density"), ("diameterMm", "filament_diameter")):
        n = _num(spool.get(key))
        if n is not None:
            out[field_name] = [_fmt(n)]
    nozzle = _num(spool.get("extruderTemp"))
    if nozzle is not None:
        out["nozzle_temperature"] = [_fmt(nozzle)]
        out["nozzle_temperature_initial_layer"] = [_fmt(nozzle)]
    bed = _num(spool.get("bedTemp"))
    if bed is not None:
        for plate in ("hot_plate_temp", "textured_plate_temp"):
            out[plate] = [_fmt(bed)]
            out[plate + "_initial_layer"] = [_fmt(bed)]
    return out


def preset_filaments(spools: list[dict]) -> dict:
    """{filament: one of its spools}, for every filament with a spool in use."""
    by_filament: dict = {}
    for spool in spools:
        if in_use(spool):
            by_filament.setdefault(spool.get("filamentId") or spool_title(spool), spool)
    return by_filament


def filament_presets(spools: list[dict]) -> list[dict]:
    """One preset per filament with a spool in use (not one per spool: five
    rolls of one filament are one preset), named and deduplicated. Each:
    {name, base, filament, material, overrides}, `base` being the name before
    its number and `filament` Spoolroom's id for it."""
    presets: list[dict] = []
    seen: set = set()
    last: dict = {}  # {name: the highest number it was given}
    for spool in sorted(preset_filaments(spools).values(), key=lambda s: spool_title(s).lower()):
        name = preset_file_name(spool_title(spool))
        base, n = name, last.get(name.lower(), 1)
        while name.lower() in seen:
            n += 1
            name = f"{base} ({n})"
        last[base.lower()] = n
        seen.add(name.lower())
        presets.append({"name": name, "base": base, "filament": spool.get("filamentId"),
                        "material": spool.get("material"), "overrides": preset_overrides(spool)})
    return presets


def match_recorded_names(presets: list[dict], files: set, made: dict, made_for: dict,
                         finished: Iterable[dict] = ()) -> dict:
    """Give each filament back the preset recorded as made for it: the number
    in "X (2)" goes by the shelf's order, which every roll bought or finished
    can change, and a kept preset under the wrong name would be another
    filament's. A preset is known by its filament's id. One an older plugin
    recorded has none, and is told by its title and by what was recorded of it:
    all of it, so that one just written is never due again; else material and
    color, else material, else its name alone.

    Sets the `name` of every preset with a `parent`. Returns the files to keep
    for those without one, {file: filament}: None for one an older plugin
    recorded whose material and color are not this filament's, or are another's
    of a title it could have too, one of `finished` (the presets of filaments
    with no spool left) included. That is a guess, and is not recorded as more.
    A file kept has the name it had, even when its filament has a new title."""
    fixed = set(preset_document("", "", {}))  # what is not from the spool
    recorded: dict = {}  # {file: overrides}
    for file in sorted(files):
        try:
            recorded[file] = {k: v for k, v in _preset_settings(json.loads(made[file])).items() if k not in fixed}
        except (AttributeError, KeyError, RecursionError, TypeError, ValueError):
            continue  # not recorded, or damaged: nothing to tell by

    def number(preset: dict, file: str) -> Optional[str]:
        """What follows the preset's title in the file's name; None when that
        isn't the title and at most a number."""
        base, name = preset["base"].lower(), file.lower()[:-len(".json")]
        rest = name[len(base):]
        return rest if name.startswith(base) and re.fullmatch(r"( \(\d+\))?", rest) else None

    holders = {p["name"].lower(): p for p in presets}
    found: dict = {}  # {index in presets: its file}

    def take(i: int, file: str) -> None:
        """The file is this preset's. Whoever holds its name gets the number
        this one had, when they share a title."""
        p, name = presets[i], file[:-len(".json")]
        rest, left, other = number(p, file), p["name"], holders.get(name.lower())
        found[i] = file
        if other is p:
            return
        if holders.get(left.lower()) is p:
            del holders[left.lower()]
            if other is not None and other["base"].lower() == p["base"].lower():
                other["name"] = other["base"] + left[len(p["base"]):]
                holders[other["name"].lower()] = other
        p["name"] = name if rest is None else p["base"] + rest
        holders[name.lower()] = p

    own: dict = {}  # {filament: its files}
    for file in sorted(made_for):
        own.setdefault(made_for[file], []).append(file)
    for i, p in enumerate(presets):
        # Two when it got a new number and another preset, not written yet, its old one.
        mine = sorted(own.get(p["filament"], []),
                      key=lambda f: (recorded.get(f) != p["overrides"], number(p, f) is None))
        # With a preset to start from, one under an old title is made again.
        if mine and (p["parent"] is None or number(p, mine[0]) is not None):
            take(i, mine[0])

    def key(base: str, overrides: dict, fields: Optional[tuple]) -> tuple:
        told = overrides if fields is None else [overrides.get(f) for f in fields]
        return base, json.dumps(told, sort_keys=True)

    # One deleted and added again has a new id. A preset whose filament has left,
    # with this one's title and every setting of it, is what this one's would be.
    here = {p["filament"] for p in presets}
    gone: dict = {}  # {settings: files}
    for file in sorted(made_for):
        if made_for[file] not in here and file in recorded:
            gone.setdefault(key("", recorded[file], None), []).append(file)
    for i, p in enumerate(presets):
        alike = gone.get(key("", p["overrides"], None), [])
        file = next((f for f in alike if number(p, f) is not None), None)
        if file is not None and i not in found and p["parent"] is None:
            alike.remove(file)
            take(i, file)
            made_for[file] = p["filament"]

    bases = {p["base"].lower() for p in presets}
    unowned = {}  # {file: the title it goes by}
    for file in sorted(files - set(made_for)):
        name = file.lower()[:-len(".json")]
        base = re.sub(r" \(\d+\)$", "", name)
        unowned[file] = base if base in bases else name
    taken: set = set()
    look = ("filament_type", "filament_colour")
    for fields in (None, look, look[:1]):
        by_key: dict = {}
        for file, base in unowned.items():
            if file in recorded and file not in taken:
                by_key.setdefault(key(base, recorded[file], fields), []).append(file)
        for i, p in enumerate(presets):
            theirs = by_key.get(key(p["base"].lower(), p["overrides"], fields))
            if not theirs or i in found:
                continue
            file = theirs.pop(0)
            other = holders.get(file.lower()[:-len(".json")])
            if other is not None and other["base"].lower() != p["base"].lower():
                continue  # another filament's whole title
            take(i, file)
            taken.add(file)

    last: dict = {}  # {base: the highest number tried}
    for p in presets:
        base = p["base"].lower()
        while holders.setdefault(p["name"].lower(), p) is not p:  # its name went to another title's preset
            last[base] = last.get(base, 0) + 1
            p["name"] = p["base"] if last[base] == 1 else f"{p['base']} ({last[base]})"
    by_name = {file.lower()[:-len(".json")]: file for file in unowned}
    looks: dict = {}  # {title, material and color: how many filaments have them}
    for p in (*presets, *finished):
        told = key(p["base"].lower(), p["overrides"], look)
        looks[told] = looks.get(told, 0) + 1
    keep: dict = {}
    for i, p in enumerate(presets):
        file = found.get(i) or by_name.get(p["name"].lower())
        if p["parent"] is not None or not file:
            continue
        keep[file] = made_for.get(file)
        if file in unowned and file in recorded:
            # "X (2)" is the second "X", or the only filament of that title.
            name = file.lower()[:-len(".json")]
            titles = {name, re.sub(r" \(\d+\)$", "", name)}
            could = {key(t, recorded[file], look) for t in titles}
            # Two can be alike in all three: 500 g and 1 kg are two filaments.
            if key(p["base"].lower(), p["overrides"], look) in could and sum(looks.get(k, 0) for k in could) == 1:
                keep[file] = p["filament"]
    return keep


def preset_document(name: str, parent: str, overrides: dict) -> dict:
    """The JSON OrcaSlicer reads for a user filament preset that inherits
    `parent` and changes `overrides`."""
    doc = {
        "type": "filament",
        "name": name,
        "from": "User",
        "instantiation": "true",
        "version": "1.0.0",
        "inherits": parent,
        "filament_settings_id": [name],
    }
    doc.update(overrides)
    return doc


PRESET_STATE_FILE = ".spoolroom-presets.json"
# Which filament a document handed to write_preset_bundle is for: goes in the
# record, never in the preset.
PRESET_FILAMENT_KEY = "spoolroom_filament"


# EINVAL, ENOTSUP and ENOSYS on macOS, Linux and Windows, by number because the
# public export allows no `errno`: this file system can't force a file to disk.
# Windows itself reports any failed fsync as EBADF, which must stop the press.
_NO_SYNC = {22, 38, 40, 45, 78, 95, 129}


def _write_file(path: str, fill: Callable, sync: bool = False, **how: Any) -> None:
    """Replace a file in one step, or leave it as it was. With `sync` a power
    cut can't leave it empty or cut off either, where the file system can do that."""
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    handle = open(tmp, **how)  # outside the try: a file it can't open isn't its to delete
    try:
        with handle:
            fill(handle)
            if sync:
                handle.flush()
                try:
                    os.fsync(handle.fileno())
                except OSError as err:
                    if err.errno not in _NO_SYNC:
                        raise
        os.replace(tmp, path)
    except Exception:
        _unlink_quietly(tmp)
        raise
    if sync:
        _sync_folder(os.path.dirname(path))


def _write_json(path: str, value: Any, sync: bool = False) -> None:
    def fill(handle: Any) -> None:
        json.dump(value, handle, ensure_ascii=False, indent=2)
        handle.write("\n")

    _write_file(path, fill, sync, mode="w", encoding="utf-8")


def _sync_folder(folder: str) -> None:
    """Make a replaced file's new name last through a power cut. Windows can't
    open a folder, and the file is in place whether this works or not."""
    try:
        fd = os.open(folder, os.O_RDONLY)
    except OSError:
        return
    try:
        os.fsync(fd)
    except OSError:
        pass
    finally:
        os.close(fd)


def _unlink_quietly(path: str) -> None:
    try:
        os.unlink(path)
    except OSError:
        pass


# A name preset_file_name can make, with a number after it. Half a character
# can't be in a file's name, and saving one fails.
_PRESET_FILE = re.compile(r'Spoolroom[^\\/:*?"<>|\x00-\x1f\ud800-\udfff]{0,110}\.json')
_HALF_CHARACTER = re.compile(r"[\ud800-\udfff]")
# How many presses look again at a preset that couldn't be read when the record
# was mended. One that never can be is then forgotten.
PRESET_LOOKS = 20


def _is_preset_file(file: Any) -> bool:
    """Whether this can be the name of a preset this plugin made. A damaged
    record can hold any other, which must be neither deleted nor stop a press."""
    return isinstance(file, str) and _PRESET_FILE.fullmatch(file) is not None


def _read_preset(folder: str, file: str) -> Any:
    """What a preset file holds; None when that isn't JSON, or it isn't a file.
    Raises OSError when it is there and can't be read now."""
    path = os.path.join(folder, file)
    if os.path.exists(path) and not os.path.isfile(path):
        return None  # a folder, or a pipe, which would never answer
    try:
        with open(path, "r", encoding="utf-8") as handle:
            return json.load(handle)
    except (FileNotFoundError, ValueError, RecursionError):
        return None


def _preset_settings(doc: dict) -> dict:
    """The entries of a preset in the form this plugin gives a setting: a list of one string."""
    return {k: v for k, v in doc.items() if isinstance(v, list) and len(v) == 1 and isinstance(v[0], str)}


def _preset_text(file: str, doc: Any) -> Optional[str]:
    """The document as the record has it, when it is one this plugin writes under
    that name: only its keys, each value in the form it gives them, and the
    temperatures it writes in pairs the same. That tells the shape, not who wrote
    it: the values can be anyone's."""
    if not _is_preset_file(file) or not isinstance(doc, dict):
        return None
    parent = doc.get("inherits")
    if not isinstance(parent, str) or not parent:
        return None
    of = {key: _first(value) for key, value in doc.items()}
    try:
        overrides = preset_overrides({
            "colorHex": of.get("filament_colour"), "material": of.get("filament_type"),
            "vendorName": of.get("filament_vendor"), "pricePaid": of.get("filament_cost"), "initialNetG": 1000,
            "densityGCm3": of.get("filament_density"), "diameterMm": of.get("filament_diameter"),
            "extruderTemp": of.get("nozzle_temperature"), "bedTemp": of.get("hot_plate_temp"),
        })
        if doc != preset_document(file[:-len(".json")], parent, overrides):
            return None
        text = json.dumps(doc, ensure_ascii=False, sort_keys=True)
    except (ValueError, OverflowError, RecursionError):
        return None
    return None if _HALF_CHARACTER.search(text) else text


def _file_id(path: str) -> Optional[tuple]:
    """The same for two names of one file; None when that can't be told."""
    try:
        found = os.lstat(path)
    except (OSError, ValueError):
        return None
    return (found.st_dev, found.st_ino) if found.st_ino else None


def _under_other_names(folder: str, files: Iterable[str], there: set) -> set:
    """Those of the files `there` that `files` has under another name: a folder
    that ignores letter case, or how an accent is stored, keeps the name a file
    first had. The folder itself is asked, so where "red" and "Red" are two
    files they stay two."""
    ids = {_file_id(os.path.join(folder, file)) for file in files if file not in there} - {None}
    return {file for file in there if ids and _file_id(os.path.join(folder, file)) in ids}


def _file_mark(path: str) -> Optional[list]:
    """What changes when someone saves the file, read without opening it."""
    try:
        found = os.stat(path)
    except OSError:
        return None
    return [found.st_size, found.st_mtime_ns, found.st_ino]


@dataclass
class PresetRecord:
    """The good parts of `.spoolroom-presets.json`."""
    files: set = field(default_factory=set)
    made: dict = field(default_factory=dict)
    made_for: dict = field(default_factory=dict)  # `filaments` in the file
    # {file: {"was": its _file_mark, "presses": how many looked}}, for those
    # that couldn't be read when the record was mended.
    unread: dict = field(default_factory=dict)
    # Not saved: {file: its settings as they are now}, for a preset changed since
    # it was made, when nothing says what it was made from. Tells whose it is.
    now: dict = field(default_factory=dict)
    whole: bool = True  # nothing to mend
    listed: bool = True  # `files` is every file the record named


_JSON_GAP = re.compile(r"[ \t\r\n]*")


def _json_entries(text: str, at: int) -> tuple[list, bool, Any, int]:
    """The whole entries, (key, value), of the JSON list or object that starts
    at `at`, however it goes on: ([entries], whether it ends, the key and the
    place of the value that isn't whole). A key is None in a list."""
    def skip(i: int) -> int:
        return _JSON_GAP.match(text, i).end()

    read = json.JSONDecoder().raw_decode
    entries: list = []
    ends = {"[": "]", "{": "}"}.get(text[at:at + 1])
    key: Any = None
    at = skip(at + 1)
    if ends is None or text[at:at + 1] == ends:
        return entries, ends is not None, None, at
    while True:
        try:
            if ends == "}":
                key, at = read(text, at)
                at = skip(at)
                if not isinstance(key, str) or text[at:at + 1] != ":":
                    return entries, False, None, at
                at = skip(at + 1)
            value, after = read(text, at)
        except (ValueError, RecursionError):
            return entries, False, key, at
        after = skip(after)
        then = text[after:after + 1]
        # A string, a list and an object say where they end; 12 can be the start of 123.
        if then not in (",", ends) and not isinstance(value, (str, list, dict)):
            return entries, False, key, at
        entries.append((key, value))
        if then != ",":
            return entries, then == ends, None, after
        at = skip(after + 1)


def _is_document(text: Any) -> bool:
    try:
        return isinstance(json.loads(text), dict)
    except (TypeError, ValueError, RecursionError):
        return False


def _salvage(text: str) -> tuple[dict, bool]:
    """What is whole of a record that can't be read in one piece, from its start
    to where it is damaged, and whether that is all of `files`."""
    entries, _, key, at = _json_entries(text, _JSON_GAP.match(text).end())
    state = dict(entries) if text.lstrip()[:1] == "{" else {}
    listed = "files" in state
    if key is not None and key not in state:
        inside = _json_entries(text, at)[0]
        state[key] = dict(inside) if text[at:at + 1] == "{" else [value for _, value in inside]
    if isinstance(state.get("made"), dict):
        # A quote where the damage starts ends a text early. The preset is asked instead.
        state["made"] = {file: made for file, made in state["made"].items() if _is_document(made)}
    return state, listed


def _load_preset_state(bundle_dir: str) -> PresetRecord:
    try:
        with open(os.path.join(bundle_dir, PRESET_STATE_FILE), "rb") as handle:
            data = handle.read()
    except FileNotFoundError:  # none yet
        return PresetRecord()
    # One that is there but can't be read now is raised instead: it may be fine.
    whole = listed = True
    try:
        text = data.decode("utf-8")
    except UnicodeDecodeError as err:
        text, whole = data[:err.start].decode("utf-8"), False
    try:
        state = json.loads(text)
    except (ValueError, RecursionError):
        whole = False
        state, listed = _salvage(text)
    state = state if isinstance(state, dict) else {}
    files, made, made_for, unread = (state.get(part) for part in ("files", "made", "filaments", "unread"))
    listed = listed and isinstance(files, list) and all(_is_preset_file(file) for file in files)

    def good(part: Any, *kinds: type) -> dict:
        """The entries of a part whose value can be the plugin's, and be saved."""
        return {file: v for file, v in (part.items() if isinstance(part, dict) else ())
                if _is_preset_file(file) and type(v) in kinds
                and not (isinstance(v, str) and _HALF_CHARACTER.search(v))}

    def looked_at(seen: dict) -> bool:
        was = seen.get("was")
        return (type(was) is list and all(type(n) is int for n in was)
                and type(seen.get("presses")) is int and 0 <= seen["presses"] <= PRESET_LOOKS)

    return PresetRecord(
        files={file for file in files if _is_preset_file(file)} if isinstance(files, list) else set(),
        made=good(made, str), made_for=good(made_for, int, str),
        unread={file: {"was": seen["was"], "presses": seen["presses"]}
                for file, seen in good(unread, dict).items() if looked_at(seen)},
        whole=whole and listed, listed=listed)


def _save_preset_state(bundle_dir: str, record: PresetRecord) -> None:
    files = sorted(record.files)
    state = {"files": files, "unread": {file: record.unread[file] for file in sorted(record.unread)},
             "made": {file: record.made[file] for file in files if file in record.made},
             # Beside `files` and `made`, which older plugins read, and drop this and `unread`.
             "filaments": {file: record.made_for[file] for file in files if record.made_for.get(file) is not None}}
    if not record.unread:
        del state["unread"]
    _write_json(os.path.join(bundle_dir, PRESET_STATE_FILE), state, sync=True)


def mend_preset_state(bundle_dir: str, again: bool = True) -> Optional[str]:
    """Make the record again when it is damaged: from what is left of it and,
    unless that still has the whole list of files, from the presets in the folder
    that have the shape this plugin writes. No preset is touched, and the damaged
    record is kept beside the new one. So is a copy of every preset known by its
    contents alone: someone's own copy of one, renamed and with other values,
    looks the same, and a later press removes it like any preset off the shelf.
    A preset that can't be read now is remembered, and later presses look at it
    in the same way, unless someone has saved it since; not with `again` off,
    for a caller that could not say what was found. Returns the name the
    damaged record is kept under, or that of the copies when a later look found
    some; None when there is nothing to say."""
    record = _load_preset_state(bundle_dir)
    if record.whole and not (again and record.unread):
        return None
    folder, state_path = os.path.join(bundle_dir, "filament"), os.path.join(bundle_dir, PRESET_STATE_FILE)
    try:
        there = set(os.listdir(folder))
    except OSError as err:
        if record.whole:
            return None
        if not isinstance(err, FileNotFoundError):
            raise
        there = set()
    if not record.listed:
        record.files |= set(record.made)  # only ever holds files that are listed
    known = record.files | _under_other_names(folder, record.files, there)
    told = {}  # {file: its document}, for those the record does not name
    before, record.unread = record.unread if record.listed else {}, {}
    for file in sorted((there & set(before) if record.listed else there) - known):
        mark = _file_mark(os.path.join(folder, file))
        seen = before.get(file, {"was": mark, "presses": 0})
        if not _is_preset_file(file) or (mark and seen["was"] != mark):
            continue
        try:
            doc = _read_preset(folder, file)
        except OSError:
            if seen["was"]:  # else nothing would tell that someone saved it since
                record.unread[file] = seen
            continue
        inside = doc.get("name") if isinstance(doc, dict) else None
        name = f"{inside}.json" if isinstance(inside, str) else file
        if name in there or not _under_other_names(folder, [name], {file}):
            name = file  # else as it was written, and as the record had it
        text = _preset_text(name, doc)
        if text is not None:
            told[file] = doc
            record.files.add(name)
            record.made[name] = text
    if record.whole and not told and record.unread.keys() == before.keys():
        return None
    _describe_unrecorded(folder, record)
    stem, ext = os.path.splitext(PRESET_STATE_FILE)
    aside, n = f"{stem}.damaged{ext}", 1
    while any(os.path.lexists(os.path.join(bundle_dir, name)) for name in (aside, _copies_name(aside))):
        n += 1
        aside = f"{stem}.damaged-{n}{ext}"
    try:
        if not record.whole:
            # Copied, not moved: with no record at all, the presets would be forgotten.
            with open(state_path, "rb") as damaged:
                data = damaged.read()
            _write_file(os.path.join(bundle_dir, aside), lambda copy: copy.write(data), sync=True, mode="wb")
        if told:
            _write_json(os.path.join(bundle_dir, _copies_name(aside)), told, sync=True)
        _save_preset_state(bundle_dir, record)
    except Exception:
        for name in (aside, _copies_name(aside)):
            _unlink_quietly(os.path.join(bundle_dir, name))
        raise
    if not record.whole:
        return aside
    return _copies_name(aside) if told else None


def _describe_unrecorded(folder: str, record: PresetRecord) -> None:
    """Ask the preset itself what it was made from, when the record doesn't say.
    What the record says stands: OrcaSlicer may rewrite the file, which must not
    make it look out of date."""
    for file in record.files - set(record.made):
        try:
            doc = _read_preset(folder, file)
        except OSError:
            continue
        text = _preset_text(file, doc)
        if text is not None:
            record.made[file] = text
        elif isinstance(doc, dict):
            record.now[file] = json.dumps(_preset_settings(doc))


def _copies_name(aside: str) -> str:
    """The file beside a damaged record with a copy of each preset that was
    taken back by its contents alone."""
    return aside[:-len(".json")] + ".presets.json"


def _copies_words(bundle_dir: str, copies: str) -> str:
    """How many presets were taken back by their contents alone, how many of
    them this press removed, and where the copies are."""
    kept = f"kept in _local/spoolroom as {copies}."
    try:
        with open(os.path.join(bundle_dir, copies), "r", encoding="utf-8") as handle:
            told = json.load(handle)
    except (OSError, ValueError):
        return f" Presets were recognized by their settings alone. A copy of each is {kept}"
    n, gone = len(told), sum(not os.path.lexists(os.path.join(bundle_dir, "filament", file)) for file in told)
    words = f" {plural_text(n, 'preset')} {'was' if n == 1 else 'were'} recognized by {'its' if n == 1 else 'their'} settings alone"
    if gone:
        words += f", and {gone:,} of them {'was' if gone == 1 else 'were'} removed" if n > 1 else " and removed"
    return f"{words}. A copy{'' if n == 1 else ' of each'} is {kept}"


def mended_words(bundle_dir: str, aside: Optional[str]) -> str:
    """What a press adds to its message when mend_preset_state had to mend."""
    if not aside:
        return ""
    if aside.endswith(_copies_name(".json")):
        return " An earlier press could not read every preset." + _copies_words(bundle_dir, aside)
    words = (" The plugin's list of the presets it made was damaged, so it was made again from what is left of it "
             f"and from the presets in the folder. The old list is kept in _local/spoolroom as {aside}.")
    if os.path.lexists(os.path.join(bundle_dir, _copies_name(aside))):
        words += _copies_words(bundle_dir, _copies_name(aside))
    folder = os.path.join(bundle_dir, "filament")
    try:
        record = _load_preset_state(bundle_dir)
        there = set(os.listdir(folder))
    except OSError:
        return words
    others = {file for file in there - record.files - _under_other_names(folder, record.files, there)
              if file.startswith(PRESET_PREFIX) and file.endswith(".json")}
    n, unread = len(others), len(others & set(record.unread))
    if n:
        words += (f" {plural_text(n, 'other preset')} there with a Spoolroom name could not be recognized as the "
                  f"plugin's and {'was' if n == 1 else 'were'} left alone.")
    if unread:
        words += f" {'It' if n == 1 else f'{unread} of them'} could not be read, so the next press looks again."
    return words


def _read_preset_state(bundle_dir: str) -> PresetRecord:
    """The files recorded as made, what each was last written from, and the
    filament each was made for (none for one an older plugin recorded)."""
    mend_preset_state(bundle_dir, again=False)
    record = _load_preset_state(bundle_dir)
    _describe_unrecorded(os.path.join(bundle_dir, "filament"), record)
    record.made_for = {file: f for file, f in record.made_for.items() if file in record.files}
    return record


def write_preset_bundle(bundle_dir: str, documents: list[dict], most: int = PRESETS_PER_RUN,
                        keep: Optional[dict] = None) -> dict:
    """Write up to `most` of the bundle's filament presets, the missing ones
    first, then the ones whose spool changed, then the rest again; and remove
    the ones this plugin wrote before that are not in `documents` at all (a
    filament with no spool left). A preset still to come is never removed, nor
    is a file in `keep`, {file: its filament, or None when that is a guess}: the
    filament is on the shelf but can't be made now, so its file and what is
    recorded of it stay as they are, and only a missing id is added. Only files
    this plugin recorded are ever removed. When a write fails, the presets written
    before it are recorded, then the failure is raised. Returns
    {written, removed, left, kept}: `left` those still to make or update,
    `kept` those of `keep` that are there."""
    folder = os.path.join(bundle_dir, "filament")
    keep = keep or {}
    record = _read_preset_state(bundle_dir)
    previous, made, made_for = record.files, record.made, record.made_for
    try:
        there = set(os.listdir(folder))
    except OSError:
        there = set()
    wanted = {doc["name"] + ".json": {k: v for k, v in doc.items() if k != PRESET_FILAMENT_KEY} for doc in documents}
    wanted_for = {doc["name"] + ".json": doc.get(PRESET_FILAMENT_KEY) for doc in documents}
    texts = {name: json.dumps(doc, ensure_ascii=False, sort_keys=True) for name, doc in wanted.items()}
    missing = [name for name in wanted if name not in there]
    changed = [name for name in wanted if name in there and made.get(name) != texts[name]]
    waiting = missing + changed
    due = set(waiting)
    batch = (waiting + [name for name in wanted if name not in due])[:most]
    kept = previous & set(keep)
    # Removed before anything is written: where a folder ignores case, "red" and
    # "Red" are one file, and removing the old name last would take the new one.
    removed = 0
    for file_name in previous - set(wanted) - kept:
        path = os.path.join(folder, file_name)
        if os.path.basename(file_name) != file_name or (os.path.isdir(path) and not os.path.islink(path)):
            continue  # never a path outside the folder, and a folder is not a preset
        try:
            os.unlink(path)
            removed += 1
        except FileNotFoundError:
            pass
    done: set = set()
    failure: Optional[Exception] = None
    try:
        for name in batch:
            _write_json(os.path.join(folder, name), wanted[name])
            done.add(name)
        _write_json(
            os.path.join(bundle_dir, "bundle_metadata.json"),
            {"id": PRESET_BUNDLE_ID, "name": "Spoolroom", "version": PLUGIN_VERSION},
        )
    except Exception as err:  # noqa: BLE001 - raised below, once what was written is recorded
        failure = err
    files = (previous & set(wanted)) | kept | done
    for name in files:
        # One still to be written over stays the filament's it was made for.
        if name in done or (name in wanted and made.get(name) == texts[name]):
            made_for[name] = wanted_for[name]
        elif keep.get(name) is not None:
            made_for[name] = keep[name]
    looked = {file: {**seen, "presses": seen["presses"] + 1} for file, seen in record.unread.items()
              if file not in files and seen["presses"] < PRESET_LOOKS}
    try:
        _save_preset_state(bundle_dir, PresetRecord(
            files, {**made, **{name: texts[name] for name in done}}, made_for, looked))
    except Exception as err:  # noqa: BLE001 - raised below
        # What was written stays: a later press records it if its filament is
        # still on the shelf, and one deleted by mistake can't be brought back.
        failure = failure or err
    if failure:
        raise failure
    return {"written": len(batch), "removed": removed, "left": max(0, len(waiting) - len(batch)),
            "kept": sum(os.path.lexists(os.path.join(folder, name)) for name in kept)}


def make_presets(bundle_dir: str, spools: list[dict], parent_for: Callable) -> tuple[str, int]:
    """One press of "Make or update presets": what to tell the member, and how
    many presets are left for the next press. `parent_for` gives the preset a
    material starts from, or None: that filament keeps the preset it has, or is
    skipped when it has none."""
    parents: dict = {}
    presets = filament_presets(spools)
    for p in presets:
        family = material_family(p["material"])
        if family not in parents:
            parents[family] = parent_for(p["material"])
        p["parent"] = parents[family]
    keep: dict = {}
    if None in parents.values():
        here = {p["filament"] for p in presets}
        finished = filament_presets([{**s, "status": "open"} for s in spools
                                     if not in_use(s) and s.get("filamentId") not in here])
        record = _read_preset_state(bundle_dir)
        keep = match_recorded_names(presets, record.files, {**record.now, **record.made}, record.made_for, finished)
    docs = [{**preset_document(p["name"], p["parent"], p["overrides"]), PRESET_FILAMENT_KEY: p["filament"]}
            for p in presets if p["parent"] is not None]
    result = write_preset_bundle(bundle_dir, docs, keep=keep)
    left, kept = result["left"], result["kept"]
    skipped = len(presets) - len(docs) - kept
    if left:
        text = (f"{len(docs) - left:,} of {len(docs):,} filament presets are ready under _local/spoolroom. "
                f"{left:,} left to make or update: choose Make the next {min(left, PRESETS_PER_RUN)}.")
    elif docs or not kept:
        text = f"{plural_text(len(docs), 'filament preset')} ready under _local/spoolroom."
    else:
        text = ""  # "0 ready" would be untrue: the kept ones are there
    not_made = [f"{plural_text(kept, 'filament preset')} kept and not updated"] if kept else []
    if skipped:
        not_made.append(f"{plural_text(skipped, 'filament')} skipped")
    if not_made:
        text += f" {', '.join(not_made)}: no preset of that material to start from."
    return text.strip(), left


def remove_preset_bundle(bundle_dir: str) -> int:
    """Remove every preset this plugin wrote; the count removed."""
    return write_preset_bundle(bundle_dir, [])["removed"]


# ---------------------------------------------------------------------------
# One read of the shelf
# ---------------------------------------------------------------------------


class Shelf:
    """One whole read of the spools, and what the pages need from all of them,
    worked out once: every poll asks for the same answers on OrcaSlicer's UI
    thread, and a shelf can hold tens of thousands of spools.

    The list is never changed in place; another read is another Shelf. An
    answer is kept while snapshots keep asking for it (`turn`), so what is
    held follows the filaments in use and never has to start over."""

    def __init__(self, spools: list[dict]):
        self.spools = spools
        self.by_id = {int(s["id"]): s for s in spools if "id" in s}
        self._now: dict = {}
        self._before: dict = {}
        self._colors: Optional[dict] = None

    def _once(self, key: tuple, work: Callable) -> Any:
        if key not in self._now:
            self._now[key] = self._before[key] if key in self._before else work()
        return self._now[key]

    def turn(self) -> None:
        """A snapshot is done: drop what neither it nor the one before asked for."""
        self._before, self._now = self._now, {}

    def held(self, ids: Any) -> list[dict]:
        """The spools with these ids, for a check that needs only them."""
        wanted = {int(i) for i in ids if i not in (None, "")}
        return [self.by_id[i] for i in wanted if i in self.by_id]

    def title(self, spool_id: Any) -> Optional[str]:
        spool = self.by_id.get(spool_id)
        return spool_title(spool) if spool is not None else None

    def _comparisons(self, color: str) -> dict:
        """{color_key: how it compares with `color`}, each key once."""
        if self._colors is None:
            self._colors = {key: read_color(*key) for key in {color_key(s) for s in self.spools}}
        asked = read_color(color)
        return {key: compare_read(asked, roll) for key, roll in self._colors.items()}

    def _compare(self, color: Any, spool: dict) -> tuple[float, Optional[str]]:
        color = str(color or "")
        return self._once(("compared", color), lambda: self._comparisons(color))[color_key(spool)]

    def suggest(self, color: Any, material: Any) -> Suggestion:
        return self._once(
            ("suggest", str(color or ""), material_family(material), material_key(material)),
            lambda: suggest_spool(color, material, self.spools, self._compare),
        )

    def order(self, material: Any, color: Any, in_printer: Any) -> list[tuple[str, list[int]]]:
        """order_spools for this shelf. The ranking is asked for every time so
        that it is kept: a spool loaded or taken out then only regroups it."""
        ranked = self._once(
            ("ranked", str(color or "")), lambda: rank_spools(self.spools, color, self._compare)
        )
        loaded = frozenset(int(i) for i in in_printer)
        return self._once(
            ("order", str(color or ""), material_family(material), loaded),
            lambda: group_spools(ranked, material, loaded),
        )

    def rows(self, in_printer: dict) -> list[dict]:
        """The spools as the pages draw them, by name."""
        plain = self._once(("rows",), self._rows)
        if not in_printer:
            return plain
        return self._once(
            ("rows", tuple(sorted(in_printer.items()))),
            lambda: [{**r, "loadedIn": in_printer.get(r["id"])} if r["id"] in in_printer else r for r in plain],
        )

    def _rows(self) -> list[dict]:
        return [
            {
                "id": s.get("id"),
                "title": spool_title(s),
                "material": s.get("material"),
                "colorHex": s.get("colorHex"),
                "colors": [c for c in str(s.get("multiColorHexes") or "").replace(";", ",").split(",") if c.strip()],
                "remainingG": s.get("remainingG"),
                "low": is_low(s),
                "sealed": str(s.get("status", "")).lower() == "sealed",
                "place": spool_place(s),
                "amount": amount_view(s),
                "netG": _net(s),
                "loadedIn": None,
            }
            for s in sorted(self.spools, key=lambda s: spool_title(s).lower())
        ]

    def preset_count(self) -> int:
        return self._once(("presets",), lambda: len(preset_filaments(self.spools)))

    def prepare(self, slot_info: list[dict], in_printer: dict) -> None:
        """Work out what the next snapshot asks for, on the thread that read
        the shelf instead of OrcaSlicer's UI thread."""
        self.rows(in_printer)
        self.preset_count()
        for info in slot_info:
            self.suggest(info.get("color"), info.get("material"))
            self.order(info.get("material"), info.get("color"), in_printer)


# ---------------------------------------------------------------------------
# Set loaded filament: the member's picks as a printer's loaded spools
# ---------------------------------------------------------------------------

MID_PRINT_NOTE = "The print running now keeps its current spools; this applies from the next print."

# The plan: the slice's filaments and the spool chosen for each, kept in
# Spoolroom as a queued print for the linked printer so the finished print is
# charged exactly from it. Quick
# changes (picking spools one after another) are sent once, this long after
# the last one.
PLAN_DEBOUNCE_S = 1.5
PLAN_RETRY_NOTE = "Couldn't update Spoolroom; will retry."
# The slicer's filament numbers the server takes (T0..T63).
PLAN_MAX_FILAMENTS = 64


# ---------------------------------------------------------------------------
# OrcaSlicer's lifecycle events, as its source fires them
# ---------------------------------------------------------------------------
#
# Read from OrcaSlicer v2.5.3 (40c05129).
#
#   UploadStarted / UploadFinished   a print host upload (Moonraker, OctoPrint,
#       a Snapmaker U1...). ctx.name is the temporary SOURCE file's name
#       (".OrcaSlicer.upload.xxxx", or ".<pid>.<n>.3mf"), never the name the
#       printer stores; no device, no job id, and nothing says whether the
#       upload also starts the print. msg is empty on Started.
#       The name the printer stores reaches a plugin one way only: the
#       slicing pipeline's G-code step (psGCodePostProcess), which OrcaSlicer
#       runs on that same temporary file just before it queues the upload,
#       with ctx.output_name the upload's name (after the send dialog and any
#       post-processing script renamed it). Controller.note_upload keeps it
#       under the temporary file's name, and the UploadStarted for that file
#       takes it. A ".gcode.3mf" upload skips that step, so it has no name.
#   SendJobStarted / SendJobFinished a Bambu-style "send to the printer's
#       storage": the file goes there as ctx.name + ".gcode.3mf". It starts no
#       print. ctx.device_id, ctx.source "send_job".
#   PrintJobStarted / PrintJobFinished a print started from OrcaSlicer:
#       ctx.source "print_job" (ctx.name is the project name the printer is
#       given, cut at 100 characters; a model from MakerWorld goes under its
#       own title instead, which the event does not carry) or "task_manager"
#       (one per printer of a multi-printer send, with ctx.job_id).
#   A Finished event has code Warn and msg "cancelled", or code Error.
#
# "verify_job" is OrcaSlicer's own connection check, never a print.
ORCA_VERIFY_JOB = "verify_job"
PRINT_NAME_MAX = 100  # truncate_string(m_project_name, 100), PrintJob.cpp
SEND_STARTED = {"UploadStarted": "upload", "SendJobStarted": "storage", "PrintJobStarted": "print"}
SEND_FINISHED = {"UploadFinished": "upload", "SendJobFinished": "storage", "PrintJobFinished": "print"}
JOB_FORGET_S = 6 * 3600
# The slicing pipeline step that learns a print host upload's name: its name
# in Process > Others > Slicing Pipeline Plugin, and the host OrcaSlicer gives
# a local export (never an upload).
FILE_NAME_STEP = "Spoolroom: match prints by file name"
LOCAL_EXPORT_HOST = "File"
UPLOAD_NAMES_MAX = 32


@dataclass(frozen=True)
class SendJob:
    """One send, upload or print start, from one Started event."""

    # What tells this job from another and pairs Started with Finished:
    # only fields OrcaSlicer sets for that route.
    key: tuple
    # "upload" (print host), "storage" (to the printer's storage, no print
    # started) or "print" (a print started).
    route: str
    # The name the file or print has on the printer, where OrcaSlicer's source
    # defines one for the route; None where it gives none (a print host
    # upload). Never a title, and never an earlier slice's name.
    file_name: Optional[str]


def send_job(event: str, name: Any = "", device_id: Any = "", job_id: Any = "", source: Any = "") -> Optional[SendJob]:
    """The job a Started or Finished event is about; None for any other event
    and for OrcaSlicer's connection check."""
    route = SEND_STARTED.get(event) or SEND_FINISHED.get(event)
    if route is None:
        return None
    name, device_id = str(name or "").strip(), str(device_id or "").strip()
    job_id, source = str(job_id or "").strip(), str(source or "").strip()
    if name == ORCA_VERIFY_JOB:
        return None
    if route == "upload":
        return SendJob(("upload", name), route, None)
    if route == "storage":
        return SendJob(("storage", device_id, name), route, f"{name}.gcode.3mf"[:255] if name else None)
    return SendJob(("print", source, device_id, job_id, name), route, name[:PRINT_NAME_MAX] or None)


SEND_NAMED_UPLOAD = "Sent to the printer as {name} with these spools."
SEND_NOTES = {
    "upload": (
        "Sent to the printer with these spools. OrcaSlicer does not tell plugins the name this "
        "file has on the printer, so if Spoolroom can't match the finished print it asks you."
    ),
    "storage": "Sent to the printer's storage with these spools. No print was started from OrcaSlicer.",
    "print": "Print started with these spools.",
}
SEND_UNCHECKED = (
    "This went to the printer before Spoolroom had checked the current slice, so no spools were "
    "sent with it. Spoolroom asks which spools it used when the print finishes."
)
SEND_CANCELLED = "The send was cancelled before it finished."
SEND_FAILED = "The send did not finish: OrcaSlicer reported an error."


def sliced_file_name(path: Any) -> Optional[str]:
    """The file's own name, without its folder; None when there is none.
    The plan is keyed by it (with the printer), as the printer will name the
    print."""
    name = str(path or "").replace("\\", "/").rstrip("/").split("/")[-1].strip()
    return name[:255] or None


def plan_filaments(
    usage: list[SlotUsage], slot_info: list[dict], assignments: dict, sources: dict
) -> list[dict]:
    """The plan's filaments, one per used slicer filament: its 0-based number
    (the G-code's T<i>), grams, color and material, and the spool for it only
    when the member chose it (for this job, or remembered from an earlier
    slice) or it is the printer's loaded spool the tab showed. `explicit` is
    true only for a roll the member chose for this job ("chosen": picked, or
    a suggestion accepted with "Use it"): Spoolroom charges that filament to
    it over the loaded slot and any color. A suggestion the member did not
    accept is never sent: that filament goes with no spool."""
    info = {int(i.get("slot", 0)): i for i in slot_info}
    out = []
    for use in usage:
        index = int(use.slot) - 1
        if index < 0 or index >= PLAN_MAX_FILAMENTS or use.grams <= 0:
            continue
        raw = assignments.get(str(use.slot))
        source = sources.get(use.slot)
        trusted = source in ("chosen", "remembered", "loaded")
        spool_id = int(raw) if trusted and raw not in (None, "") else None
        f: dict = {
            "slicerIndex": index,
            "grams": round(float(use.grams), 2),
            "spoolId": spool_id,
            "explicit": spool_id is not None and source == "chosen",
        }
        color = _hex_rgb(info.get(use.slot, {}).get("color"))
        if color:
            f["colorHex"] = "#%02X%02X%02X" % color
        material = str(info.get(use.slot, {}).get("material") or "").strip()
        if material:
            f["material"] = material[:40]
        out.append(f)
    return out


def plan_sent_line(filaments: list[dict], spools: list[dict]) -> str:
    """What Spoolroom accepted, in words: "Sent to Spoolroom: filament 1,
    Blue PLA (your pick); filament 2, no roll." The queued print shows the
    same a few seconds later."""
    titles = {int(s["id"]): spool_title(s) for s in spools if "id" in s}
    parts = []
    for f in filaments:
        n = int(f["slicerIndex"]) + 1
        sid = f.get("spoolId")
        if sid is None:
            parts.append(f"filament {n}, no spool")
        else:
            name = titles.get(int(sid), "a spool")
            parts.append(f"filament {n}, {name}" + (" (your pick)" if f.get("explicit") else ""))
    return "Sent to Spoolroom: " + "; ".join(parts) + "."


def prefill_loadout(physical: list[dict], picks: dict, spools: list[dict]) -> dict:
    """Which spool to offer in each physical slot of the printer, from the
    member's per-filament picks ({"1": spool_id}). Slicer filament i is not
    tool i: a Snapmaker U1 remaps filaments to tools at print start, and a
    Bambu AMS maps them at send. So a pick lands on a slot only:

    - by color: the slot reports a roll whose color is within the app's
      "similar" band (CIEDE2000, delta E 12) of the picked spool's, of the
      same material family when both are known, and nothing else is as near
      (within COLOR_MATCH_AMBIGUITY_DELTA_E). Never by the color family alone:
      the question here is which slot holds the roll, a printer with two blues
      loaded has two, and a slot saved from this form is charged from then on
      whatever its color;
    - or on a printer with one slot and one pick, when that slot reports no
      color (nothing to remap, nothing to contradict it).

    Every other slot is None: "Keep as is". Returns {slotOrTool: spool_id}
    for the slots it fills."""
    by_id = {int(s["id"]): s for s in spools if "id" in s}
    chosen: list[int] = []
    for _, raw in sorted(picks.items(), key=lambda kv: int(kv[0]) if str(kv[0]).isdigit() else 0):
        try:
            sid = int(raw)
        except (TypeError, ValueError):
            continue
        if sid in by_id and sid not in chosen:
            chosen.append(sid)
    out: dict = {}
    if not chosen or not physical:
        return out

    pairs: list[tuple[float, str, int]] = []
    for slot in physical:
        reported = slot.get("reported") or {}
        color = reported.get("colorHex")
        if not color:
            continue
        for sid in chosen:
            spool = by_id[sid]
            a, b = material_family(reported.get("material")), material_family(spool.get("material"))
            if a and b and a != b:
                continue
            dist = color_distance(color, spool_color(spool))
            if dist is None or match_band(dist) == "far":
                continue
            pairs.append((dist, str(slot["slotOrTool"]), sid))
    pairs.sort()
    used_slots: set = set()
    used_picks: set = set()
    for dist, slot_name, sid in pairs:
        if slot_name in used_slots or sid in used_picks:
            continue
        rivals = [
            d for d, s2, p2 in pairs
            if (d, s2, p2) != (dist, slot_name, sid)
            and (s2 == slot_name or p2 == sid)
            and s2 not in used_slots and p2 not in used_picks
            and d - dist < COLOR_MATCH_AMBIGUITY_DELTA_E
        ]
        if rivals:
            # Two rolls of near one color, or two picks near one roll: the
            # member says which, never a guess.
            used_slots.add(slot_name)
            used_picks.add(sid)
            continue
        out[slot_name] = sid
        used_slots.add(slot_name)
        used_picks.add(sid)

    if not out and len(physical) == 1 and len(chosen) == 1:
        only = physical[0]
        if not (only.get("reported") or {}).get("colorHex"):
            out[str(only["slotOrTool"])] = chosen[0]
    return out


# Where a prefilled row of "Set loaded filament" came from, in the words the
# row shows under its picker.
PREFILL_SOURCES = {
    "color": "Same color as the printer reports here",
    "only": "The only slot, for the only filament",
    "now": "Loaded now in Spoolroom",
    "unconfirmed": "Matched from the printer's report, not confirmed yet",
    "remembered": "Your last choice for this slot",
}


def prefill_rows(
    physical: list[dict],
    picks: dict,
    spools: list[dict],
    mode: str = "color",
    remembered: Optional[dict] = None,
) -> dict:
    """Each physical slot's prefilled spool and where it came from:
    {slotOrTool: {"spoolId": id, "source": key of PREFILL_SOURCES}}, for the
    rows it fills (the others start as "Keep as is"). In order:

    1. "color": a pick the printer's reported color places (prefill_loadout),
       only in Match by color: in Trust the slot the printer's color says
       nothing (the member sets only the material there);
    2. "only": one slot and one pick (nothing to remap);
    3. "now": the spool Spoolroom has loaded there, set or confirmed by a
       person or by the last print's plan;
    4. "remembered": the spool the member last set in this slot from this
       computer, for this printer preset, when Spoolroom has nothing
       confirmed there;
    5. "unconfirmed": the spool the sync matched there that nobody confirmed.

    Never a pick by its number: slicer filament i is not tool i on a printer
    that remaps (a Snapmaker U1, a Bambu AMS). One spool fills one row."""
    by_id = {int(s["id"]): s for s in spools if "id" in s and in_use(s)}
    rows = (
        physical
        if mode != "slot"
        else [{**slot, "reported": None} for slot in physical]
    )
    placed = prefill_loadout(rows, picks, spools)
    out: dict = {}
    used: set = set()
    colored = mode != "slot" and any((s.get("reported") or {}).get("colorHex") for s in physical)
    for name, sid in placed.items():
        out[name] = {"spoolId": sid, "source": "color" if colored else "only"}
        used.add(sid)
    remembered = remembered or {}
    for slot in physical:
        name = str(slot["slotOrTool"])
        if name in out:
            continue
        now = slot.get("spoolId")
        if now is not None and slot.get("confirmed") and int(now) not in used:
            out[name] = {"spoolId": int(now), "source": "now"}
            used.add(int(now))
            continue
        mine = remembered.get(name)
        try:
            mine = int(mine) if mine is not None else None
        except (TypeError, ValueError):
            mine = None
        if mine is not None and mine in by_id and mine not in used:
            out[name] = {"spoolId": mine, "source": "remembered"}
            used.add(mine)
            continue
        if now is not None and int(now) not in used:
            out[name] = {"spoolId": int(now), "source": "unconfirmed"}
            used.add(int(now))
    return out


def loadout_changes(physical: list[dict], selected: dict) -> list[dict]:
    """The slots to send: every row the member set to a spool that differs
    from what is loaded there, or confirms a spool the printer's report
    matched. A row left as "Keep as is" (None) is never sent."""
    out = []
    for slot in physical:
        name = str(slot["slotOrTool"])
        pick = selected.get(name)
        if pick is None:
            continue
        if slot.get("spoolId") == int(pick) and slot.get("confirmed"):
            continue
        out.append({"slotOrTool": name, "spoolId": int(pick)})
    return out


def loadout_note(view: Optional[dict]) -> Optional[str]:
    """The line under the button while the printer is printing."""
    return MID_PRINT_NOTE if view and view.get("printing") else None


# ---------------------------------------------------------------------------
# Talking to Spoolroom
# ---------------------------------------------------------------------------


PERMISSION_MESSAGE = (
    "OrcaSlicer didn't let Spoolroom reach spoolroom.app. Check the plugin's permissions in "
    "OrcaSlicer's Plugins window."
)
DISCONNECTED_MESSAGE = (
    "Disconnected on this computer. To stop the key working too, disconnect it in "
    "Spoolroom: Settings → Printers & connections → OrcaSlicer."
)
FORGET_FAILED_MESSAGE = (
    "Couldn't remove the key from this computer, so OrcaSlicer would connect again when it "
    "restarts. Try Disconnect again, or disconnect it in Spoolroom: "
    "Settings → Printers & connections → OrcaSlicer."
)
ENDED_ELSEWHERE_MESSAGE = (
    "Spoolroom isn't connected on this computer any more (another copy of the plugin ended it). "
    "Connect again to use it here."
)
SAVE_FAILED_MESSAGE = (
    "Connected, but this computer wouldn't let Spoolroom save the connection, so OrcaSlicer "
    "will ask for a code again next time it starts."
)


SPOOLS_UNREADABLE_MESSAGE = (
    "Spoolroom's list of spools couldn't be read to its end, so nothing here was updated. "
    "Try again in a moment."
)

# One spool this version can't read: trying again gives the same answer.
SPOOL_UNREADABLE_MESSAGE = (
    "Spoolroom sent a spool this plugin can't read, so nothing here was updated. Get the newest plugin "
    "in Spoolroom: Settings → Printers & connections → OrcaSlicer. If that doesn't help, contact support."
)

# A press of "Make or update presets" with no whole shelf held.
SHELF_UNREAD_MESSAGE = "Your spools aren't loaded yet."

# The errors behind those two: Spoolroom answered, with a list that can't be used.
SPOOLS_UNREADABLE_CODES = ("bad_answer", "invalid_cursor", "too_many_pages")

# The most one spool request may answer.
SPOOLS_PAGE_SIZE = 500
# Only against a list that never ends, far past any real shelf (100,000
# spools), and under the key's 600 requests per 5 minutes. Reaching it is an
# error, never a shorter list.
SPOOLS_MAX_PAGES = 200


class SpoolroomError(Exception):
    """A refusal with a sentence fit to show the member."""

    def __init__(self, message: str, code: str = "error", status: int = 0):
        super().__init__(message)
        self.code = code
        self.status = status


def version_tuple(version: Optional[str]) -> Optional[tuple[int, int, int]]:
    match = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)", str(version or ""))
    return tuple(int(x) for x in match.groups()) if match else None  # type: ignore[return-value]


def update_available(latest: Optional[str], current: str = PLUGIN_VERSION) -> bool:
    a, b = version_tuple(latest), version_tuple(current)
    return bool(a and b and a > b)


def plural_text(n: int, word: str) -> str:
    return f"{n:,} {word}" if n == 1 else f"{n:,} {word}s"


def computer_name() -> str:
    """What the connection is called in Spoolroom ("OrcaSlicer on Mac"): the
    operating system only. The computer's own name is never sent: it often
    carries its owner's name."""
    try:
        system = platform.system()
    except Exception:  # noqa: BLE001 - a missing name only means a plainer label
        return ""
    return {"Darwin": "Mac", "Windows": "Windows", "Linux": "Linux"}.get(system, "")


def _is_spool(row: Any) -> bool:
    """Whether a row of the spool list can be read as a spool at all."""
    try:
        return isinstance(row, dict) and int(row["id"]) >= 0
    except (KeyError, TypeError, ValueError, OverflowError):
        return False


def same_origin(a: str, b: str) -> bool:
    """Whether two addresses are the same site: scheme, host and port. One that
    carries a name or password is no site: Python takes them for the host."""
    def origin(url: str) -> tuple:
        parts = urllib.parse.urlsplit(url)
        usual = {"https": 443, "http": 80}.get(parts.scheme)
        if usual is None or not parts.hostname or "@" in parts.netloc:
            raise ValueError("not a site")
        return parts.scheme, parts.hostname, usual if parts.port is None else parts.port

    try:
        return origin(a) == origin(b)
    except ValueError:  # also a port that is no number
        return False


class _SameSiteRedirects(urllib.request.HTTPRedirectHandler):
    """Python sends the key along to wherever a redirect points. This follows
    one within Spoolroom only; any other is the error status it came with."""

    def redirect_request(self, req, fp, code, msg, headers, newurl):  # noqa: ANN001, ANN201
        if not same_origin(req.full_url, newurl):
            return None
        return super().redirect_request(req, fp, code, msg, headers, newurl)


class SpoolroomClient:
    def __init__(self, base_url: str = BASE_URL, opener: Optional[Callable] = None):
        self.base_url = base_url
        self._open = opener or urllib.request.build_opener(_SameSiteRedirects).open

    def _request(self, method: str, path: str, token: Optional[str] = None, body: Any = None) -> Any:
        headers = {
            "Accept": "application/json",
            "User-Agent": f"Spoolroom-OrcaSlicer/{PLUGIN_VERSION}",
        }
        data = None
        if body is not None:
            data = json.dumps(body).encode("utf-8")
            headers["Content-Type"] = "application/json"
        if token:
            headers["Authorization"] = f"Bearer {token}"
        req = urllib.request.Request(self.base_url + path, data=data, method=method, headers=headers)
        try:
            with self._open(req, timeout=HTTP_TIMEOUT_S) as resp:
                return json.loads(resp.read().decode("utf-8") or "null")
        except urllib.error.HTTPError as err:
            try:
                payload = json.loads(err.read().decode("utf-8") or "{}")
            except Exception:  # noqa: BLE001 - an unreadable body still has a status
                payload = {}
            finally:
                err.close()
            if not isinstance(payload, dict):
                payload = {}
            code = payload.get("error") or "http_error"
            message = payload.get("message") or self._fallback_message(err.code)
            raise SpoolroomError(message, code, err.code) from None
        except PermissionError:
            # OrcaSlicer's sandbox refused the request (its audit hook raises
            # PermissionError). The key is fine; it is OrcaSlicer's permission.
            raise SpoolroomError(PERMISSION_MESSAGE, "permission") from None
        except urllib.error.URLError as err:
            if isinstance(err.reason, PermissionError):
                raise SpoolroomError(PERMISSION_MESSAGE, "permission") from None
            raise SpoolroomError(
                "Couldn't reach Spoolroom. Check this computer's internet connection.", "offline"
            ) from None
        except (TimeoutError, OSError):
            raise SpoolroomError(
                "Couldn't reach Spoolroom. Check this computer's internet connection.", "offline"
            ) from None

    @staticmethod
    def _fallback_message(status: int) -> str:
        if status == 401:
            return "Spoolroom no longer accepts this connection. Connect again."
        if status == 429:
            return "Too many tries. Wait a few minutes and try again."
        return f"Spoolroom answered with an error ({status}). Try again in a moment."

    def pair(self, code: str, computer: str) -> dict:
        return self._request("POST", "/api/orcaslicer/pair", body={"code": code, "computer": computer})

    def latest_version(self) -> Optional[str]:
        """The version the download serves; None when it can't be read."""
        try:
            answer = self._request("GET", "/api/orcaslicer/version")
        except SpoolroomError:
            return None
        version = answer.get("version") if isinstance(answer, dict) else None
        return version if isinstance(version, str) else None

    def printers(self, token: str) -> list[dict]:
        rows = self._request("GET", "/api/v1/printers", token=token)
        return [p for p in rows if isinstance(p, dict) and not p.get("removedAt")] if isinstance(rows, list) else []

    def match_loadout(self, token: str, printer_id: int, filaments: list[dict]) -> list[dict]:
        """What the printer has loaded, matched to the slice's filaments, one
        per filament in order. Writes nothing."""
        query = urllib.parse.urlencode(
            {"printerId": str(int(printer_id)), "filaments": json.dumps(filaments, separators=(",", ":"))}
        )
        answer = self._request("GET", f"/api/v1/prints/match-loadout?{query}", token=token)
        rows = answer.get("filaments") if isinstance(answer, dict) else None
        return rows if isinstance(rows, list) else []

    def spools(self, token: str) -> tuple[list[dict], Optional[dict]]:
        """Every spool on the shelf, page by page, and how the workspace
        writes their prices (read_currency; on the first page). All of it or
        an error: from part of the list, a spool on a page that failed would
        read as gone."""
        rows: list[dict] = []
        currency: Optional[dict] = None
        query: dict = {"paged": "1", "limit": str(SPOOLS_PAGE_SIZE)}
        seen: set = set()
        for _ in range(SPOOLS_MAX_PAGES):
            try:
                page = self._request("GET", f"/api/v1/spools?{urllib.parse.urlencode(query)}", token=token)
            except SpoolroomError as err:
                if err.code == "invalid_cursor":
                    raise SpoolroomError(SPOOLS_UNREADABLE_MESSAGE, err.code, err.status) from None
                raise
            except Exception:  # noqa: BLE001 - cut off part way, or not JSON: not a whole page
                raise SpoolroomError(SPOOLS_UNREADABLE_MESSAGE, "bad_answer") from None
            items = page.get("items") if isinstance(page, dict) else None
            if not isinstance(items, list) or "nextCursor" not in page:
                raise SpoolroomError(SPOOLS_UNREADABLE_MESSAGE, "bad_answer")
            if not all(_is_spool(s) for s in items):
                # Skipping one would make a spool on the shelf read as gone.
                raise SpoolroomError(SPOOL_UNREADABLE_MESSAGE, "bad_answer")
            if "cursor" not in query:
                currency = read_currency(page.get("currency"))
            rows.extend(items)
            cursor = page["nextCursor"]
            if cursor is None:
                return rows, currency
            if not isinstance(cursor, str) or not cursor or cursor in seen:
                raise SpoolroomError(SPOOLS_UNREADABLE_MESSAGE, "bad_answer")
            seen.add(cursor)
            query["cursor"] = cursor
        raise SpoolroomError(SPOOLS_UNREADABLE_MESSAGE, "too_many_pages")

    def loaded_filament(self, token: str, printer_id: int) -> dict:
        """The printer's physical slots, what each holds and what the printer
        reports there, and whether it is printing."""
        answer = self._request("GET", f"/api/v1/printers/{int(printer_id)}/loaded", token=token)
        return answer if isinstance(answer, dict) else {}

    def put_plan(self, token: str, printer_id: int, body: dict) -> dict:
        """The plugin's second write: its queued print for this printer and
        the sliced file (PUT /api/v1/printers/{id}/orcaslicer-plan)."""
        answer = self._request(
            "PUT", f"/api/v1/printers/{int(printer_id)}/orcaslicer-plan", token=token, body=body
        )
        return answer if isinstance(answer, dict) else {}

    def set_loaded_filament(self, token: str, printer_id: int, slots: list[dict]) -> dict:
        """The plugin's one write: set these slots' loaded spools. Only from
        the member pressing "Set loaded filament"."""
        answer = self._request(
            "PUT", f"/api/v1/printers/{int(printer_id)}/loaded", token=token, body={"slots": slots}
        )
        return answer if isinstance(answer, dict) else {}


# ---------------------------------------------------------------------------
# What the plugin remembers
# ---------------------------------------------------------------------------
#
# Where (OrcaSlicer 2.5, PluginManager::get_storage_dir): a local plugin's
# orca.host.plugin.storage() is <data_dir>/orca_plugins/plugin_data/<key>,
# and <key> is the installed file's stem made filesystem-safe. A browser's
# "spoolroom_any (1).py" therefore installs as a second plugin keyed
# "spoolroom_any_1_" with an empty folder. Installing over the same file name,
# or deleting the plugin, never touches plugin_data. So every local copy keeps
# its state in one folder, plugin_data/spoolroom_any, whatever its file name
# (state_folder), and a copy that connected in its own folder before 0.17.0
# moves its file there once (adopt_renamed_copy). While there is no shared
# file yet, the key an older renamed copy kept in its own folder is moved
# there too (adopt_sibling_copy), so an update installed under another name
# than that copy's keeps the connection; when older copies hold different
# keys, none is chosen and the update asks for a code. OrcaSlicer lets a
# plugin read and write anywhere under data_dir without asking, so this needs
# no new permission and the key stays in the same per-user data folder.
# A Hub (Orca Cloud) install is keyed by its cloud id and kept per Orca Cloud
# user (plugin_data/_subscribed/<user>/<id>); that folder is used as given and
# nothing crosses between it and a local install's: going between them is a
# new connection.

CANONICAL_KEY = "spoolroom_any"
PLUGIN_DATA_DIR = "plugin_data"
# A busy file on Windows (antivirus, the search indexer, a second copy saving)
# fails open/replace for a moment: retry a few times before giving up.
STATE_IO_ATTEMPTS = 4
STATE_IO_WAIT_S = 0.05


def state_folder(storage: Optional[str]) -> Optional[str]:
    """The folder spoolroom.json lives in for the plugin whose own storage
    folder is `storage`: plugin_data/spoolroom_any for any local install, the
    folder as given otherwise (a Hub install, or a layout this doesn't know)."""
    if not storage:
        return None
    folder = os.path.normpath(storage)
    parent = os.path.dirname(folder)
    if os.path.basename(parent) != PLUGIN_DATA_DIR:
        return folder
    return os.path.join(parent, CANONICAL_KEY)


def read_state_file(folder: Optional[str]) -> tuple[Optional[dict], str]:
    """(contents, outcome): "ok", "missing", "corrupt" (not a JSON object; it
    can be replaced) or "unreadable" (there but couldn't be opened, after
    retries; it must not be written over: it may hold a working key)."""
    if not folder:
        return None, "missing"
    path = os.path.join(folder, STATE_FILE)
    for attempt in range(STATE_IO_ATTEMPTS):
        try:
            with open(path, "r", encoding="utf-8") as handle:
                text = handle.read()
        except FileNotFoundError:
            return None, "missing"
        except (OSError, UnicodeDecodeError) as err:
            if isinstance(err, OSError) and attempt + 1 < STATE_IO_ATTEMPTS:
                time.sleep(STATE_IO_WAIT_S * (attempt + 1))
                continue
            return None, "corrupt" if isinstance(err, UnicodeDecodeError) else "unreadable"
        try:
            raw = json.loads(text)
        except ValueError:
            return None, "corrupt"
        return (raw, "ok") if isinstance(raw, dict) else (None, "corrupt")
    return None, "unreadable"


def write_state_file(folder: Optional[str], payload: dict) -> bool:
    """Replace spoolroom.json in one step; False when it couldn't be. The new
    file is readable by this user only (POSIX), flushed to disk before it
    replaces the old one, and its temporary copy never outlives the call."""
    if not folder:
        return False
    path = os.path.join(folder, STATE_FILE)
    tmp = f"{path}.{os.getpid()}-{threading.get_ident()}.tmp"
    try:
        os.makedirs(folder, exist_ok=True)
        # By path, never os.fdopen(fd): OrcaSlicer checks every open by its
        # path, and refuses one that names only a number off its UI thread.
        with open(tmp, "w", encoding="utf-8", opener=lambda name, flags: os.open(name, flags, 0o600)) as handle:
            json.dump(payload, handle)
            handle.flush()
            os.fsync(handle.fileno())
        for attempt in range(STATE_IO_ATTEMPTS):
            try:
                os.replace(tmp, path)
                return True
            except PermissionError:
                if attempt + 1 < STATE_IO_ATTEMPTS:
                    time.sleep(STATE_IO_WAIT_S * (attempt + 1))
        return False
    except OSError:
        return False
    finally:
        try:
            if os.path.exists(tmp):
                os.remove(tmp)
        except OSError:
            pass


def _has_token(raw: Optional[dict]) -> bool:
    return isinstance(raw, dict) and isinstance(raw.get("token"), str) and bool(raw.get("token"))


def state_lock(folder: Optional[str]) -> threading.RLock:
    """One lock per state folder for every copy of the plugin in this
    OrcaSlicer: each copy is its own module with its own globals, so the lock
    lives on a module they all reach (sys.modules). Held from reading the file
    to replacing it, so one copy never writes between another's read and
    write. Separate OrcaSlicer processes on one data folder are not covered
    (OrcaSlicer doesn't coordinate those either)."""
    import sys
    import types

    shared = sys.modules.get("_spoolroom_state_locks")
    if shared is None:
        shared = sys.modules.setdefault("_spoolroom_state_locks", types.ModuleType("_spoolroom_state_locks"))
    locks = shared.__dict__.setdefault("locks", {})
    return locks.setdefault(os.path.normcase(os.path.normpath(folder or "")), threading.RLock())


STALE_TMP_S = 60


def tidy_state_folder(folder: Optional[str]) -> None:
    """Make an older version's file this user's only (POSIX) and remove
    temporary copies a crash left behind (they can hold the key). Only ones
    older than STALE_TMP_S, so a write still under way elsewhere is left be.
    Call with state_lock(folder) held."""
    if not folder or not os.path.isdir(folder):
        return
    path = os.path.join(folder, STATE_FILE)
    try:
        if os.name != "nt" and os.path.exists(path) and os.stat(path).st_mode & 0o077:
            os.chmod(path, 0o600)
    except OSError:
        pass
    try:
        names = os.listdir(folder)
    except OSError:
        return
    now = time.time()
    for name in names:
        if name.startswith(STATE_FILE + ".") and name.endswith(".tmp"):
            tmp = os.path.join(folder, name)
            try:
                if now - os.path.getmtime(tmp) > STALE_TMP_S:
                    os.remove(tmp)
            except OSError:
                pass


def adopt_renamed_copy(storage: Optional[str], folder: Optional[str]) -> Optional[str]:
    """A local copy installed under another file name keeps its state in
    `folder` (state_folder), not in its own `storage`. When its own folder
    still has a file from before that:
    - `folder` has no file (or one that isn't JSON): move it there ("moved");
    - `folder` has one, connected or not: that one is this computer's word
      (a member who pressed Disconnect left a file with no key), so the copy's
      own file is removed ("removed") and its key never comes back;
    - `folder`'s file can't be read now: leave both, try next start (None).
    Never copies: the key ends up in one place at most."""
    if not storage or not folder:
        return None
    own = os.path.normpath(storage)
    if own == os.path.normpath(folder):
        return None
    own_path = os.path.join(own, STATE_FILE)
    with state_lock(folder):
        _, outcome = read_state_file(own)
        if outcome == "missing":
            return None
        _, shared_outcome = read_state_file(folder)
        try:
            if shared_outcome in ("missing", "corrupt") and outcome == "ok":
                os.makedirs(folder, exist_ok=True)
                os.replace(own_path, os.path.join(folder, STATE_FILE))
                return "moved"
            if shared_outcome == "ok" or outcome == "corrupt":
                os.remove(own_path)
                return "removed"
        except OSError:
            return None
    return None


def adopt_sibling_copy(folder: Optional[str]) -> Optional[str]:
    """When the shared `folder` (plugin_data/spoolroom_any) has no file yet,
    or one that isn't JSON, move in the key an older renamed copy kept in its
    own folder: 0.16.0 and before installed as "spoolroom_any (1).py" kept it
    in plugin_data/spoolroom_any_1_, and an update installed under any other
    name has a folder of its own that is empty.
    - Every such file with a key holds the same key (one copy, or the same
      connection twice): the newest is moved ("moved"); the others are left,
      since their copies may still be installed.
    - They hold different keys: each may be a different workspace's, so none
      is chosen and all are left as they are ("conflict"); this copy asks for
      a code (Controller.pairing_conflict).
    - One of them can't be read now: it may hold another key, so nothing is
      moved until a start where it can be (None).
    Never once the shared file exists, connected or not (a Disconnect stays
    done), and never for a Hub install."""
    if not folder or os.path.basename(os.path.normpath(folder)) != CANONICAL_KEY:
        return None
    parent = os.path.dirname(os.path.normpath(folder))
    if os.path.basename(parent) != PLUGIN_DATA_DIR:
        return None
    with state_lock(folder):
        _, shared_outcome = read_state_file(folder)
        if shared_outcome not in ("missing", "corrupt"):
            return None
        try:
            names = sorted(os.listdir(parent))
        except OSError:
            return None
        found = []
        for name in names:
            if name == CANONICAL_KEY or not name.startswith(CANONICAL_KEY) or name[len(CANONICAL_KEY)] not in "_-.":
                continue
            sibling = os.path.join(parent, name)
            raw, outcome = read_state_file(sibling)
            if outcome == "unreadable":
                return None
            if outcome != "ok" or not _has_token(raw):
                continue
            try:
                mtime = os.path.getmtime(os.path.join(sibling, STATE_FILE))
            except OSError:
                mtime = 0.0
            found.append((mtime, name, raw["token"]))
        if not found:
            return None
        if len({token for _, _, token in found}) > 1:
            return "conflict"
        # The same key in each: the newest file carries the freshest picks.
        chosen = os.path.join(parent, max(found)[1])
        try:
            os.makedirs(folder, exist_ok=True)
            os.replace(os.path.join(chosen, STATE_FILE), os.path.join(folder, STATE_FILE))
        except OSError:
            return None
        return "moved"


def _text_or_none(value: Any) -> Optional[str]:
    return value if isinstance(value, str) and value else None


@dataclass
class PluginState:
    token: Optional[str] = None
    label: Optional[str] = None
    expires_at: Optional[str] = None
    # Which spool feeds each filament slot, per printer preset:
    # {"Bambu Lab X1C 0.4 nozzle": {"1": 12, "2": 40}}
    slots: dict = field(default_factory=dict)
    # Which Spoolroom printer each OrcaSlicer printer preset is:
    # {"Bambu Lab X1C 0.4 nozzle": 7}
    printers: dict = field(default_factory=dict)
    # What the member last set in each physical slot with "Set loaded
    # filament", per printer preset: {"Snapmaker U1 0.4": {"T0": 12}}. Two
    # slots on one filament preset keep their own rolls.
    loadout_picks: dict = field(default_factory=dict)
    # How the file read (read_state_file); never saved. While "unreadable"
    # nothing is written over it.
    outcome: str = field(default="missing", compare=False, repr=False)

    @classmethod
    def from_raw(cls, raw: Optional[dict], outcome: str = "ok") -> "PluginState":
        raw = raw if isinstance(raw, dict) else {}
        return cls(
            token=_text_or_none(raw.get("token")),
            label=_text_or_none(raw.get("label")),
            expires_at=_text_or_none(raw.get("expiresAt")),
            slots=raw.get("slots") if isinstance(raw.get("slots"), dict) else {},
            printers=raw.get("printers") if isinstance(raw.get("printers"), dict) else {},
            loadout_picks=raw.get("loadoutPicks") if isinstance(raw.get("loadoutPicks"), dict) else {},
            outcome=outcome,
        )

    @classmethod
    def load(cls, folder: Optional[str]) -> "PluginState":
        raw, outcome = read_state_file(folder)
        return cls.from_raw(raw, outcome)

    def to_raw(self) -> dict:
        # The same keys as every version before: an older plugin installed
        # over this one reads the same file and stays connected.
        return {
            "token": self.token,
            "label": self.label,
            "expiresAt": self.expires_at,
            "slots": self.slots,
            "printers": self.printers,
            "loadoutPicks": self.loadout_picks,
        }

    def save(self, folder: Optional[str]) -> bool:
        """True when written. Never over a file that couldn't be read."""
        if not folder or self.outcome == "unreadable":
            return False
        if write_state_file(folder, self.to_raw()):
            self.outcome = "ok"
            return True
        return False


# ---------------------------------------------------------------------------
# The controller: state the page shows, independent of OrcaSlicer's UI
# ---------------------------------------------------------------------------


class Controller:
    """Holds what the tab shows. Network and file work runs on worker threads;
    the page asks for a snapshot (poll) and gets the latest. Every public
    method is safe from any thread."""

    def __init__(
        self,
        folder: Optional[str],
        client: Optional[SpoolroomClient] = None,
        plan_timer: Optional[Callable] = None,
    ):
        self._lock = threading.Lock()
        # `folder` is OrcaSlicer's storage folder for this copy; the state
        # lives in state_folder(folder), shared by every local copy.
        self.storage = folder
        self.folder = state_folder(folder)
        self.renamed_copy = bool(
            folder and self.folder and os.path.normpath(folder) != os.path.normpath(self.folder)
        )
        # Every copy of the plugin in this OrcaSlicer takes this one around a
        # read of the file and the write after it (state_lock).
        self._file_lock = state_lock(self.folder)
        adopt_renamed_copy(folder, self.folder)
        # Older renamed copies kept different keys and none was taken: the
        # Connect screen says why it asks for a code (adopt_sibling_copy).
        self.pairing_conflict = adopt_sibling_copy(self.folder) == "conflict"
        with self._file_lock:
            tidy_state_folder(self.folder)
            self.state = PluginState.load(self.folder)
        self.client = client or SpoolroomClient()
        # The key as last read from or written to the file. When the file's
        # differs, another copy connected or disconnected since: its word wins
        # (_sync_credential), so one copy never writes back a key another
        # copy let go.
        self._disk_token = self.state.token
        # True while what is remembered couldn't be written to this computer.
        self.save_failed = False
        # Replaced whole, never changed in place: _shelf keeps what was worked
        # out from the list it was made for.
        self.spools: list[dict] = []
        self._shelf = Shelf(self.spools)
        self.spools_at: Optional[float] = None
        # How their prices are written (read_currency), read with them.
        self.currency: Optional[dict] = None
        # Reads that can overlap, in the order they started: one that ends
        # after a newer one was kept is dropped (_keep_read).
        self._reads = 0
        self._kept_reads: dict = {}
        # The name the pages know the lists by (_name_lists), and what it names.
        self._lists: tuple = ()
        self._lists_name = ""
        self.usage: list[SlotUsage] = []
        self.slot_info: list[dict] = []  # [{slot, name, color, material}] from the presets
        self.printer: str = ""
        self.message: Optional[str] = None
        self.busy = False
        self.latest: Optional[str] = None
        # Where the check stands against OrcaSlicer's slice: "none" (nothing
        # sliced yet), "slicing" (a slice is running; what is shown is from
        # before it), "reading" (sliced, the file is being read), "current",
        # "cancelled", "failed" or "unreadable". Only "current" is a check of
        # the slice OrcaSlicer holds now.
        self.slice_state = "none"
        self._slice_before = "none"
        # Moves on every slice start and finished export; a file read for an
        # older one is dropped.
        self._slice_seq = 0
        # Sends that started and have not finished: {SendJob.key: started at}.
        # A second Started for an open key is the same job told twice.
        self.jobs: dict = {}
        # What the last send, upload or print start did, in one line.
        self.send_note: Optional[str] = None
        # Print host uploads OrcaSlicer is about to queue, from the slicing
        # pipeline's G-code step: {temporary source file name: (the name the
        # printer will store it under, noted at)}. Taken by the UploadStarted
        # for that same file, and by nothing else.
        self.upload_names: dict = {}
        # Whether the selected process preset runs that step: True, False, or
        # None while OrcaSlicer has not been asked.
        self.file_name_step: Optional[bool] = None
        # "expired" once Spoolroom refused the key (401); cleared on connect.
        self.connection_lost: Optional[str] = None
        # True while the last read of the shelf failed for any other reason:
        # the amounts shown are from `spools_at`, not now.
        self.offline = False
        # Whether that failure was a list that couldn't be read, not a
        # Spoolroom that couldn't be reached. Only means something while offline.
        self.shelf_unreadable = False
        # The filament the dock asked to review: the tab opens Print check
        # with that row in view. `seq` moves on every ask, so asking for the
        # same row twice still brings it back.
        self.focus_slot: Optional[int] = None
        self.focus_seq = 0
        self.sr_printers: list[dict] = []
        self.presets_status: Optional[str] = None
        self.presets_left = 0  # still to make after the last press (make_presets)
        # {slot: {"spoolId": 12, "label": "AMS 1 · Slot 2"}} from the printer,
        # for the current preset, linked printer and slice only: cleared on any
        # change of those (and on disconnect), and a match answered for an
        # older one is dropped (`_generation`, refresh_loadout).
        self.loaded: dict = {}
        # Moves on every preset change, printer link change, new slice and
        # disconnect. A loadout read captures it and keeps its answer only if
        # it has not moved.
        self._generation = 0
        # "Set loaded filament": the linked printer's slots while the confirm
        # step is open (None when closed), the member's row choices
        # {slotOrTool: spool_id or None for "Keep as is"}, and the last result.
        self.loadout_view: Optional[dict] = None
        self.loadout_rows: dict = {}
        # {slotOrTool: PREFILL_SOURCES key} for rows still as prefilled.
        self.loadout_sources: dict = {}
        self.loadout_status: Optional[str] = None
        self.loadout_busy = False
        # The linked printer's slots as Spoolroom has them now (GET .../loaded:
        # what each holds, its matching mode), read on refresh and on a link
        # change; None until read or when not linked. Orders the pickers
        # ("in <printer>" first) and says what a print will update.
        self.printer_view: Optional[dict] = None
        # The plan: the sliced file's name (None until a slice is read: no
        # plan before that), what was last sent and accepted, and the one
        # quiet line shown while a send failed. `plan_timer` makes the
        # debounce timer (threading.Timer inside OrcaSlicer); without one,
        # nothing is sent on its own (sync_plan still sends when called).
        self.slice_file: Optional[str] = None
        self.plan_status: Optional[str] = None
        # What Spoolroom last accepted, in words ("Sent to Spoolroom: …").
        self.plan_sent: Optional[str] = None
        # The filaments (1-based) whose roll the member chose for THIS job:
        # picked, or a suggestion accepted, since the sliced file or its
        # filament presets last changed. A pick remembered from an earlier
        # slice is not in it until the member confirms it ("remembered").
        self.explicit: set = set()
        self._plan_timer_factory = plan_timer
        self._plan_timer = None
        self._plan_last: Optional[tuple] = None

    # --- connecting -------------------------------------------------------

    def connect(self, code: str) -> None:
        with self._lock:
            # A code works once, so a second Enter would be refused over the
            # connection the first one made. The form is only there without a
            # connection: with one, the page hasn't heard that it worked.
            if self.busy or self.state.token:
                return
            self.busy = True
            self.message = None
        try:
            answer = self.client.pair(code.strip(), computer_name())
            token = _text_or_none(answer.get("token")) if isinstance(answer, dict) else None
            if not token:
                raise SpoolroomError("Spoolroom didn't send a key. Make a new code and try again.", "no_token")
            with self._lock:
                # An expired connection leaves its shelf behind, and this key
                # may be another workspace's.
                self._drop_session()
                self.state.token = token
                self.state.label = _text_or_none(answer.get("label"))
                self.state.expires_at = _text_or_none(answer.get("expiresAt"))
                self._save(credential=True)
        except SpoolroomError as err:
            with self._lock:
                self.message = str(err)
            return
        finally:
            # Not held through the shelf read: a disconnect meanwhile leaves
            # that read behind, and the next code must not wait for it.
            with self._lock:
                self.busy = False
        self.refresh_spools()
        with self._lock:
            if self.save_failed and self.state.token == token:
                self.message = SAVE_FAILED_MESSAGE

    def _invalidate(self) -> None:
        """What the printer has loaded no longer applies: forget it until a
        fresh match, and drop any match still in flight. Lock held."""
        self._generation += 1
        self.loaded = {}

    def _close_loadout(self) -> None:
        """Close "Set loaded filament": it was for another printer. Lock held."""
        self.loadout_view = None
        self.loadout_rows = {}
        self.loadout_sources = {}
        self.loadout_status = None

    def _drop_session(self) -> None:
        """Everything read with a key that is no longer this computer's.
        Lock held."""
        self._plan_last = None
        self.plan_status = None
        self.plan_sent = None
        self.explicit = set()
        self._invalidate()
        self._close_loadout()
        self.upload_names = {}
        self.spools = []
        self.spools_at = None
        self.currency = None
        self.presets_left = 0
        self.offline = False
        self.connection_lost = None
        self.focus_slot = None
        self.printer_view = None

    def forget(self) -> None:
        self._cancel_plan_timer()
        with self._lock:
            self._drop_session()
            self.state.token = None
            self.state.label = None
            self.state.expires_at = None
            self.message = DISCONNECTED_MESSAGE if self._save(credential=True) or not self.folder else FORGET_FAILED_MESSAGE

    # --- remembering ------------------------------------------------------

    def _reload(self) -> bool:
        """Read the file again after it couldn't be read. Lock held. False
        while it still can't."""
        raw, outcome = read_state_file(self.folder)
        if outcome == "unreadable":
            return False
        self.state = PluginState.from_raw(raw, outcome)
        self._disk_token = self.state.token
        return True

    def _sync_credential(self) -> None:
        """Take the key from the file when another copy changed it since this
        one last read or wrote it: connected (a new key), disconnected, or
        refused (none). A file that can't be read or isn't JSON changes
        nothing. Lock held."""
        if self.state.outcome == "unreadable":
            self._reload()
            return
        if not self.folder:
            return
        with self._file_lock:
            raw, outcome = read_state_file(self.folder)
        if outcome in ("unreadable", "corrupt"):
            return
        disk = PluginState.from_raw(raw, outcome)
        if disk.token == self._disk_token:
            return
        self._disk_token = disk.token
        if disk.token == self.state.token:
            return
        self.state.token = disk.token
        self.state.label = disk.label
        self.state.expires_at = disk.expires_at
        self._drop_session()
        if self._plan_timer is not None:
            try:
                self._plan_timer.cancel()
            except Exception:  # noqa: BLE001 - a timer that already ran is fine
                pass
            self._plan_timer = None
        # Why the other copy let it go (Disconnect, or Spoolroom refused it)
        # isn't in the file: say only what is true here.
        self.message = None if disk.token else ENDED_ELSEWHERE_MESSAGE

    def _save(self, credential: bool = False) -> bool:
        """Write what is remembered. Lock held. `credential` is for the call
        that connects or disconnects on purpose: its key is written as is.
        Any other save first takes up a key another copy changed, so it never
        writes back one that was let go."""
        with self._file_lock:
            if credential:
                if self.state.outcome == "unreadable" and not self._reload_keeping_credential():
                    self.state.outcome = "missing"  # the member's choice wins over a file nobody can read
            else:
                self._sync_credential()
            ok = self.state.save(self.folder)
            if ok:
                self._disk_token = self.state.token
        self.save_failed = bool(self.folder) and not ok
        return ok

    def _reload_keeping_credential(self) -> bool:
        """Before connecting or disconnecting over a file that couldn't be
        read: read it once more, keeping its picks but this call's key."""
        token, label, expires_at = self.state.token, self.state.label, self.state.expires_at
        if not self._reload():
            return False
        self.state.token, self.state.label, self.state.expires_at = token, label, expires_at
        return True

    def resume(self) -> None:
        """When the tab opens: take up what the file says now (another copy
        may have connected or disconnected), then read the shelf once if
        connected."""
        with self._lock:
            self._sync_credential()
            go = bool(self.state.token) and self.spools_at is None
        if go:
            self.refresh_spools()

    # --- reading ----------------------------------------------------------

    def shelf(self) -> Shelf:
        """What is worked out from the spools held now. Lock held."""
        if self._shelf.spools is not self.spools:
            self._shelf = Shelf(self.spools)
        return self._shelf

    def _start_read(self) -> int:
        """This read's place in the order reads started. Lock held."""
        self._reads += 1
        return self._reads

    def _is_newest(self, what: str, read: int) -> bool:
        """False when a read of `what` that started later was kept. Lock held."""
        return read >= self._kept_reads.get(what, 0)

    def _keep_read(self, what: str, read: int) -> bool:
        """Whether to keep this read's answer, noting it when so. Lock held."""
        if not self._is_newest(what, read):
            return False
        self._kept_reads[what] = read
        return True

    def _new_shelf(self, spools: list[dict]) -> Shelf:
        """A Shelf for a list just read, ready for the next snapshot; the one
        held when nothing on it changed. Not on the UI thread."""
        with self._lock:
            held = self.shelf()
            info, in_printer = list(self.slot_info), self._in_printer()
        if held.spools == spools:
            return held
        try:
            shelf = Shelf(spools)
            shelf.prepare(info, in_printer)
        except Exception:  # noqa: BLE001 - a row the pages could not be drawn from
            raise SpoolroomError(SPOOL_UNREADABLE_MESSAGE, "bad_answer") from None
        return shelf

    def refresh_spools(self) -> None:
        with self._lock:
            self._sync_credential()
            token = self.state.token
        if not token:
            return
        latest = self.client.latest_version()
        with self._lock:
            self.latest = latest or self.latest
        with self._lock:
            read = self._start_read()
        try:
            printers = self.client.printers(token)
            with self._lock:
                if self._keep_read("printers", read):
                    self.sr_printers = printers
        except SpoolroomError:
            pass
        self.refresh_printer_view()
        with self._lock:
            read = self._start_read()
        try:
            rows, currency = self.client.spools(token)
            shelf = self._new_shelf([s for s in rows if in_use(s)])
            with self._lock:
                if self.state.token != token:
                    return  # disconnected, or another connection, while it was read
                if not self._keep_read("spools", read):
                    return  # a read that started later is what is held
                self._shelf, self.spools = shelf, shelf.spools
                self.spools_at = time.time()
                self.currency = currency
                self.offline = False
                self.message = None
                if (self.presets_status or "").endswith(SHELF_UNREAD_MESSAGE):
                    self.presets_status = None  # loaded now: the next press works
        except SpoolroomError as err:
            with self._lock:
                if err.status == 401:
                    # Expired, revoked or the account is gone: start over,
                    # unless another copy connected again meanwhile (then
                    # its new key is this computer's).
                    with self._file_lock:  # no other copy writes between this check and the clear
                        self._sync_credential()
                        if self.state.token == token:
                            self.state.token = None
                            self._save(credential=True)
                            self.connection_lost = "expired"
                            self.offline = False  # it answered
                            # Both pages say so from `connection`.
                            self.message = None
                elif self.state.token == token and self._is_newest("spools", read):
                    self.offline = True
                    self.shelf_unreadable = err.code in SPOOLS_UNREADABLE_CODES
                    self.message = str(err)

    def take_slice(self, path: str, seq: Optional[int] = None) -> list[SlotVerdict]:
        """Read the sliced file just exported and recompute the check. `seq`
        is the slice it was exported for (handle_event): a read that finishes
        after a newer slice started is dropped."""
        try:
            usage = read_sliced_file(path)
        except PermissionError:
            with self._lock:
                if seq is None or seq == self._slice_seq:
                    self.usage = []
                    self.slice_state = "unreadable"
                    self.message = (
                        "OrcaSlicer didn't let Spoolroom read the sliced file. Allow it when asked, "
                        "then slice again."
                    )
            return []
        except (OSError, zipfile.BadZipFile):
            usage = []
        with self._lock:
            if seq is not None and seq != self._slice_seq:
                return []
            self.usage = usage
            self.slice_state = "current" if usage else "unreadable"
            self.send_note = None
            name = sliced_file_name(path) if usage else None
            if self.slice_file is not None and name != self.slice_file:
                # Another file: another job, so the picks made for the last
                # one are remembered, not explicit, until confirmed. (Picks
                # made before the first slice are for it.)
                self.explicit = set()
            self.slice_file = name
            self._invalidate()
        # What the printer holds may have changed since (the last print's
        # plan sets it): read again for the pickers and the promise line.
        self.refresh_printer_view()
        self.refresh_loadout()
        # A new slice (a new file, or the same one again): the plan follows.
        self.schedule_plan()
        return self.verdicts()

    def spoolroom_printer(self) -> Optional[int]:
        """The Spoolroom printer this OrcaSlicer printer preset is: the
        member's choice, else the only printer there is. None otherwise."""
        chosen = self.state.printers.get(self.printer or "default")
        ids = {int(p["id"]) for p in self.sr_printers if "id" in p}
        if chosen is not None and (not ids or int(chosen) in ids):
            return int(chosen)
        if len(ids) == 1:
            return next(iter(ids))
        return None

    def set_spoolroom_printer(self, printer_id: Optional[int]) -> None:
        with self._lock:
            key = self.printer or "default"
            if printer_id is None:
                self.state.printers.pop(key, None)
            else:
                self.state.printers[key] = int(printer_id)
            self._invalidate()
            # The confirm step was for the other printer.
            self._close_loadout()
            self.printer_view = None
            self._save()
        self.refresh_printer_view()
        self.refresh_loadout()

    def refresh_printer_view(self) -> None:
        """Read the linked printer's slots (GET .../loaded). A failure keeps
        what was read before: the pickers lose only their "in <printer>"
        group, and nothing is written."""
        with self._lock:
            token = self.state.token
            printer_id = self.spoolroom_printer()
        if not token or printer_id is None:
            with self._lock:
                self.printer_view = None
            return
        with self._lock:
            read = self._start_read()
        try:
            view = self.client.loaded_filament(token, printer_id)
        except SpoolroomError:
            return
        with self._lock:
            if (
                self.spoolroom_printer() == printer_id
                and view.get("printerId", printer_id) == printer_id
                and self._keep_read("printer", read)
            ):
                self.printer_view = view

    def _in_printer(self) -> dict:
        """{spool id: slot label} for the linked printer's loaded spools.
        Lock held."""
        view = self.printer_view or {}
        if view.get("printerId") not in (None, self.spoolroom_printer()):
            return {}
        out = {}
        for slot in view.get("slots") or []:
            if isinstance(slot, dict) and slot.get("spoolId") is not None:
                out[int(slot["spoolId"])] = slot.get("label") or slot.get("slotOrTool")
        return out

    def refresh_loadout(self) -> None:
        """Ask Spoolroom which loaded spool feeds each filament of the slice
        (the watcher's slots, the same match the app's Log print uses).
        The answer is kept only for the preset, printer link and slice it was
        asked for: if any of them changed meanwhile it is dropped. A failed or
        empty match leaves nothing loaded, so no slot says "loaded in"."""
        with self._lock:
            generation = self._generation
            token = self.state.token
            printer_id = self.spoolroom_printer()
            usage = list(self.usage)
            info = {int(i.get("slot", 0)): i for i in self.slot_info}
        if not token or printer_id is None or not usage:
            with self._lock:
                if self._generation == generation:
                    self.loaded = {}
            return
        filaments = []
        for u in usage:
            i = info.get(u.slot, {})
            f: dict = {"grams": max(0.0, float(u.grams))}
            if i.get("material"):
                f["type"] = str(i["material"])[:40]
            color = _hex_rgb(i.get("color"))
            if color:
                f["color"] = "#%02X%02X%02X" % color
            filaments.append(f)
        try:
            rows = self.client.match_loadout(token, printer_id, filaments)
        except SpoolroomError:
            rows = []
        loaded = {}
        for u, row in zip(usage, rows):
            ids = row.get("suggestedSpoolIds") or []
            if row.get("loadedSlot") and ids:
                loaded[u.slot] = {"spoolId": int(ids[0]), "label": row.get("loadedSlotLabel") or row["loadedSlot"]}
        with self._lock:
            current = self._generation == generation
            if current:
                self.loaded = loaded
        # What the printer has loaded may have changed a filament's spool.
        if current:
            self.schedule_plan()

    # --- The plan -----------------------------------------------------------

    def plan_request(self, sent: bool = False, file_name: Optional[str] = None) -> Optional[tuple]:
        """(printer id, body) for the plan as the tab stands now, or None: no
        key, no linked printer, or no current slice (no file name: picks are
        still remembered here and sent once a slice exists; a slice that is
        running, cancelled or failed is not the one being printed).
        `file_name` is the name the printer has the file under, when a send
        gave one (send_job); else the plan goes under the sliced file's own
        name."""
        with self._lock:
            token = self.state.token
            printer_id = self.spoolroom_printer()
            if not token or printer_id is None or not self.usage or not self.slice_file:
                return None
            if self.slice_state != "current":
                return None
            assignments = self.assignments()
            filaments = plan_filaments(
                self.usage, self.slot_info, assignments, self._sources(assignments)
            )
            if not filaments:
                return None
            body = {"sourceFilename": file_name or self.slice_file, "sent": bool(sent), "filaments": filaments}
            return printer_id, body

    def _cancel_plan_timer(self) -> None:
        with self._lock:
            timer, self._plan_timer = self._plan_timer, None
        if timer is not None:
            try:
                timer.cancel()
            except Exception:  # noqa: BLE001 - a timer that already ran is fine
                pass

    def schedule_plan(self) -> None:
        """Send the plan once the member stops changing things for
        PLAN_DEBOUNCE_S. Never blocks: the send runs on the timer's thread."""
        if self._plan_timer_factory is None:
            return
        self._cancel_plan_timer()
        timer = self._plan_timer_factory(PLAN_DEBOUNCE_S, self.sync_plan)
        try:
            timer.daemon = True
        except Exception:  # noqa: BLE001 - a stand-in timer may not have it
            pass
        with self._lock:
            self._plan_timer = timer
        timer.start()

    def sync_plan(self, sent: bool = False, file_name: Optional[str] = None) -> bool:
        """Send the plan when it differs from what Spoolroom last accepted
        (Send and Upload pass `sent`, and the name the file goes to the
        printer under when OrcaSlicer gives one). A failure keeps everything
        local and shows one quiet line; the next change or slice sends again.
        True when Spoolroom has the plan as it stands."""
        # The printer's name for the file goes on this request only: the
        # sliced file keeps its own name, which is what tells one job from
        # the next slice (take_slice).
        request = self.plan_request(sent, sliced_file_name(file_name) if file_name else None)
        if request is None:
            return False
        printer_id, body = request
        key = (printer_id, json.dumps(body, sort_keys=True))
        with self._lock:
            token = self.state.token
            # A send is always pushed, even unchanged: each push is a new
            # revision in Spoolroom, and the latest one SENT before a print
            # starts is the one that print is charged from.
            if key == self._plan_last and not sent:
                return True
        try:
            self.client.put_plan(token, printer_id, body)
        except SpoolroomError:
            with self._lock:
                self.plan_status = PLAN_RETRY_NOTE
            return False
        with self._lock:
            self._plan_last = key
            self.plan_status = None
            self.plan_sent = plan_sent_line(body["filaments"], self.spools)
        return True

    # --- Set loaded filament --------------------------------------------------

    def picks(self) -> dict:
        """The member's own per-filament picks for this printer preset; not
        the loaded spools or the color guesses."""
        with self._lock:
            return dict(self.state.slots.get(self.printer or "default", {}))

    def open_loadout(self) -> None:
        """Read the linked printer's physical slots and open the confirm step,
        each row prefilled from what is known, with where it came from
        (prefill_rows). Writes nothing."""
        with self._lock:
            generation = self._generation
            token = self.state.token
            printer_id = self.spoolroom_printer()
            self.loadout_status = None
            self.loadout_busy = True
            read = self._start_read()
        try:
            if not token or printer_id is None:
                with self._lock:
                    self.loadout_status = "Link a Spoolroom printer first."
                return
            try:
                view = self.client.loaded_filament(token, printer_id)
            except SpoolroomError as err:
                with self._lock:
                    self.loadout_status = str(err)
                return
            slots = [s for s in view.get("slots") or [] if isinstance(s, dict) and s.get("slotOrTool")]
            with self._lock:
                remembered = dict(self.state.loadout_picks.get(self.printer or "default", {}))
                spools = list(self.spools)
            prefill = prefill_rows(
                slots, self.picks(), spools, str(view.get("matchingMode") or "color"), remembered
            )
            with self._lock:
                if self._generation != generation:
                    return  # the preset or printer changed while it was read
                self.loadout_view = {**view, "slots": slots}
                if self._keep_read("printer", read):
                    self.printer_view = {**view, "slots": slots}
                self.loadout_rows = {
                    str(s["slotOrTool"]): (prefill.get(str(s["slotOrTool"])) or {}).get("spoolId")
                    for s in slots
                }
                self.loadout_sources = {
                    name: row["source"] for name, row in prefill.items() if row.get("spoolId")
                }
        finally:
            with self._lock:
                self.loadout_busy = False

    def pick_loadout(self, slot_or_tool: str, spool_id: Optional[int]) -> None:
        with self._lock:
            if self.loadout_view is not None and slot_or_tool in self.loadout_rows:
                self.loadout_rows[slot_or_tool] = int(spool_id) if spool_id else None
                # The member's own choice now, not a prefill.
                self.loadout_sources.pop(slot_or_tool, None)

    def cancel_loadout(self) -> None:
        with self._lock:
            self.loadout_view = None
            self.loadout_rows = {}
            self.loadout_sources = {}
            self.loadout_status = None

    def save_loadout(self) -> None:
        """Send the rows the member set ("Set loaded filament"). Never called
        after a slice on its own."""
        with self._lock:
            token = self.state.token
            view = self.loadout_view
            rows = dict(self.loadout_rows)
            if not token or view is None:
                return
            changes = loadout_changes(view.get("slots") or [], rows)
            if not changes:
                self.loadout_status = "Nothing to change: every slot already holds what you chose."
                return
            self.loadout_busy = True
            self.loadout_status = None
        name = view.get("printerName") or "The printer"
        try:
            answer = self.client.set_loaded_filament(token, int(view["printerId"]), changes)
            with self._lock:
                self.loadout_view = None
                self.loadout_rows = {}
                self.loadout_sources = {}
                self.loadout_status = f"{name}'s loaded filament is updated."
                # Remembered per printer preset and slot, for the next time.
                mine = self.state.loadout_picks.setdefault(self.printer or "default", {})
                for change in changes:
                    mine[str(change["slotOrTool"])] = int(change["spoolId"])
                self._save()
                if isinstance(answer, dict) and answer.get("slots"):
                    # Any read under way began before this was saved.
                    self._keep_read("printer", self._start_read())
                    self.printer_view = answer
        except SpoolroomError as err:
            with self._lock:
                self.loadout_status = str(err)
            return
        finally:
            with self._lock:
                self.loadout_busy = False
        # The shelf, and what the slice's filaments take from the printer now.
        self.refresh_spools()
        self.refresh_loadout()

    def set_presets(self, printer: str, slot_info: list[dict]) -> bool:
        """The printer preset and its filament presets, read on every poll.
        True when they changed: what was loaded, and the "Set loaded
        filament" step, were for the old ones and are cleared (the caller
        asks for a fresh match)."""
        with self._lock:
            printer = printer or ""
            if printer == self.printer and slot_info == self.slot_info:
                return False
            self.printer = printer
            self.slot_info = slot_info
            self._invalidate()
            self._close_loadout()
            # Other filaments, or another printer: a new job, so no pick is
            # explicit for it yet.
            self.explicit = set()
            return True

    def assign(self, slot: int, spool_id: Optional[int]) -> None:
        """The member picked a roll for this filament (in the tab or the
        panel, or accepted a suggestion with "Use it"): their explicit choice
        for this job. None clears it back to Auto."""
        with self._lock:
            per_printer = self.state.slots.setdefault(self.printer or "default", {})
            if spool_id is None:
                per_printer.pop(str(slot), None)
                self.explicit.discard(int(slot))
            else:
                per_printer[str(slot)] = int(spool_id)
                self.explicit.add(int(slot))
            self._save()
        # The member's pick: Spoolroom's Queue shows it a moment later.
        self.schedule_plan()

    def review(self, slot: Optional[int]) -> None:
        """The dock's "Review filament 3": the tab shows Print check with
        that row in view (OrcaSlicer has no call to switch tabs, so the row
        is waiting, marked, when the member opens the tab). None clears it."""
        with self._lock:
            self.focus_slot = int(slot) if slot is not None else None
            self.focus_seq += 1

    def _acceptable(self) -> dict:
        """The suggestions "Use N suggested spools" would take. Lock held."""
        assignments, suggested = self.assignments(), self._used_suggestions()
        spools = self.shelf().held([*assignments.values(), *suggested.values()])
        by_family = self._slots_by("family")
        return acceptable_suggestions(self.usage, assignments, suggested, spools, self._materials(), by_family)

    def _used_suggestions(self) -> dict:
        """Suggestions for the filaments this slice uses. Lock held."""
        used = {u.slot for u in self.usage}
        return {slot: sid for slot, sid in self.suggestions().items() if slot in used}

    def accept_suggestions(self) -> dict:
        """"Use N suggested spools": take, as the member's choices for this
        print, exactly the suggestions acceptable_suggestions allows, worked
        out here and not taken from the page. Returns what was taken."""
        with self._lock:
            picks = self._acceptable()
            per_printer = self.state.slots.setdefault(self.printer or "default", {})
            for slot, sid in picks.items():
                per_printer[str(slot)] = int(sid)
                self.explicit.add(int(slot))
            if picks:
                self._save()
        if picks:
            self.schedule_plan()
        return picks

    def confirm_picks(self) -> None:
        """"Use for this print": every pick remembered from an earlier slice
        becomes the member's explicit choice for this job."""
        with self._lock:
            for key in self.state.slots.get(self.printer or "default", {}):
                if str(key).isdigit():
                    self.explicit.add(int(key))
        self.schedule_plan()

    def assignments(self) -> dict:
        """The member's choices for this printer preset; then, as "Auto",
        what the Spoolroom printer has loaded for that filament. Never a
        color guess: that is only offered (suggestions)."""
        chosen = dict(self.state.slots.get(self.printer or "default", {}))
        for slot, hit in self.loaded.items():
            chosen.setdefault(str(slot), hit["spoolId"])
        return chosen

    def _color_says(self) -> dict:
        """{slot: Suggestion} for filaments with no spool. Lock held."""
        chosen = self.assignments()
        slots = {int(info.get("slot", 0)): info for info in self.slot_info}
        return {
            slot: self.shelf().suggest(info.get("color"), info.get("material"))
            for slot, info in slots.items() if str(slot) not in chosen
        }

    def _slots_by(self, basis: str) -> set:
        """The filaments whose Suggestion rests on `basis`. Lock held."""
        return {slot for slot, said in self._color_says().items() if said.basis == basis}

    def suggestions(self) -> dict:
        """{slot: spool id} for filaments with no spool: the roll the color and
        material suggest (suggest_spool), offered for the member to accept.
        Lock held."""
        return {slot: said.spool_id for slot, said in self._color_says().items() if said.spool_id is not None}

    def source(self, slot: int, spool_id: Optional[int]) -> Optional[str]:
        """Where a slot's spool came from: "chosen" (the member picked it for
        this job), "remembered" (picked for an earlier slice, not confirmed
        for this one), "loaded" or "guess"."""
        if spool_id is None:
            return None
        if str(slot) in self.state.slots.get(self.printer or "default", {}):
            return "chosen" if slot in self.explicit else "remembered"
        hit = self.loaded.get(slot)
        if hit and hit["spoolId"] == spool_id:
            return "loaded"
        return "guess"

    def _materials(self) -> dict:
        """Each slot's material, from its filament preset."""
        return {int(i.get("slot", 0)): i.get("material") for i in self.slot_info}

    def note_upload(self, gcode_path: Any, host: Any, output_name: Any, now: Optional[float] = None) -> bool:
        """The slicing pipeline's G-code step ran (psGCodePostProcess): keep
        the name a print host upload will have on the printer, under the
        temporary file OrcaSlicer uploads from, which is the file its
        UploadStarted names. Nothing is read from the file. A local export
        (host "File") is not an upload and keeps nothing. True when kept."""
        now = time.time() if now is None else now
        host = str(host or "").strip()
        source = sliced_file_name(gcode_path)
        name = sliced_file_name(output_name)
        if not host or host == LOCAL_EXPORT_HOST or not source or not name:
            return False
        with self._lock:
            for key in [k for k, (_, at) in self.upload_names.items() if now - at > JOB_FORGET_S]:
                del self.upload_names[key]
            while len(self.upload_names) >= UPLOAD_NAMES_MAX:
                del self.upload_names[next(iter(self.upload_names))]
            self.upload_names[source] = (name, now)
        return True

    def set_file_name_step(self, on: Optional[bool]) -> None:
        with self._lock:
            self.file_name_step = on

    def handle_event(
        self,
        event: str,
        name: Any = "",
        code: str = "Ok",
        msg: Any = "",
        device_id: Any = "",
        job_id: Any = "",
        source: Any = "",
        now: Optional[float] = None,
    ) -> list[tuple]:
        """One OrcaSlicer lifecycle event, with the fields its source sets
        (the table above send_job). Changes what the check stands on here,
        never blocking, and returns what the caller runs off this thread:
        ("read_slice", path, seq), ("warn", line), ("push_plan", file name).
        The glue passes the event's own name ("GCodeExportFinished") and
        code ("Ok" | "Warn" | "Error")."""
        now = time.time() if now is None else now
        msg = str(msg or "")
        if event == "SliceStarted":
            # Fired at the start of every Print::process, even one that finds
            # nothing to redo: until an export finishes, or the job completes
            # without one, what is shown is from before it.
            with self._lock:
                if self.slice_state != "slicing":
                    self._slice_before = self.slice_state
                self.slice_state = "slicing"
                self._slice_seq += 1
            return []
        if event == "GCodeExportFinished":
            with self._lock:
                self._slice_seq += 1
                seq = self._slice_seq
                if code == "Ok" and msg:
                    self.slice_state = "reading"
                    return [("read_slice", msg, seq)]
                # An Error carries "<path>\n<reason>": the export failed or
                # was cancelled, and nothing was sliced to check.
                self.usage = []
                self.slice_state = "failed"
                self._invalidate()
            return []
        if event == "SlicingJobComplete":
            with self._lock:
                if self.slice_state != "slicing":
                    # An export finished since the slice started: the slice
                    # stands (a failed upload keeps a complete slice valid).
                    return []
                if code == "Ok":
                    # Nothing was exported again: the earlier slice stands.
                    self.slice_state = self._slice_before
                else:
                    self.usage = []
                    self.slice_state = "cancelled" if code == "Warn" else "failed"
                    self._invalidate()
            return []
        job = send_job(event, name, device_id, job_id, source)
        if job is None:
            return []
        if event in SEND_FINISHED:
            with self._lock:
                if job.route == "upload":
                    self.upload_names.pop(job.key[1], None)
                opened = self.jobs.pop(job.key, None)
                if opened is not None and code != "Ok":
                    self.send_note = SEND_CANCELLED if code == "Warn" else SEND_FAILED
            return []
        with self._lock:
            for key in [k for k, at in self.jobs.items() if now - at > JOB_FORGET_S]:
                del self.jobs[key]
            if job.key in self.jobs:
                # The same job told twice: one warning, one plan.
                return []
            self.jobs[job.key] = now
            file_name = job.file_name
            if job.route == "upload":
                # Only the name kept for this very file: an upload whose step
                # did not run (the step is off, or a .gcode.3mf upload) stays
                # without one, whatever an earlier upload was called.
                noted = self.upload_names.pop(job.key[1], None)
                file_name = noted[0] if noted else None
            if self.slice_state != "current" or not self.usage:
                # Nothing checked for what is being sent: no warning made up
                # from an earlier slice, and no plan sent under its name.
                self.send_note = SEND_UNCHECKED if self.state.token else None
                return []
            line = presend_line(self._check())
            self.send_note = (
                SEND_NAMED_UPLOAD.format(name=file_name)
                if job.route == "upload" and file_name
                else SEND_NOTES[job.route]
            )
        actions: list[tuple] = [("warn", line)] if line else []
        actions.append(("push_plan", file_name))
        return actions

    def _sources(self, assignments: dict) -> dict:
        """{slot: "chosen" | "loaded" | "guess"} for the slice's slots. Called
        with the lock held."""
        out = {}
        for use in self.usage:
            raw = assignments.get(str(use.slot))
            out[use.slot] = self.source(use.slot, int(raw) if raw not in (None, "") else None)
        return out

    def _shelf_read(self) -> bool:
        """Whether the shelf was read whole at least once. Lock held."""
        return bool(self.spools) or self.spools_at is not None

    def spools_for_presets(self) -> list[dict]:
        """The spools to make presets for. An error unless a whole shelf, read
        with the key this computer has now (or had until Spoolroom refused
        it), is held: a filament missing from anything less would have its
        preset removed as no longer on the shelf."""
        with self._lock:
            self._sync_credential()
            if not self._shelf_read():
                raise SpoolroomError(SHELF_UNREAD_MESSAGE, "shelf_unread")
            return self.spools

    def _check(self) -> list[SlotVerdict]:
        """The slice's verdicts, each with where its spool came from. Called
        with the lock held."""
        assignments = self.assignments()
        return check_slots(self.usage, assignments, self.shelf().held(assignments.values()), self._materials(),
                           self._sources(assignments),
                           shelf_read=self._shelf_read())

    def verdicts(self) -> list[SlotVerdict]:
        with self._lock:
            return self._check()

    def _loadout_snapshot(self) -> Optional[dict]:
        """The confirm step as the page draws it; None while closed. Called
        with the lock held."""
        view = self.loadout_view
        if view is None:
            return None
        shelf = self.shelf()
        in_printer = self._in_printer()
        return {
            "printerName": view.get("printerName"),
            "note": loadout_note(view),
            "rows": [
                {
                    "slotOrTool": s["slotOrTool"],
                    "label": s.get("label") or s["slotOrTool"],
                    "now": shelf.title(s.get("spoolId")),
                    "nowUnknown": s.get("spoolId") is not None and s.get("spoolId") not in shelf.by_id,
                    "selected": self.loadout_rows.get(str(s["slotOrTool"])),
                    "source": PREFILL_SOURCES.get(self.loadout_sources.get(str(s["slotOrTool"]), "")),
                    "color": (s.get("reported") or {}).get("colorHex"),
                    "order": shelf.order(
                        (s.get("reported") or {}).get("material"),
                        (s.get("reported") or {}).get("colorHex")
                        if view.get("matchingMode") != "slot"
                        else None,
                        in_printer,
                    ),
                }
                for s in view.get("slots") or []
            ],
        }

    def _printer_slots(self) -> list[dict]:
        """The linked printer's slots as Spoolroom has them now, for the
        closed "Loaded filament" card. Lock held."""
        view = self.printer_view or {}
        if view.get("printerId") not in (None, self.spoolroom_printer()):
            return []
        shelf = self.shelf()
        out = []
        for slot in view.get("slots") or []:
            if not isinstance(slot, dict) or not slot.get("slotOrTool"):
                continue
            sid = slot.get("spoolId")
            out.append({
                "label": slot.get("label") or slot["slotOrTool"],
                "now": shelf.title(sid),
                "nowUnknown": sid is not None and sid not in shelf.by_id,
                "confirmed": bool(slot.get("confirmed")),
            })
        return out

    def _name_lists(self, spools: list[dict], check: dict, loadout: Optional[dict]) -> str:
        """A name for the long lists in this snapshot (the spools, and each
        picker's order), the same for as long as they are. Lock held."""
        lists = [("spools", spools)]
        lists += [(row["slot"], row["order"]) for row in check["rows"]]
        lists += [(row["slotOrTool"], row["order"]) for row in (loadout or {}).get("rows", [])]
        same = len(lists) == len(self._lists) and all(
            key == old_key and held is old for (key, held), (old_key, old) in zip(lists, self._lists)
        )
        if not same:
            self._lists = tuple(lists)
            self._lists_name = str(time.time_ns())
        return self._lists_name

    def page_state(self, data: Any = None) -> dict:
        """The snapshot as a page is sent it, after its message `data`. A page
        names the lists it holds; the same ones are left out, since they are
        most of a large shelf's state and OrcaSlicer passes the whole message
        on its UI thread. The page puts its own back (LISTS_JS)."""
        state = self.snapshot()
        for row in state["slots"]:
            del row["order"]  # the pages read it from check.rows
        if isinstance(data, dict) and data.get("lists") == state["lists"]:
            del state["spools"]
            for row in state["check"]["rows"] + (state["loadout"] or {}).get("rows", []):
                del row["order"]
        return state

    def snapshot(self) -> dict:
        with self._lock:
            chosen = self.state.slots.get(self.printer or "default", {})
            verdicts = self._check()
            info_by_slot = {int(i.get("slot", 0)): i for i in self.slot_info}
            in_printer = self._in_printer()
            suggested = self.suggestions()
            shelf = self.shelf()
            # The spools this check names: the rest of the shelf has no part in it.
            named = shelf.held([*(v.spool_id for v in verdicts), *suggested.values()])
            printer_id = self.spoolroom_printer()
            view = self.printer_view or {}
            printer_name = view.get("printerName") or next(
                (p.get("name") for p in self.sr_printers if p.get("id") == printer_id), None
            )
            connection = "ok" if self.state.token else (self.connection_lost or "none")
            age = (time.time() - self.spools_at) if self.spools_at else None
            check = print_check(
                connection=connection,
                slice_state=self.slice_state,
                verdicts=verdicts,
                spools=named,
                slot_info=info_by_slot,
                suggested=suggested,
                acceptable=self._acceptable(),
                tied=self._slots_by("tied"),
                loaded_labels={slot: hit.get("label") for slot, hit in self.loaded.items()},
                printer_name=printer_name,
                linked=printer_id is not None or not self.sr_printers,
                offline_age_s=(age if age is not None else 0.0) if self.offline else None,
                shelf_unreadable=self.shelf_unreadable,
                detail=self.message,
                shelf_read=self._shelf_read(),
            )
            # A row asked for stays in view until its filament is gone.
            focus = self.focus_slot if any(r["slot"] == self.focus_slot for r in check["rows"]) else None
            orders = {
                v.slot: shelf.order(
                    info_by_slot.get(v.slot, {}).get("material"),
                    info_by_slot.get(v.slot, {}).get("color"),
                    in_printer,
                )
                for v in verdicts
            }
            for row in check["rows"]:
                row["order"] = orders.get(row["slot"], [])
            tools = []
            for slot in (view.get("slots") or []) if view.get("printerId") in (None, printer_id) else []:
                if not isinstance(slot, dict) or not slot.get("slotOrTool"):
                    continue
                held = shelf.by_id.get(slot.get("spoolId"))
                tools.append({
                    "slotOrTool": slot["slotOrTool"],
                    "label": slot.get("label") or slot["slotOrTool"],
                    "spoolId": slot.get("spoolId"),
                    "title": spool_title(held) if held else None,
                    "unknown": slot.get("spoolId") is not None and held is None,
                    "colorHex": spool_color(held) if held else None,
                    "amount": amount_view(held),
                    "netG": _net(held),
                    "low": is_low(held) if held else False,
                    "confirmed": bool(slot.get("confirmed")),
                })
            loadout = self._loadout_snapshot()
            spools = shelf.rows(in_printer)
            presets_possible = shelf.preset_count()
            shelf.turn()
            return {
                "check": check,
                "lists": self._name_lists(spools, check, loadout),
                "connection": connection,
                "focus": {"slot": focus, "seq": self.focus_seq},
                "offline": self.offline,
                "shelfUnreadable": self.offline and self.shelf_unreadable,
                "updatedAgo": ago_words(age),
                "tools": tools,
                "type": "state",
                "connected": bool(self.state.token),
                "label": self.state.label,
                "busy": self.busy,
                "message": self.message,
                "url": BASE_URL,
                "version": PLUGIN_VERSION,
                # This copy was installed under another file name than
                # spoolroom_any.py: it shares the connection with the others,
                # and OrcaSlicer lists it as a second plugin.
                "renamedCopy": self.renamed_copy,
                # Not connected because older copies on this computer hold
                # different connections (maybe different workspaces).
                "pairingConflict": self.pairing_conflict and not self.state.token,
                # The connection or the picks couldn't be written to this
                # computer: OrcaSlicer will ask for a code after a restart.
                "saveFailed": self.save_failed,
                "presetsStatus": self.presets_status,
                "presetsPossible": presets_possible,
                "presetsLeft": self.presets_left,
                "presetsPerRun": PRESETS_PER_RUN,
                "srPrinters": [{"id": p.get("id"), "name": p.get("name")} for p in self.sr_printers],
                "srPrinterId": self.spoolroom_printer(),
                "loadoutStatus": self.loadout_status,
                "planStatus": self.plan_status,
                "planSent": self.plan_sent,
                "sliceState": self.slice_state,
                "sendNote": self.send_note,
                "fileNameStep": {"name": FILE_NAME_STEP, "on": self.file_name_step},
                "loadoutBusy": self.loadout_busy,
                "loadout": loadout,
                "printerSlots": self._printer_slots(),
                "printerName": printer_name,
                "matchingMode": view.get("matchingMode"),
                "inPrinter": {str(k): v for k, v in in_printer.items()},
                "promise": print_promise(printer_name, verdicts, printer_id is not None),
                "shortfalls": shortfall_lines(verdicts, named),
                "currency": self.currency,
                "plateCost": plate_cost(verdicts)[0],
                "plateCostPartial": plate_cost(verdicts)[1] > 0,
                "latest": self.latest,
                "updateAvailable": update_available(self.latest),
                "printer": self.printer,
                "spoolsAt": self.spools_at,
                "spools": spools,
                "banner": dict(zip(("text", "tone"), slice_banner(verdicts))),
                "slots": [
                    {
                        "slot": v.slot,
                        "grams": v.grams,
                        "spoolId": v.spool_id,
                        "guessed": v.source == "guess",
                        "loadedLabel": (self.loaded.get(v.slot) or {}).get("label")
                        if v.source == "loaded"
                        else None,
                        # Chosen by the member here (else "Auto": the
                        # printer's loaded spool, or nothing chosen).
                        "picked": str(v.slot) in chosen,
                        # Picked for this job (explicit), else remembered
                        # from an earlier slice.
                        "explicit": v.source == "chosen",
                        "autoTitle": shelf.title(v.spool_id) if v.source == "loaded" else None,
                        "suggestion": (
                            {"spoolId": suggested[v.slot], "title": shelf.title(suggested[v.slot])}
                            if v.slot in suggested
                            else None
                        ),
                        "order": orders[v.slot],
                        "status": v.status,
                        "text": v.text,
                        "mismatch": v.mismatch,
                        "cost": v.cost,
                        "preset": info_by_slot.get(v.slot, {}).get("name"),
                        "color": info_by_slot.get(v.slot, {}).get("color"),
                    }
                    for v in verdicts
                ],
            }


# ---------------------------------------------------------------------------
# The tab's page
# ---------------------------------------------------------------------------

# The look of both pages is the Spoolroom app's. These are its tokens by value,
# under the app's own names: Midnight, Light and what they share. The app is
# changed first; a test there fails on any that differ. `--mark-*` are the brand mark's own two colors.
MIDNIGHT_TOKENS = r"""
  color-scheme:dark;
  --color-bg:#0a0e17;--color-surface:#141b29;--color-surface-2:#111724;--color-raised:#1a2333;--color-overlay:#202939;
  --color-border:rgba(206,224,255,.09);--color-border-strong:rgba(206,224,255,.18);--color-tint:#ffffff;
  --color-ink:#f2f6fb;--color-ink-secondary:#abb6c9;--color-ink-muted:#929eb3;
  --color-accent:#e14a8b;--color-accent-bright:#f36aad;--color-on-accent:#17070f;
  --color-good:#46ce9c;--color-warn:#f4c05a;--color-danger:#fe695b;--color-sealed:#abb6c9;--color-track:#1a2333;
  --mold-lip:#334155;--mold-ledge:#283347;--mold-cut:#080d16;--mold-gleam:#ffffff30;--mold-shadow:#0005;
  --meter-well:#080b12;--meter-rest:#2b3546;
  --mark-a:#f45999;--mark-b:#fff4de;
"""
LIGHT_TOKENS = r"""
  color-scheme:light;
  --color-bg:#f4f6fa;--color-surface:#ffffff;--color-surface-2:#eff2f7;--color-raised:#ecf0f5;--color-overlay:#e2e7ef;
  --color-border:rgba(16,22,36,.09);--color-border-strong:rgba(16,22,36,.18);--color-tint:#141b29;
  --color-ink:#141b29;--color-ink-secondary:#465063;--color-ink-muted:#525d70;
  --color-accent:#c92d72;--color-accent-bright:#b0225f;--color-on-accent:#ffffff;
  --color-good:#0c6646;--color-warn:#764c00;--color-danger:#8a0003;--color-sealed:#465063;--color-track:#e1e6ee;
  --mold-lip:#cdd6e4;--mold-ledge:#c1cbd9;--mold-cut:#b8c4d4;--mold-gleam:#fff;--mold-shadow:#15203422;
  --meter-well:#c5cfdd;--meter-rest:#e9edf5;
  --mark-a:#bc2365;--mark-b:#121723;
"""
SCALE_TOKENS = r"""
  --radius-tag:.375rem;--radius-control:.75rem;--radius-card:1rem;--radius-list:1.125rem;
  --text-2xs:.6875rem;--text-caption:.75rem;--text-meta:.8125rem;--text-ui:.875rem;--text-body:.9375rem;--text-ui-lg:1rem;--text-title:1.0625rem;
"""
# Midnight or Light as OrcaSlicer says, or as the computer does when it says
# neither. The type is the app's in size and weight but not in face: Geist is a
# web font and these pages load nothing, so it is named for a computer that has
# it and each system's own closest face follows.
THEME_CSS = (
    ":root{" + SCALE_TOKENS + LIGHT_TOKENS + r"""
  --font-sans:Geist,-apple-system,BlinkMacSystemFont,"Segoe UI Variable Text","Segoe UI",Inter,Roboto,Cantarell,"Noto Sans",system-ui,sans-serif;
  --font-mono:"Geist Mono",ui-monospace,SFMono-Regular,Menlo,"Cascadia Mono",Consolas,"Noto Sans Mono","DejaVu Sans Mono",monospace;
}
@media (prefers-color-scheme:dark){:root:not([data-orca-theme]){""" + MIDNIGHT_TOKENS + r"""}}
:root[data-orca-theme="dark"]{""" + MIDNIGHT_TOKENS + "}\n"
)

# What both pages are built from: the app's controls and surfaces, each named
# with the part of the app it copies. OrcaSlicer injects rules for bare elements
# (a teal `button {}`), so every control is a class under #sr.
KIT_CSS = THEME_CSS + r"""*{box-sizing:border-box}
:root,:root body{margin:0;background:var(--color-bg);color:var(--color-ink)}
:root{scrollbar-color:var(--color-ink-muted) transparent}
::selection{background:color-mix(in srgb,var(--color-accent) 30%,transparent)}
#sr{font:400 var(--text-ui)/1.45 var(--font-sans);font-variant-numeric:tabular-nums;-webkit-font-smoothing:antialiased;overflow-wrap:anywhere}
#sr h1,#sr h2,#sr h3,#sr p,#sr ol,#sr ul{margin:0;padding:0;font-size:inherit;font-weight:inherit;color:inherit}
#sr .ok{--tone:var(--color-good)}#sr .bad{--tone:var(--color-danger)}#sr .warn{--tone:var(--color-warn)}#sr .info{--tone:var(--color-ink-secondary)}
#sr .sr-muted{color:var(--color-ink-muted)}
#sr .sr-sub{display:block;font-size:var(--text-caption);color:var(--color-ink-secondary)}
.sr-vh{position:absolute;width:1px;height:1px;overflow:hidden;clip-path:inset(50%);white-space:nowrap}
/* The app's Button: primary, secondary (the plain one), ghost, danger. */
#sr .sr-btn{appearance:none;display:inline-flex;align-items:center;justify-content:center;gap:.5rem;min-width:0;min-height:2.75rem;margin:0;padding:.375rem 1rem;border:1px solid var(--color-border-strong);border-radius:var(--radius-control);background:transparent;color:var(--color-ink);font:400 var(--text-ui)/1.25 var(--font-sans);text-align:center;box-shadow:none;filter:none;cursor:pointer;transition:background-color .15s,border-color .15s,color .15s,scale .15s}
#sr .sr-btn:hover,#sr .sr-btn:active{background:color-mix(in srgb,var(--color-tint) 5%,transparent)}
#sr .sr-btn--primary{border-color:transparent;background:var(--color-accent);color:var(--color-on-accent);font-weight:600}
#sr .sr-btn--primary:hover,#sr .sr-btn--primary:active{background:var(--color-accent-bright)}
#sr .sr-btn--ghost{border-color:var(--color-border);background:var(--color-raised);color:var(--color-ink-secondary)}
#sr .sr-btn--ghost:hover,#sr .sr-btn--ghost:active{background:var(--color-overlay);color:var(--color-ink)}
#sr .sr-btn--danger{border-color:color-mix(in srgb,var(--color-danger) 30%,transparent);background:color-mix(in srgb,var(--color-danger) 15%,transparent);color:var(--color-danger)}
#sr .sr-btn--danger:hover,#sr .sr-btn--danger:active{background:color-mix(in srgb,var(--color-danger) 25%,transparent)}
#sr .sr-btn:disabled{opacity:.4;cursor:default;pointer-events:none}
/* The app's Input and Select, with the smaller text the app gives a mouse. */
#sr .sr-input{appearance:none;display:block;width:100%;min-width:0;min-height:2.75rem;margin:0;padding:.375rem .875rem;border:1px solid var(--color-border-strong);border-radius:var(--radius-control);background-color:var(--color-raised);color:var(--color-ink);font:400 var(--text-body)/1.3 var(--font-sans);box-shadow:none;caret-color:var(--color-accent-bright)}
#sr .sr-input::placeholder{color:var(--color-ink-muted);opacity:1}
#sr .sr-input:focus{border-color:var(--color-accent)}
#sr .sr-input::-webkit-search-cancel-button{appearance:none;width:1.75rem;height:1.75rem;margin-right:-.375rem;border-radius:99rem;background:linear-gradient(45deg,transparent 45%,var(--color-ink-secondary) 45% 55%,transparent 55%) center/.625rem .625rem no-repeat,linear-gradient(-45deg,transparent 45%,var(--color-ink-secondary) 45% 55%,transparent 55%) center/.625rem .625rem no-repeat,var(--color-overlay);cursor:pointer}
.sr-select{position:relative;display:block;min-width:0}
#sr .sr-select>.sr-input{padding-right:2.25rem;text-overflow:ellipsis;cursor:pointer}
.sr-select::after{content:"";position:absolute;right:1rem;top:calc(50% - .3rem);width:.4rem;height:.4rem;border:solid var(--color-ink-secondary);border-width:0 1.5px 1.5px 0;transform:rotate(45deg);pointer-events:none}
/* The keyboard's ring, the same on everything. */
#sr :is(button,input,select,summary,[tabindex]):focus-visible{outline:2px solid var(--color-accent-bright);outline-offset:2px}
/* The molded card (`.mold`), the grouped list, the warning note and the dashed
   box of an empty state, as the app draws them. */
.sr-card{--face:var(--color-surface);--line:var(--mold-lip);--edges:inset 0 1px 0 var(--mold-gleam),inset 0 -2px 1px #080d161b,0 2px 0 var(--mold-ledge),0 4px 0 var(--mold-cut),0 6px 7px -3px var(--mold-shadow);
  min-width:0;border:1px solid var(--line);border-radius:var(--radius-list);background:linear-gradient(161deg,#ffffff0b,transparent 58%,#00000008),var(--face);box-shadow:var(--edges)}
.sr-card.focus{--face:var(--color-raised);--line:var(--color-ink-secondary);box-shadow:inset 0 0 0 1px var(--color-ink-secondary),var(--edges)}
.sr-list{border:1px solid var(--color-border);border-radius:var(--radius-list);background:var(--color-surface-2);overflow:hidden}
.sr-list>*+*{border-top:1px solid var(--color-border)}
#sr .sr-note{padding:.75rem;border:1px solid color-mix(in srgb,var(--color-warn) 40%,transparent);border-radius:var(--radius-control);background:color-mix(in srgb,var(--color-warn) 10%,transparent)}
.sr-empty{padding:3rem 1.5rem;border:1px dashed var(--color-border-strong);border-radius:var(--radius-card);text-align:center}
#sr .sr-empty h3{font-size:var(--text-ui-lg);font-weight:600;letter-spacing:-.01em;color:var(--color-ink-secondary)}
#sr .sr-empty p{max-width:22rem;margin:.25rem auto 0;color:var(--color-ink-muted)}
.sr-empty .sr-btn{margin-top:1rem!important}
/* A filament's color is a length of wound film, never a dot (`.filament-sliver`,
   ColorChip). The lines follow the filament, so the theme never changes them. */
.sr-film{--lines-on-color:repeating-linear-gradient(to bottom,rgb(255 255 255/.08) 0 1px,transparent 1px 3px,rgb(0 0 0/.055) 3px 4px);
  --lines-on-dark:repeating-linear-gradient(to bottom,rgb(255 255 255/.2) 0 1px,transparent 1px 3px,rgb(0 0 0/.055) 3px 4px);
  --lines-on-light:repeating-linear-gradient(to bottom,rgb(255 255 255/.08) 0 1px,transparent 1px 3px,rgb(0 0 0/.22) 3px 4px);
  position:relative;display:inline-block;flex:none;vertical-align:middle;border-radius:min(calc(var(--radius-tag)*.6),20%);forced-color-adjust:none}
.sr-film::after{content:"";position:absolute;inset:0;border-radius:inherit;background:linear-gradient(100deg,#0002,transparent 26%,#fff1 65%,#0001),var(--film-lines,var(--lines-on-color));box-shadow:inset 0 0 0 1px color-mix(in srgb,var(--color-ink-muted) 80%,transparent)}
.sr-film.none::after{background:none}
/* The weight bar: ten rounded segments in a recessed track (LevelBar). The
   segments measure a known balance alone, so an estimate is a plain run. */
.sr-meter{height:9px;padding:2px;border-radius:4px;background:var(--meter-well);box-shadow:inset 0 1px 2px #0006,0 1px 0 var(--mold-gleam);forced-color-adjust:none}
.sr-meter>span{position:relative;display:block;height:100%;border-radius:2px;background:var(--meter-rest);overflow:hidden}
.sr-meter.tenths>span{--gap:2.5px;--r:2px;-webkit-mask:var(--seg);mask:var(--seg);--seg:radial-gradient(circle at var(--r) 50%,#000 2.5px,#0000 2.6px) 0 0/calc((100% + var(--gap))/10) 100%,radial-gradient(circle at calc(100% - var(--gap) - var(--r)) 50%,#000 2.5px,#0000 2.6px) 0 0/calc((100% + var(--gap))/10) 100%,linear-gradient(90deg,#0000 var(--r),#000 0 calc(100% - var(--gap) - var(--r)),#0000 0) 0 0/calc((100% + var(--gap))/10) 100%}
.sr-meter i{position:absolute;top:0;bottom:0}
.sr-meter i,.sr-key i{background:var(--color-ink-secondary) linear-gradient(#fff2,transparent 60%,#0002)}
.sr-meter .low{background-color:var(--color-warn)}
.sr-meter .take,.sr-key .take{background-color:var(--color-accent)}
.sr-meter .est,.sr-key .est{opacity:.45}
.sr-meter .gap,.sr-key .gap{background:repeating-linear-gradient(135deg,var(--color-danger) 0 3px,transparent 3px 5px)}
/* The app's material chip: one hue per family. */
.sr-mat{display:inline-block;flex:none;padding:.0625rem .375rem;border-radius:.375rem;background:var(--chip-bg,color-mix(in srgb,var(--color-ink) 8%,transparent));color:var(--chip-light,var(--color-ink-secondary));font-size:var(--text-2xs);font-weight:600;line-height:1.35;letter-spacing:.03em;text-transform:uppercase}
@media (prefers-color-scheme:dark){:root:not([data-orca-theme]) .sr-mat{color:var(--chip-dark,var(--color-ink-secondary))}}
:root[data-orca-theme="dark"] .sr-mat{color:var(--chip-dark,var(--color-ink-secondary))}
/* The answer: what the check found, why, and the one next step (AnswerCard). */
.sr-status{display:grid;grid-template-columns:auto minmax(0,1fr);gap:.25rem .75rem;padding:1rem}
.sr-status>svg{width:2rem;height:2rem;padding:.4375rem;border-radius:var(--radius-control);background:color-mix(in srgb,var(--tone) 15%,transparent);color:var(--tone)}
#sr .sr-status h2{align-self:center;font-size:var(--text-title);font-weight:600;line-height:1.3;letter-spacing:-.01em}
.sr-status>:not(svg,h2,.sr-total){grid-column:2}
#sr .sr-status p{color:var(--color-ink-secondary);max-width:46rem}
.sr-next{display:flex;flex-wrap:wrap;align-items:center;gap:.5rem;margin-top:.5rem}
.sr-num{font-weight:600}
.sr-v{display:inline-block;font-weight:600;color:var(--tone,var(--color-ink-secondary))}
/* Skeleton: a part being printed, layer by layer; still under reduced motion. */
.sr-bone{position:relative;display:block;max-width:100%;height:.75rem;border-radius:.5rem;overflow:hidden;background:repeating-linear-gradient(to top,color-mix(in srgb,var(--color-ink) 3%,transparent) 0 1px,transparent 1px 3px),var(--color-raised)}
@media (prefers-reduced-motion:no-preference){
  #sr .sr-btn:active{scale:.97}
  .sr-bone::after{content:"";position:absolute;inset:0;background:repeating-linear-gradient(to top,color-mix(in srgb,var(--color-accent) 22%,transparent) 0 1px,transparent 1px 3px),color-mix(in srgb,var(--color-accent) 6%,transparent);transform:translateY(100%);animation:sr-print 2.4s steps(4,end) infinite}
  @keyframes sr-print{62%{transform:none;opacity:1;animation-timing-function:linear}78%{transform:none;opacity:1}99.9%,100%{transform:none;opacity:0}}
}
"""

# Both pages: the app's ways of writing and drawing an amount, a color and a
# material, each a copy of the app's function it names. A test in the app runs
# them beside its own.
KIT_JS = r"""function esc(t){return String(t==null?"":t).replace(/[&<>"']/g,function(c){return{"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]})}
function hex(c){c=String(c||"").trim();if(!c)return "";if(c[0]!=="#")c="#"+c;return /^#[0-9a-fA-F]{6}([0-9a-fA-F]{2})?$/.test(c)?c.slice(0,7):""}
// The control that carries this data-k. A key can hold a member's own words (a
// material, a tool's name), so it is compared, never written into a selector:
// a quote or a backslash in one would stop the page.
function byKey(root,k){var all=root.querySelectorAll("[data-k]");for(var i=0;i<all.length;i++)if(all[i].dataset.k===k)return all[i];return null}
function count(n){return Math.round(n).toLocaleString("en-US")}
// What a print takes: format_grams, as the reasons beside it are written.
function grams(g){g=Number(g||0);return (Math.abs(g)>=10?count(g):g.toFixed(1))+" g"}
// The app's amountFigure: "1,250", "~0–75", null when unknown.
function figure(a){return !a||a.kind==="unknown"?null:a.kind==="range"?"~"+count(a.low)+"–"+count(a.high):count(a.g)}
// "85 g left". `fine` keeps a tenth under 10 g, for a line beside a print's needs.
function leftText(a,fine){
  if(!a||a.kind==="unknown")return "Amount unknown";
  if(a.kind==="range")return "about "+count(a.low)+" to "+count(a.high)+" g left";
  return (fine?grams(a.g):count(a.g)+" g")+" left"}
function svg(d,size){return '<svg width="'+(size||18)+'" height="'+(size||18)+'" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true">'+d+'</svg>'}
var ICON={ok:'<path d="m5 12.5 4.5 4.5L19 7.5"/>',bad:'<path d="M12 4 2.8 19.5h18.4z"/><path d="M12 10v4M12 16.8v.1"/>',info:'<circle cx="12" cy="12" r="8.5"/><path d="M12 11v5.2M12 7.6v.9"/>'};ICON.warn=ICON.bad;
function luminance(h){function c(i){var v=parseInt(h.slice(i,i+2),16)/255;return v<=.03928?v/12.92:Math.pow((v+.055)/1.055,2.4)}return .2126*c(1)+.7152*c(3)+.0722*c(5)}
function linesOn(h){var l=luminance(h);return l<.04?"dark":l>=.7?"light":"color"}
// The app's swatchStyle and layerLines: the color itself, each
// of several as its own slice, or a checkerboard when none is known.
function film(color,colors){
  var cs=(colors||[]).map(hex).filter(Boolean).map(function(c){return c.toUpperCase()});
  cs=cs.filter(function(c,i){return cs.indexOf(c)===i});if(!cs.length&&hex(color))cs=[hex(color).toUpperCase()];
  var n=cs.length;function at(x){return Number(x.toFixed(2))+"%"}
  if(!n)return "background:repeating-conic-gradient(var(--color-track) 0% 25%,var(--color-surface) 0% 50%) 0 0/6px 6px";
  var on=cs.map(linesOn),same=on.every(function(o){return o===on[0]});
  var lines=same?(on[0]==="color"?"":";--film-lines:var(--lines-on-"+on[0]+")"):";--film-lines:"+on.map(function(o,i){return "var(--lines-on-"+o+") "+at(100*i/(n-1))+" 0/"+at(100/n)+" 100% no-repeat"}).join(",");
  return (n===1?"background:"+cs[0]:"background:linear-gradient(90deg,"+cs.map(function(c,i){return c+" "+at(100*i/n)+" "+at(100*(i+1)/n)}).join(",")+")")+lines}
// ColorChip's size: a strip up to 40 by 20. No spool at all is its edge alone.
function swatch(size,color,colors,none){return '<span class="sr-film'+(none?" none":"")+'" aria-hidden="true" style="width:'+size+'px;height:'+Math.min(20,Math.max(10,2*Math.round(size*.3)))+'px'+(none?"":";"+film(color,colors))+'"></span>'}
// The app's materialChip: family, background, Midnight's text, Light's.
var FAMILY=[[/PETG|\bPET\b/,"#6E9BC424","rgb(139, 175, 208)","rgb(70, 99, 125)"],
  [/PLA/,"#9CB38024","rgb(176, 194, 153)","rgb(94, 107, 77)"],
  [/TPU|TPE/,"#A98FD124","rgb(186, 165, 218)","rgb(108, 92, 134)"],
  [/ASA/,"#B39A6324","rgb(194, 174, 130)","rgb(115, 99, 63)"],
  [/ABS/,"#CE846624","rgb(216, 157, 133)","rgb(132, 84, 65)"],
  [/NYLON|\bPA\b/,"#5CAEA324","rgb(125, 190, 181)","rgb(59, 111, 104)"],
  [/\bPC\b/,"#8288B424","rgb(155, 160, 195)","rgb(94, 98, 130)"],
  [/PVA/,"#8FA0AE24","rgb(165, 179, 190)","rgb(92, 102, 111)"],
  [/HIPS/,"#A79E9224","rgb(185, 177, 168)","rgb(107, 101, 93)"]];
function family(m){
  var c=m.trim().toUpperCase().replace(/\bTOUGH\b/g,"").replace(/\bPRO\b/g,"").replace(/\+/g,"").replace(/-?\b(CF|GF|HF)\b/g,"").replace(/\s*\d+(\.\d+)?/g,"").replace(/[-\s]+/g," ").trim();
  for(var i=0;i<FAMILY.length;i++)if(FAMILY[i][0].test(c))return FAMILY[i];return null}
function material(m){
  if(!m)return "";var f=family(String(m));
  return '<span class="sr-mat"'+(f?' style="--chip-bg:'+f[1]+';--chip-dark:'+f[2]+';--chip-light:'+f[3]+'"':'')+'>'+esc(m)+'</span>'}
// Need against what is left, on one track the length of a full spool.
function meter(r){
  var a=r.amount,t=r.totalG;if(!a||a.kind==="unknown")return '<div class="sr-meter" aria-hidden="true"><span></span></div>';
  var low=a.kind==="range"?a.low:a.g,high=a.kind==="range"?a.high:a.g,scale=Math.max(r.netG||0,high,t)||1,rest=Math.max(0,low-t),h="";
  function run(kind,from,to){if(to>from)h+='<i class="'+kind+'" style="left:'+(100*from/scale).toFixed(2)+'%;width:'+(100*(to-from)/scale).toFixed(2)+'%"></i>'}
  run("rest",0,rest);run("take",rest,low);run("est",low,high);run("gap",high,t);
  return '<div class="sr-meter'+(a.kind!=="range"&&scale===r.netG?" tenths":"")+'" aria-hidden="true"><span>'+h+'</span></div>'}
// The chosen filament's spool as Shelf holds it, for its colors.
function filmOf(id,color){var s=id!=null&&spoolsById()[id];return s?swatch(40,s.colorHex,s.colors):swatch(40,color)}"""

# Both pages: ask with the name of the lists held, and put them back into an
# answer that left them out (Controller.page_state). False when the answer is
# about other lists than these: ask again.
LISTS_JS = r"""// An object that takes its keys from data (a material, a tool's name) is made
// with Object.create(null): a plain one already has a "constructor".
function send(o){if(S)o.lists=S.lists;orca.postMessage(o)}
function pickers(d){return d.check.rows.concat(d.loadout?d.loadout.rows:[])}
function fill(d){
  if(d.spools)return true;
  if(!S||S.lists!==d.lists)return false;
  // A tool can have any name, "#1" too, so a filament's key is marked apart.
  function name(r){return r.slotOrTool==null?"#"+r.slot:"="+r.slotOrTool}
  var by=Object.create(null);pickers(S).forEach(function(r){by[name(r)]=r.order});
  d.spools=S.spools;pickers(d).forEach(function(r){r.order=by[name(r)]});return true}
// What a page draws from, without the long lists: their name stands for them.
// Only the lists: a tool named "order" is a key here too.
function drawn(x){return JSON.stringify(x,function(k,v){return(k==="spools"||k==="order")&&Array.isArray(v)?undefined:v})}"""

# Both pages: one picker, so the dock and Setup list the same spools in the same
# words. A select with thousands of options opens slowly and can't be read
# through, so past PICK spools it lists the first ones of its order and gets a
# search over the whole shelf the plugin holds. The spools loaded in the
# printer and the one chosen are always listed: leaving a spool out must never
# read as the spool being gone.
PICKER_JS = r"""var PICK=50,GROUPS={material:"Same material",other:"Other spools"},held={of:null};
function groupLabel(k){return k==="printer"?"Loaded in "+(S.printerName||"the printer"):GROUPS[k]}
function spoolsById(){if(held.of!==S.spools){held={of:S.spools,by:Object.create(null)};S.spools.forEach(function(s){held.by[s.id]=s})}return held.by}
// What Search looks in, here and on Shelf; q is trimmed and in lower case.
function finds(s,q){return !q||(s.title+" "+(s.material||"")+" "+(s.place||"")).toLowerCase().indexOf(q)>=0}
function pickNote(q,shown,total){
  if(!q)return shown>=total?"":"Showing "+shown.toLocaleString("en-US")+" of "+total.toLocaleString("en-US")+" spools. Search to find any of them.";
  if(!total)return "No spools match.";
  if(shown<total)return "Showing "+shown.toLocaleString("en-US")+" of "+total.toLocaleString("en-US")+" spools that match. Type more to narrow them.";
  return total===1?"1 spool matches.":total.toLocaleString("en-US")+" spools match."}
// p: order (order_spools), chosen (a spool id or null), none (the words for no
// choice), find (the search text), key (the row it is for), what (that row, in
// the search's label), k, row and label (the select's data-k, the data- name
// its key goes in, and its label), note (the class of the line under it).
function picker(p){
  var by=spoolsById(),order=p.order||[],all=order.reduce(function(n,g){return n+g[1].length},0),many=all>PICK;
  var q=many?String(p.find||"").trim().toLowerCase():"",shown=0,total=0,said,o='<option value="">'+esc(p.none)+'</option>';
  if(p.chosen!=null&&!by[p.chosen])o+='<option value="'+esc(p.chosen)+'" selected>'+(S.spoolsAt==null?"Your spools aren't loaded yet":"A spool not in this list")+'</option>';
  order.forEach(function(g){var list="";
    g[1].forEach(function(id){var s=by[id];if(!s)return;
      var hit=finds(s,q);if(hit)total++;
      if(!(hit&&(!many||shown<PICK))&&g[0]!=="printer"&&id!==p.chosen)return;
      if(hit)shown++;
      list+='<option value="'+id+'"'+(id===p.chosen?' selected':'')+'>'+esc(s.title)+' · '+esc(leftText(s.amount))+'</option>'});
    if(list)o+='<optgroup label="'+esc(groupLabel(g[0]))+'">'+list+'</optgroup>'});
  said=many?pickNote(q,shown,total):"";
  return (many?'<input class="sr-input" type="search" data-k="find-'+esc(p.key)+'" data-find="'+esc(p.key)+'" placeholder="Search spools" aria-label="Search spools for '+esc(p.what)+'" value="'+esc(p.find||"")+'">':'')+
    '<span class="sr-select"><select class="sr-input" data-k="'+esc(p.k)+'" data-'+p.row+'="'+esc(p.key)+'" aria-label="'+esc(p.label)+'">'+o+'</select></span>'+
    (said?'<div class="'+p.note+'"'+(q?' role="status"':'')+'>'+esc(said)+'</div>':'')}"""


PAGE_HTML = r"""<!doctype html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><meta name="color-scheme" content="light dark">
<style>
/*KIT_CSS*/
#sr{max-width:78rem;margin:0 auto;padding:1.25rem 1.5rem 2rem}
/* Header and the three destinations */
.sr-head{display:flex;align-items:center;gap:.5rem .75rem;flex-wrap:wrap}
.sr-brand{display:flex;align-items:center;gap:.625rem;margin-right:auto;min-width:0}
.sr-brand svg{flex:none}
#sr .sr-brand h1{font-size:1.3125rem;font-weight:750;line-height:1.2;letter-spacing:-.035em}
#sr .sr-brand i{font-style:normal;color:var(--color-accent-bright)}
.sr-brand span{color:var(--color-ink-muted);font-size:var(--text-meta)}
.sr-actions{display:flex;align-items:center;gap:.5rem;flex-wrap:wrap}
.sr-fresh{margin-right:.25rem;font-size:var(--text-meta);color:var(--color-ink-muted)}
/* SegmentedFilter's track: the chosen tab is a step up with an edge of its
   own, never color alone. Arrow keys move between them. */
.sr-tabs{display:flex;width:fit-content;max-width:100%;margin:1rem 0 1.25rem;padding:.25rem;border:1px solid color-mix(in srgb,var(--color-tint) 6%,transparent);border-radius:99rem;background:var(--color-raised)}
#sr .sr-tab{appearance:none;position:relative;display:inline-flex;flex:auto;align-items:center;justify-content:center;gap:.4375rem;min-height:2.25rem;margin:0;padding:.25rem 1.125rem;border:0;border-radius:99rem;background:none;color:var(--color-ink-secondary);font:600 var(--text-meta)/1.2 var(--font-sans);box-shadow:none;filter:none;cursor:pointer;transition:color .22s,background-color .22s}
#sr .sr-tab::after{content:"";position:absolute;inset:-.3125rem 0}
#sr .sr-tab:hover{color:var(--color-ink)}
#sr .sr-tab:active{background:var(--color-overlay)}
#sr .sr-tab[aria-selected="true"]{background:var(--color-surface);color:var(--color-ink);box-shadow:inset 0 0 0 1px var(--color-border-strong)}
.sr-count{min-width:1.25rem;padding:.0625rem .375rem;border-radius:99rem;background:color-mix(in srgb,var(--tone,var(--color-accent-bright)) 15%,transparent);color:var(--tone,var(--color-accent-bright));font-size:var(--text-2xs);line-height:1.4}
#sr-view{container-type:inline-size}
#sr .sr-msg{margin:0 0 1rem}
/* The status, with the print's total and what stands beside it */
.sr-total{grid-column:2;color:var(--color-ink-secondary)}
.sr-notice{display:flex;flex-wrap:wrap;align-items:center;gap:.5rem .75rem;margin-top:.5rem;padding-top:.75rem;border-top:1px solid var(--color-border)}
.sr-notice>span:first-child{flex:1 1 15rem;color:var(--color-ink-secondary)}
.sr-notice .sr-select{flex:0 1 18rem}
/* SectionTitle: small caps, a rule and what there are. */
.sr-sec{display:flex;align-items:baseline;gap:.75rem;margin:1.5rem 0 .5rem}
#sr .sr-sec h2{color:var(--color-ink-muted);font-size:.71875rem;font-weight:600;letter-spacing:.1em;text-transform:uppercase}
.sr-sec::after{content:"";order:1;flex:1;align-self:center;height:1px;background:var(--color-border)}
.sr-sec small{order:2;font-size:var(--text-caption);color:var(--color-ink-muted)}
/* One card per filament, as Check a file has one per color */
.sr-rows{display:grid;gap:.875rem}
.sr-row{display:grid;gap:.75rem 1.25rem;align-items:center;padding:.875rem 1rem;scroll-margin:5rem}
.sr-row .t{display:block;font-weight:500}
.sr-need .t{font-weight:600}
.sr-need .sr-film{margin:0 .0625rem}
.sr-roll{display:grid;grid-template-columns:auto minmax(0,1fr);gap:.75rem;align-items:center}
.sr-cap{display:flex;flex-wrap:wrap;justify-content:space-between;gap:0 .75rem;margin-top:.375rem;font-size:var(--text-caption);color:var(--color-ink-secondary)}
.sr-end{display:flex;flex-wrap:wrap;align-items:center;gap:.5rem}
.sr-end .sr-v{flex:1 0 auto;margin-right:.25rem}
@container (max-width:35.99rem){.sr-end:has([data-accept]) .sr-v{flex-basis:100%}}
.sr-why{color:var(--color-ink-secondary);font-size:var(--text-meta)}
.sr-here{color:var(--color-accent-bright);font-size:var(--text-caption);font-weight:600}
.sr-key{display:flex;flex-wrap:wrap;gap:.25rem 1rem;margin-top:1rem;font-size:var(--text-caption);color:var(--color-ink-muted)}
.sr-key span{display:inline-flex;align-items:center;gap:.375rem}
.sr-key i{width:.875rem;height:.3125rem;border-radius:2px}
#sr .sr-fine{margin-top:.625rem;max-width:52rem;font-size:var(--text-caption);color:var(--color-ink-muted)}
#sr details{margin-top:.375rem;font-size:var(--text-caption);color:var(--color-ink-muted)}
#sr summary{width:max-content;max-width:100%;padding:.75rem 0;border-radius:var(--radius-tag);color:var(--color-ink-secondary);font-size:var(--text-ui);cursor:pointer}
#sr summary:active{color:var(--color-ink)}
#sr details p{max-width:52rem;margin-bottom:.375rem}
@container (min-width:36rem){
  .sr-row{grid-template-columns:minmax(0,1fr) minmax(0,1fr)}
  .sr-end,.sr-why,.sr-here{grid-column:1/-1}.sr-need{grid-column:1/-1}
}
@container (min-width:64rem){
  .sr-status{grid-template-columns:auto minmax(0,1fr) auto}.sr-total{grid-column:3;grid-row:1;align-self:center}
  .sr-row{grid-template-columns:9.5rem minmax(0,1.15fr) minmax(0,1fr) 23.5rem}
  .sr-need,.sr-end{grid-column:auto}.sr-why,.sr-here{grid-column:2/-1}
  .sr-end{justify-content:flex-end}.sr-end .sr-v{text-align:right}
}
/* Shelf: the app's List, one line a spool */
#sr .sr-shelf{display:flex;align-items:baseline;gap:.625rem}
#sr .sr-shelf h2{font-size:1.125rem;font-weight:600;letter-spacing:-.01em}
.sr-shelf span{font-size:var(--text-meta);color:var(--color-ink-secondary)}
.sr-pickbar{display:flex;flex-wrap:wrap;align-items:center;gap:.75rem;padding:1rem}
.sr-pickbar>div{flex:1 1 16rem}
#sr .sr-pickbar b{display:block;font-size:var(--text-title);font-weight:600;letter-spacing:-.01em}
.sr-tools{display:flex;flex-wrap:wrap;gap:.5rem;margin:1rem 0 .75rem}
.sr-tools>.sr-find{position:relative;flex:1 1 16rem}
.sr-tools>.sr-select{flex:0 1 10rem}
.sr-find svg{position:absolute;left:.875rem;top:50%;translate:0 -50%;color:var(--color-ink-muted);pointer-events:none}
#sr .sr-find .sr-input{padding-left:2.5rem}
.sr-chips{display:flex;flex-wrap:wrap;gap:.625rem .5rem;margin-bottom:1rem}
#sr .sr-chip{appearance:none;position:relative;display:inline-flex;align-items:center;gap:.375rem;min-height:2.25rem;margin:0;padding:.25rem 1rem;border:1px solid transparent;border-radius:99rem;background:var(--color-raised);color:var(--color-ink-secondary);font:500 var(--text-meta)/1.2 var(--font-sans);box-shadow:none;filter:none;cursor:pointer;transition:background-color .15s,color .15s}
#sr .sr-chip::after{content:"";position:absolute;inset:calc(-.25rem - 1px) 0}
#sr .sr-chip:hover,#sr .sr-chip:active{background:var(--color-overlay);color:var(--color-ink)}
#sr .sr-chip[aria-pressed="true"]{border-color:var(--color-border-strong);background:var(--color-surface);color:var(--color-ink);font-weight:600}
.sr-chip span{color:var(--color-ink-muted);font-weight:400}
#sr .sr-group{display:flex;align-items:baseline;gap:.625rem;margin:1.25rem 0 .5rem;font-size:var(--text-body);font-weight:600}
.sr-group small{font-size:var(--text-meta);font-weight:400;color:var(--color-ink-secondary)}
#sr .sr-spool{appearance:none;position:relative;display:grid;grid-template-columns:2.5rem minmax(0,1fr) auto;gap:.125rem .75rem;align-items:center;width:100%;min-height:4rem;margin:0;padding:.625rem .75rem;border-width:0;border-radius:0;background:none;color:var(--color-ink);font:400 var(--text-ui)/1.375 var(--font-sans);text-align:left;box-shadow:none;filter:none;transition:background-color .15s}
#sr .sr-spool+.sr-spool{border-top:1px solid var(--color-border)}
#sr button.sr-spool{cursor:pointer}
#sr .sr-spool:hover{background:color-mix(in srgb,var(--color-raised) 50%,transparent)}
#sr button.sr-spool:active{background:var(--color-overlay)}
#sr .sr-spool:focus-visible{outline-offset:-2px}
#sr .sr-spool.current{background:var(--color-raised)}
.sr-spool.current::before{content:"";position:absolute;inset:.75rem auto .75rem 0;width:2px;border-radius:99rem;background:var(--color-accent)}
.sr-id{min-width:0}
.sr-name{display:flex;flex-wrap:wrap;align-items:center;gap:.125rem .5rem;font-weight:500}
.sr-id .sr-sub{font-size:var(--text-meta)}
.sr-left{display:flex;flex-direction:column;align-items:flex-end;gap:.25rem;max-width:7rem;text-align:right}
.sr-left b{font:600 var(--text-ui-lg)/1.3 var(--font-mono);letter-spacing:-.025em;white-space:nowrap}
.sr-left b.range{font-size:var(--text-meta)}
.sr-left .sr-meter{width:4.625rem}
.sr-word{font-size:var(--text-caption);font-weight:500;color:var(--tone,var(--color-sealed))}
.sr-use{grid-column:2;align-self:start;font-size:var(--text-caption);font-weight:500;color:var(--color-accent-bright)}
.sr-use.current{color:var(--color-ink-secondary)}
/* Two lines beside the amount, so its Low or Sealed never parts them. */
button.sr-spool>.sr-film{grid-area:1/1/span 2}button.sr-spool>.sr-left{grid-area:1/3/span 2}
button.sr-spool>.sr-id{grid-area:1/2;align-self:end}
@container (min-width:38rem){
  #sr .sr-spool{grid-template-columns:2.5rem minmax(0,1fr) 7rem;gap:.125rem 1.125rem;padding:.625rem 1.25rem}
  .sr-id{display:flex;align-items:center;gap:.75rem}.sr-name{flex:1;min-width:0}.sr-id .sr-sub{width:38%;text-align:right}
  .sr-left .sr-meter{width:100%}.sr-left{max-width:none}
}
.sr-more{display:flex;flex-wrap:wrap;align-items:center;justify-content:center;gap:.75rem;margin-top:1rem;color:var(--color-ink-secondary)}
.sr-stale{position:sticky;bottom:.75rem;z-index:1;display:flex;flex-wrap:wrap;align-items:center;gap:.5rem .75rem;margin-top:1rem;padding:.5rem .5rem .5rem 1rem;border:1px solid var(--color-border);border-radius:var(--radius-list);background:var(--color-surface-2);box-shadow:0 10px 15px -3px #0006;color:var(--color-ink-secondary)}
.sr-stale>span{flex:1 1 10rem}
/* Setup: one card per job, in two columns when there is room: the printer and
   its filament on the left, the rest beside them. */
.sr-setup{display:grid;gap:1.25rem}
.sr-setup-cols,.sr-stack{display:grid;gap:1.25rem;align-content:start;min-width:0}
.sr-panel{padding:1rem}
#sr .sr-panel>h2{font-size:1.125rem;font-weight:600;line-height:1.3;letter-spacing:-.01em}
#sr .sr-desc{max-width:44rem;margin:.25rem 0 .75rem;color:var(--color-ink-muted)}
#sr :is(.sr-desc,.sr-flow p) strong,#sr .sr-state strong{color:var(--color-ink);font-weight:600}
.sr-line{display:flex;flex-wrap:wrap;align-items:center;gap:.5rem;margin-top:.75rem}
.sr-line>.sr-select{flex:0 1 24rem}
.sr-panel .sr-note{margin-top:.75rem}
#sr .sr-said{margin-top:.75rem;color:var(--color-ink-secondary)}
/* What is loaded: rows ruled edge to edge inside the card, not a box in a box. */
.sr-slots{margin:0 -1rem;border-block:1px solid var(--color-border)}
.sr-tool{display:grid;grid-template-columns:auto minmax(0,1fr);gap:.75rem;align-items:center;padding:.75rem 1rem}
.sr-tool+.sr-tool{border-top:1px solid var(--color-border)}
.sr-tool .t{display:block;font-weight:500}
#sr .sr-tool>div>:is(.sr-input,.sr-select){max-width:28rem;margin-top:.5rem}
.sr-tool .sr-select~.sr-sub{margin-top:.25rem}
.sr-tool:has(.sr-select){align-items:start}.sr-tool:has(.sr-select)>.sr-film{margin-top:1.125rem}
.sr-low{color:var(--color-warn)}
#sr .sr-state{display:grid;grid-template-columns:auto minmax(0,1fr);gap:.5rem;max-width:44rem;margin:0 0 .5rem;color:var(--color-ink-secondary)}
.sr-state svg{margin-top:.0625rem;color:var(--tone)}
/* A confirm in place of its button: what it does, then the way back first. */
.sr-confirm{margin-top:.75rem;padding-top:.75rem;border-top:1px solid var(--color-border)}
#sr .sr-confirm h3{font-weight:600}
#sr .sr-confirm p{margin-top:.25rem;color:var(--color-ink-secondary)}
/* How it works: the four steps in order. */
.sr-flow{display:grid;gap:1rem 1.5rem;margin-top:.75rem!important;list-style:none;counter-reset:step}
.sr-flow li{counter-increment:step}
#sr .sr-flow h3{font-weight:600}
.sr-flow h3::before{content:counter(step) ". ";color:var(--color-accent-bright)}
#sr .sr-flow p{margin-top:.125rem;font-size:var(--text-meta);color:var(--color-ink-muted)}
@container (min-width:36rem){.sr-flow{grid-template-columns:1fr 1fr}}
@container (min-width:54rem){.sr-setup-cols{grid-template-columns:minmax(0,1.35fr) minmax(0,1fr)}.sr-flow{grid-template-columns:repeat(4,minmax(0,1fr))}}
/* Connect */
.sr-connect{max-width:30rem;margin:2.5rem auto 0;padding:1.25rem}
#sr .sr-connect h2{font-size:1.125rem;font-weight:600;letter-spacing:-.01em}
#sr .sr-connect>p{margin-top:.25rem;color:var(--color-ink-secondary)}
#sr .sr-connect ol{display:grid;gap:.375rem;margin:.875rem 0 1rem;padding-left:1.25rem;color:var(--color-ink-secondary)}
.sr-connect ol strong{color:var(--color-ink);font-weight:600}
.sr-code{display:flex;flex-wrap:wrap;gap:.5rem}
#sr .sr-code .sr-input{flex:1 1 10rem;width:auto;font-family:var(--font-mono);font-weight:600;letter-spacing:.14em;text-transform:uppercase}
#sr .sr-connect .sr-note{margin-top:1rem;color:var(--color-ink)}
#sr .sr-connect .sr-fine{color:var(--color-ink-muted)}
.sr-foot{display:flex;flex-wrap:wrap;justify-content:space-between;gap:.5rem;margin-top:2rem;font-size:var(--text-caption);color:var(--color-ink-muted)}
.sr-bones>div{display:grid;grid-template-columns:2.5rem minmax(0,1fr) 4.625rem;gap:.75rem;align-items:center;min-height:4rem;padding:.625rem .75rem}
@media (max-width:35rem){#sr{padding:.75rem .75rem 1.5rem}.sr-fresh{flex:1 0 100%}#sr .sr-tab{padding-inline:.625rem}.sr-tabs{width:auto}}
</style></head><body><div id="sr"><p class="sr-vh" role="status">Loading…</p><div aria-hidden="true"><span class="sr-bone" style="width:9rem;height:1.75rem"></span><span class="sr-bone" style="width:17rem;height:2.75rem;margin:1rem 0 1.25rem;border-radius:99rem"></span><div class="sr-card" style="padding:1rem"><span class="sr-bone" style="width:14rem;height:1.25rem"></span><span class="sr-bone" style="width:24rem;margin-top:.75rem"></span></div></div></div>
<script>
(function(){
var S=null,last="",waited=0,ui={view:"check",q:"",mat:"",sort:"name",pick:null,code:"",seen:-1,mark:null,confirm:null,leaving:0,find:Object.create(null)};
// The app's moneyIn: "$1,234.50", "1,234.50 zł", and the number alone when the
// currency isn't known. Not escaped: the sign is what Spoolroom sent.
function money(n){var c=S.currency,d=c?c.digits:2,t=Math.abs(n).toLocaleString("en-US",{minimumFractionDigits:d,maximumFractionDigits:d});return(n<0&&/[1-9]/.test(t)?"-":"")+(c?c.prefix+t+c.suffix:t)}
// The app's wallGramsText: "1.2 kg", "640 g" under a kilogram, null when unknown.
function kg(g){if(g==null||!Number.isFinite(g))return null;g=Math.max(0,Math.round(g));return g>=1000?(g/1000).toFixed(g>=1e4?0:1)+" kg":g+" g"}
/*KIT_JS*/
/*LISTS_JS*/
/*PICKER_JS*/
// The app's small mark, drawn in place in the theme's two colors.
var MARK='<svg width="28" height="28" viewBox="0 0 16 16" fill="none" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2 9V5A3 3 0 0 1 5 2H9" stroke="var(--mark-a)"/><path d="M2 9V5A3 3 0 0 1 5 2H9" stroke="var(--mark-a)" transform="rotate(180 8 8)"/><path d="M2 14Q3 11 7 11H9.5A1.5 1.5 0 0 0 9.5 8H6.5A1.5 1.5 0 0 1 6.5 5H9Q13 5 14 2" stroke="var(--mark-b)"/></svg>';
var SEARCH='<circle cx="11" cy="11" r="7"/><path d="m20 20-3.8-3.8"/>';
function offlineWhy(){return !!(S.offline&&S.connected&&S.message&&String(S.message).indexOf("Couldn't reach Spoolroom.")!==0)}
function rowOf(slot){var R=(S.check&&S.check.rows)||[];for(var i=0;i<R.length;i++)if(R[i].slot===slot)return R[i];return null}
function printerSelect(){
  var po='<option value="">Choose a printer</option>';(S.srPrinters||[]).forEach(function(p){po+='<option value="'+p.id+'"'+(p.id===S.srPrinterId?' selected':'')+'>'+esc(p.name)+'</option>'});
  return '<span class="sr-select"><select class="sr-input" data-k="srprinter" aria-label="Spoolroom printer for '+esc(S.printer||"this printer")+'">'+po+'</select></span>';
}
function retry(k){return '<button class="sr-btn sr-btn--ghost" data-msg="refresh" data-k="'+k+'"'+(S.busy?' disabled':'')+'>'+(S.busy?'Trying again…':'Try again')+'</button>'}
function status(){
  var C=S.check,h='<div class="sr-card sr-status '+esc(C.tone)+'" role="status">'+svg(ICON[C.tone])+'<h2>'+esc(C.headline)+'</h2>';
  if(C.rows.length)h+='<span class="sr-total">'+grams(C.totalG)+(S.plateCost!=null?' · '+(S.plateCostPartial?'at least ':'')+esc(money(S.plateCost)):'')+'</span>';
  h+='<p>'+esc(C.detail)+'</p>';
  if(C.more)h+='<p>'+esc(C.more)+'</p>';
  // Offline, the status says Spoolroom can't be reached; the client's reason
  // is added when it says more than that (OrcaSlicer's network permission,
  // an error status), never the plain "Couldn't reach Spoolroom." line.
  if(offlineWhy())h+='<p>'+esc(S.message)+'</p>';
  var next="";
  if(C.action&&C.action.kind==="review")next+='<button class="sr-btn sr-btn--primary" data-review="'+C.action.slot+'" data-k="next">'+esc(C.action.label)+'</button>';
  else if(C.action&&C.action.kind==="refresh")next+='<button class="sr-btn sr-btn--primary" data-msg="refresh" data-k="next"'+(S.busy?' disabled':'')+'>'+esc(C.action.label)+'</button>';
  if(C.acceptAll)next+='<button class="sr-btn" id="accept_all" data-k="acceptall">'+esc(C.acceptAll.label)+'</button>';
  if(!C.rows.length)next+='<button class="sr-btn" data-view="shelf" data-k="toshelf">Browse your shelf</button>';
  if(next)h+='<div class="sr-next">'+next+'</div>';
  (C.notices||[]).forEach(function(n){
    if(n.kind==="unlinked")h+='<div class="sr-notice"><span>'+(C.state==="unlinked"?'Spoolroom printer for '+esc(S.printer||"this printer"):esc(n.text))+'</span>'+printerSelect()+'</div>';
    else if(C.state!=="stale")h+='<div class="sr-notice"><span>'+esc(n.text)+'</span>'+retry("retry")+'</div>';
  });
  return h+'</div>';
}
function rows(){
  var C=S.check,h='<div class="sr-sec"><h2>Filaments in this print</h2><small>'+C.rows.length+(C.count?' · '+C.count+' to review':'')+'</small></div><div class="sr-rows">';
  C.rows.forEach(function(r){
    var I=r.issue,focus=ui.mark===r.slot,s=r.suggestion;
    var cls=!I?"ok":I.kind==="unassigned"||I.kind==="unconfirmed"?"info":I.tone;
    h+='<div class="sr-card sr-row'+(I?' flag':'')+(focus?' focus':'')+'" id="row-'+r.slot+'" role="group" tabindex="-1" aria-label="Filament '+r.slot+'">'+
      '<div class="sr-need"><span class="t">Filament <span class="sr-num">'+r.slot+'</span></span><span class="sr-sub">Needs '+grams(r.grams)+' '+swatch(20,r.color)+' '+esc(r.material||"")+'</span>'+(r.cost!=null?'<span class="sr-sub">'+esc(money(r.cost))+'</span>':'')+'</div>';
    if(r.spoolTitle){
      h+='<div class="sr-roll">'+filmOf(r.spoolId,r.spoolHex)+'<div><span class="t">'+esc(r.spoolTitle)+'</span><span class="sr-sub">'+esc(r.sourceLabel||"")+'</span></div></div>'+
        '<div>'+meter(r)+'<div class="sr-cap"><span>'+esc(leftText(r.amount,true))+'</span>'+(r.sharedWith&&r.sharedWith.length?'<span>takes '+grams(r.totalG)+' with filament '+r.sharedWith.join(" and ")+'</span>':'')+'</div></div>';
    }else{
      h+='<div class="sr-roll">'+swatch(40,"",null,true)+'<div><span class="t">'+(r.status==="unknown"?'Spool not read yet':'No spool chosen')+'</span>'+(r.status==="unknown"?'':'<span class="sr-sub">Spoolroom asks after the print</span>')+'</div></div>'+
        (s?'<div class="sr-roll">'+filmOf(s.spoolId)+'<div><span class="sr-sub">'+esc(s.label)+'</span><span class="t">'+esc(s.title)+'</span><span class="sr-sub">'+esc(leftText(s.amount))+' · not chosen until you use it</span></div></div>'
          :'<div class="sr-sub">'+(S.spoolsAt==null?"Your spools aren't loaded yet.":r.tied?'More than one of your spools could be this color. Choose the one you are using.':'Nothing on your shelf of this material in a similar color.')+'</div>');
    }
    h+='<div class="sr-end"><span class="sr-v '+cls+'">'+esc(r.verdict)+'</span>';
    if(I&&(I.action.kind==="confirm"||I.action.kind==="use"))h+='<button class="sr-btn sr-btn--ghost" data-accept="'+r.slot+'" data-spool="'+I.action.spoolId+'" data-k="act-'+r.slot+'">'+esc(I.action.label)+'</button>';
    h+='<button class="sr-btn" data-pick="'+r.slot+'" data-k="pick-'+r.slot+'" aria-label="'+esc(r.pickLabel)+' for filament '+r.slot+'">'+esc(r.pickLabel)+'</button></div>';
    if(focus)h+='<div class="sr-here">'+(ui.markWhy==="updated"?'Updated':'Review this filament')+'</div>';
    if(I&&I.kind!=="unassigned")h+='<div class="sr-why">'+esc(I.reason)+(I.also||[]).map(function(t){return ' '+esc(t)}).join("")+'</div>';
    h+='</div>';
  });
  h+='</div><div class="sr-key" aria-hidden="true"><span><i></i>left after this print</span><span><i class="take"></i>this print takes</span><span><i class="est"></i>estimate range</span><span><i class="gap"></i>short</span></div>';
  h+='<p class="sr-fine">'+(C.tone==="bad"||C.tone==="warn"?'The print still sends either way: Spoolroom never stops a print. ':'')+
    (S.srPrinterId!=null?'When the print finishes, Spoolroom takes these grams off these spools. If it can\'t match the finished print to this check, it asks you.':'')+'</p>';
  if(S.sendNote||S.planStatus)h+='<p class="sr-fine" role="status">'+esc(S.planStatus||S.sendNote)+'</p>';
  if(S.promise||S.planSent)h+='<details'+(ui.told?' open':'')+'><summary data-k="told">What Spoolroom was told</summary>'+(S.planSent?'<p>'+esc(S.planSent)+'</p>':'')+(S.promise?'<p>'+esc(S.promise)+'</p>':'')+'</details>';
  return h;
}
function check(){return status()+(S.check.rows.length?rows():'')}
// A line of the app's List: the color,
// the name with its material, where it is, and the grams over their bar.
function spoolCard(s,pick,row,other,at){
  var a=s.amount,f=figure(a),cur=!!(row&&row.spoolId===s.id),low=pick&&a.kind==="exact"&&a.g<row.grams,use=cur?'Chosen now · keep it':'Use for filament '+(row&&row.slot);
  var words=a.kind==="range"?leftText(a).replace(" left"," (estimate)"):"",word=s.sealed?'Sealed':s.low?'Low':"";
  var lo=a.kind==="range"?a.low:a.g,hi=a.kind==="range"?a.high:a.g,net=s.netG||0;
  function part(g){return Math.max(0,Math.min(100,100*g/net)).toFixed(1)+"%"}
  var bar='<span class="sr-meter'+(a.kind==="exact"&&net?" tenths":"")+'" aria-hidden="true"><span>'+(f==null||!net?"":(hi>lo?'<i class="est" style="left:'+part(lo)+';width:'+part(Math.min(hi,net)-lo)+'"></i>':"")+'<i class="'+(s.low&&!s.sealed?"low":"")+'" style="left:0;width:'+part(lo)+'"></i>')+'</span></span>';
  var inner=swatch(40,s.colorHex,s.colors)+'<span class="sr-id"><span class="sr-name"><span>'+esc(s.title)+'</span>'+material(s.material)+'</span>'+(s.place?'<span class="sr-sub">'+esc(s.place)+'</span>':"")+'</span>'+
    '<span class="sr-left">'+(f==null?'<span class="sr-muted">unknown</span>':words?'<b class="range" title="'+esc(words)+'"><span aria-hidden="true">'+f+' g</span><span class="sr-vh">'+esc(words)+'</span></b>':'<b>'+f+' g</b>')+bar+(word?'<span class="sr-word'+(word==="Low"?" warn":"")+'">'+word+'</span>':"")+'</span>';
  var first=at!=null&&at===shown.from?' id="sr-from"':'';
  if(!pick)return '<div class="sr-spool"'+(first?first+' tabindex="-1" data-k="spool-'+s.id+'"':'')+'>'+inner+'</div>';
  inner+='<span class="sr-use'+(cur?' current':'')+'">'+use+(low?' · less than the '+grams(row.grams)+' it needs':'')+(other&&row.material&&s.material?' · '+esc(s.material)+', not '+esc(row.material):'')+'</span>';
  return '<button'+first+' class="sr-spool'+(cur?' current':'')+'" data-choose="'+s.id+'" data-k="spool-'+s.id+'">'+inner+'</button>';
}
// The lines drawn at once: thousands of them make every keystroke in Search
// wait. The rest are counted under them and one press away.
var STEP=200,shown={key:"",max:STEP,from:null};
function more(total){
  if(total<=STEP)return "";
  var n=Math.min(shown.max,total),rest=total-n;
  return '<div class="sr-more"><span role="status">'+(rest?'Showing '+count(n)+' of '+count(total)+' spools. Search to find any of them.':'Showing all '+count(total)+' spools.')+'</span>'+
    (rest?'<button class="sr-btn" id="more" data-k="more">Show '+Math.min(STEP,rest)+' more</button>':'')+'</div>';
}
function empty(title,hint,button){return '<div class="sr-empty"><h3>'+title+'</h3>'+(hint?'<p>'+hint+'</p>':"")+(button||"")+'</div>'}
// Read, unread, failed and empty are four different things, as in the app.
function noSpools(){
  if(S.offline)return '<div role="alert">'+empty("Couldn't load your spools",S.shelfUnreadable||offlineWhy()?esc(S.message):"Check your connection, then try again.",retry("retry"))+'</div>';
  if(S.spoolsAt!=null)return empty("No spools yet","Add your first roll in Spoolroom, then press Refresh.");
  var bone='<div><span class="sr-bone" style="height:1.25rem"></span><span><span class="sr-bone" style="width:60%"></span><span class="sr-bone" style="width:35%;margin-top:.5rem"></span></span><span class="sr-bone"></span></div>';
  return '<p class="sr-vh" role="status">Loading your spools…</p><div class="sr-list sr-bones" aria-hidden="true">'+bone+bone+bone+bone+bone+'</div>';
}
function shelf(){
  var row=ui.pick!=null?rowOf(ui.pick):null;if(ui.pick!=null&&!row)ui.pick=null;
  var total=S.spools.reduce(function(t,s){return t+Number(s.remainingG||0)},0),h="";
  if(row)h+='<div class="sr-card sr-pickbar" role="status"><div><b>Choose a spool for filament '+row.slot+'</b><span class="sr-sub">Needs '+grams(row.grams)+(row.material?' of '+esc(row.material):'')+'. Pick one and you go back to the print check.</span></div>'+
    '<button class="sr-btn sr-btn--ghost" data-view="check" data-k="backcheck">Back without changing</button>'+(row.spoolId!=null?'<button class="sr-btn" data-clear="'+row.slot+'" data-k="clearpick">Use no spool</button>':'')+'</div>';
  else {var left=kg(total);h+='<div class="sr-shelf"><h2>Your shelf</h2>'+(S.spools.length?'<span>'+count(S.spools.length)+(S.spools.length===1?' roll':' rolls')+(left?' · '+left+' left':"")+'</span>':"")+'</div>'}
  if(!S.spools.length)return h+'<div style="margin-top:1rem">'+noSpools()+'</div>';
  // A material's key starts with "=", so none can be "@loaded" or "@low".
  var mats=Object.create(null);S.spools.forEach(function(s){var m=s.material||"Other";mats[m]=(mats[m]||0)+1});
  var q=ui.q.trim().toLowerCase(),nLoaded=S.spools.filter(function(s){return s.loadedIn}).length,nLow=S.spools.filter(function(s){return s.low}).length;
  function keep(s){return(!ui.mat||(ui.mat==="@loaded"?s.loadedIn:ui.mat==="@low"?s.low:"="+(s.material||"Other")===ui.mat))&&finds(s,q)}
  h+='<div class="sr-tools"><span class="sr-find">'+svg(SEARCH,16)+'<input class="sr-input sr-search" type="search" data-k="q" placeholder="'+(row?'Search spools':'Find a roll, brand or place')+'" value="'+esc(ui.q)+'" aria-label="Search spools"></span><span class="sr-select"><select class="sr-input" data-k="sort" aria-label="Sort"><option value="name"'+(ui.sort==="name"?" selected":"")+'>Name</option><option value="most"'+(ui.sort==="most"?" selected":"")+'>Most left</option><option value="least"'+(ui.sort==="least"?" selected":"")+'>Least left</option></select></span></div>';
  function chip(k,t,n){return '<button class="sr-chip" data-mat="'+esc(k)+'" data-k="chip-'+esc(k)+'" aria-pressed="'+(ui.mat===k)+'">'+esc(t)+' <span>'+count(n)+'</span></button>'}
  h+='<div class="sr-chips" role="group" aria-label="Filter">'+chip("","All",S.spools.length)+(nLoaded?chip("@loaded","Loaded",nLoaded):"")+(nLow?chip("@low","Low",nLow):"");
  Object.keys(mats).sort(function(a,b){return mats[b]-mats[a]||a.localeCompare(b)}).forEach(function(m){h+=chip("="+m,m,mats[m])});h+='</div>';
  var stale=S.offline?'<div class="sr-stale" role="status"><span>Couldn\'t refresh. These spools may be out of date.</span>'+retry("retry")+'</div>':"";
  var none=empty("No spools match",q?"Try a color, a material or a place.":"No spool fits this filter.",'<button class="sr-btn" data-all="1" data-k="showall">'+(q&&ui.mat?'Clear search and filter':q?'Clear search':'Show all spools')+'</button>')+stale;
  var by=spoolsById(),key=JSON.stringify([ui.q,ui.mat,ui.sort,ui.pick]);
  if(key!==shown.key)shown={key:key,max:STEP,from:null};
  function sorted(list){if(ui.sort==="most")list.sort(function(a,b){return b.remainingG-a.remainingG});else if(ui.sort==="least")list.sort(function(a,b){return a.remainingG-b.remainingG});return list}
  if(row&&ui.sort==="name"){
    // Choosing for a filament: what is in the printer first, then its
    // material, then the rest, the nearest color first (order_spools).
    var n=0;
    (row.order||[]).forEach(function(g){var list=g[1].map(function(id){return by[id]}).filter(function(s){return s&&keep(s)});var at=n;n+=list.length;if(!list.length||at>=shown.max)return;
      h+='<h3 class="sr-group">'+esc(groupLabel(g[0]))+' <small>'+count(list.length)+(list.length===1?' spool':' spools')+'</small></h3><div class="sr-list">'+list.slice(0,shown.max-at).map(function(s,i){return spoolCard(s,true,row,g[0]==="other",at+i)}).join("")+'</div>'});
    return h+(n?more(n)+stale:none);
  }
  var list=sorted(S.spools.filter(keep));
  if(!list.length)return h+none;
  return h+'<div class="sr-list">'+list.slice(0,shown.max).map(function(s,i){return spoolCard(s,!!row,row,false,i)}).join("")+'</div>'+more(list.length)+stale;
}
// The app's ConfirmButton, in place: what it does and what stays,
// the way back first, and only the last button does it.
function confirmBox(title,body,button){return '<div class="sr-confirm" role="group" aria-labelledby="sr-sure"><h3 id="sr-sure">'+title+'</h3><p>'+body+'</p><div class="sr-line"><button class="sr-btn sr-btn--ghost" data-confirm="" data-k="keep">Cancel</button>'+button+'</div></div>'}
function setup(){
  var L=S.loadout,name=S.printerName||"your printer",h='<div class="sr-setup">';
  // An update is said here in full, at the top: nothing to open to read it.
  if(S.updateAvailable)h+='<section class="sr-panel sr-card" aria-labelledby="sr-update"><h2 id="sr-update">Spoolroom plugin '+esc(S.latest)+' is out</h2><p class="sr-desc" style="margin-bottom:0">Download it from Settings → Printers &amp; connections → OrcaSlicer on '+esc((S.url||"").replace(/^https?:\/\//,""))+', then install it here over this one (same file name).</p></section>';
  // Left: the printer and what it has loaded. Right: the file-name step,
  // presets and this computer. One column when the tab is narrow; the DOM
  // order is the reading order either way.
  h+='<div class="sr-setup-cols"><div class="sr-stack">';
  h+='<section class="sr-panel sr-card" aria-labelledby="sr-printer"><h2 id="sr-printer">Printer</h2><p class="sr-desc">Which Spoolroom printer the OrcaSlicer printer <strong>'+esc(S.printer||"")+'</strong> is. Prints sent from here come off the spools chosen in Print check.</p><div class="sr-line">'+printerSelect()+'</div></section>';
  if(S.srPrinterId!=null){
    h+='<section class="sr-panel sr-card" aria-labelledby="sr-loaded"><h2 id="sr-loaded">Loaded in '+esc(name)+'</h2><p class="sr-desc">What Spoolroom has in each tool or slot of the printer. These are the printer\'s places, not the slicer\'s filament numbers. A finished print sent from here updates them where the printer reports which tool fed each filament.</p>';
    var T=S.tools||[];
    if(T.length){h+='<div class="sr-slots">';
      T.forEach(function(t,i){var r=L&&L.rows[i];
        h+='<div class="sr-tool">'+(t.title?filmOf(t.spoolId,t.colorHex):swatch(40,"",null,!t.unknown))+'<div><span class="sr-sub">'+esc(t.label)+(t.title&&!t.confirmed?' · matched from the printer, not confirmed':'')+'</span><span class="t">'+esc(t.title||(t.unknown?(S.spoolsAt==null?"Your spools aren't loaded yet":"A spool not in this list"):"Empty"))+'</span>'+(t.title?'<span class="sr-sub">'+esc(leftText(t.amount))+(t.low?' · <span class="sr-low">low</span>':'')+'</span>':'');
        if(r)h+=picker({order:r.order,chosen:r.selected,none:"Keep as is",find:ui.find[r.slotOrTool],key:r.slotOrTool,what:r.label,k:"lslot-"+r.slotOrTool,row:"lslot",label:"Spool in "+r.label,note:"sr-sub"})+(r.source?'<span class="sr-sub">'+esc(r.source)+'</span>':'');
        h+='</div></div>'});
      h+='</div>'}
    if(L){if(L.note)h+='<p class="sr-note">'+esc(L.note)+'</p>';
      h+='<div class="sr-line"><button class="sr-btn sr-btn--ghost" id="loadout_cancel" data-k="lcancel">Cancel</button><button class="sr-btn sr-btn--primary" id="loadout_save" data-k="lsave"'+(S.loadoutBusy?' disabled':'')+'>'+(S.loadoutBusy?'Saving…':'Save loaded filament')+'</button></div>'}
    else h+='<div class="sr-line"><button class="sr-btn" id="loadout_open" data-k="lopen"'+(S.loadoutBusy?' disabled':'')+'>'+(S.loadoutBusy?'Reading…':'Change loaded filament')+'</button></div>';
    if(S.loadoutStatus)h+='<p class="sr-said" role="status">'+esc(S.loadoutStatus)+'</p>';
    h+='</section>';
  }
  h+='</div><div class="sr-stack">';
  var F=S.fileNameStep||{},on=F.on===true?'ok':F.on===false?'warn':'info';
  h+='<section class="sr-panel sr-card" aria-labelledby="sr-step"><h2 id="sr-step">Match prints by file name</h2><p class="sr-desc">For printers OrcaSlicer uploads to directly (Klipper with Moonraker, OctoPrint, a Snapmaker U1). OrcaSlicer only tells Spoolroom the name a file has on the printer through a step in the process settings. With it on, a finished print finds the spools you chose by that name. It reads the name only: it never changes the file and never stops a print.</p>'+
    '<p class="sr-state '+on+'">'+svg(ICON[on],18)+'<span><strong>'+(F.on===true?'On for this process preset.':F.on===false?'Off for this process preset.':'Not checked yet.')+'</strong>'+(F.on===true?'':' To turn it on: in Process, open Others, find Slicing Pipeline Plugin, tick <strong>'+esc(F.name||"")+'</strong>, then save the process preset.')+'</span></p>'+
    '<p class="sr-muted">Printers set to send a .gcode.3mf skip that step, so those prints are matched by you after they finish.</p></section>';
  h+='<section class="sr-panel sr-card" aria-labelledby="sr-presets"><h2 id="sr-presets">Filament presets from your spools</h2><p class="sr-desc">One OrcaSlicer filament preset for each filament on your shelf, with its color, type, price, density and temperatures. Each starts from a preset you already have for that material. They appear under <strong>_local/spoolroom</strong>.'+(S.presetsPossible>S.presetsPerRun?' Each press makes up to '+S.presetsPerRun+', then says how many are left.':'')+'</p>'+
    (ui.confirm==="presets"?confirmBox('Remove the Spoolroom presets?','This removes every filament preset under _local/spoolroom from OrcaSlicer. Your spools stay in Spoolroom, and you can make the presets again.','<button class="sr-btn sr-btn--danger" id="presets_remove" data-k="premoveyes">Remove presets</button>')
      :'<div class="sr-line"><button class="sr-btn" id="presets_sync" data-k="psync"'+(S.presetsPossible?'':' disabled')+'>'+(S.presetsLeft?'Make the next '+Math.min(S.presetsLeft,S.presetsPerRun):S.presetsPossible>S.presetsPerRun?'Make or update presets':'Make or update '+S.presetsPossible+' preset'+(S.presetsPossible===1?'':'s'))+'</button><button class="sr-btn sr-btn--danger" data-confirm="presets" data-k="premove">Remove them</button></div>')+
    (S.presetsStatus?'<p class="sr-said" role="status">'+esc(S.presetsStatus)+'</p>':'')+'</section>';
  h+='<section class="sr-panel sr-card" aria-labelledby="sr-computer"><h2 id="sr-computer">This computer</h2><p class="sr-desc">Connected as <strong>'+esc(S.label||"this computer")+'</strong>. Disconnecting stops the print check here; your shelf and prints stay in Spoolroom.</p>'+
    // A copy installed from a renamed file shows as a second Spoolroom tab;
    // a connection that could not be saved asks for a code at the next start.
    (S.renamedCopy?'<p class="sr-note">This is a second copy of the Spoolroom plugin, installed from a renamed file. It uses this computer\'s connection. Keep one: delete the extra Spoolroom in OrcaSlicer\'s Plugins window.</p>':'')+
    (S.saveFailed?'<p class="sr-note">This computer wouldn\'t let Spoolroom save the connection, so OrcaSlicer will ask for a code again next time it starts.</p>':'')+
    (ui.confirm==="off"?confirmBox('Disconnect this computer?','You need a new code to connect it again.','<button class="sr-btn sr-btn--danger" id="forget" data-k="offyes">Disconnect</button>')
      :(ui.leaving?'<p class="sr-said" role="status" tabindex="-1" data-k="leaving">'+(ui.leaving>0?'Disconnecting…':'Still connected. Try again.')+'</p>':'')+
        (ui.leaving>0?'':'<div class="sr-line"><button class="sr-btn sr-btn--danger" data-confirm="off" data-k="off">Disconnect this computer</button></div>'))+'</section>';
  h+='</div></div>';
  h+='<section class="sr-panel sr-card" aria-labelledby="sr-how"><h2 id="sr-how">How Spoolroom works in OrcaSlicer</h2><ol class="sr-flow"><li><h3>Slice</h3><p>The plugin reads how many grams each filament takes from the sliced file.</p></li><li><h3>Check</h3><p>Each filament gets a spool: the one loaded in your printer, or your choice. You see if it is enough.</p></li><li><h3>Send</h3><p>Your choices go to Spoolroom as the queued print. The plugin never stops or changes a print.</p></li><li><h3>Finish</h3><p>The watcher sees the print end, and Spoolroom takes the grams off the spools you chose.</p></li></ol></section>';
  return h+'</div>';
}
function connect(){
  var again=S.connection==="expired";
  return '<div class="sr-card sr-connect"><h2>'+(again?'Connect Spoolroom again':'Connect Spoolroom')+'</h2>'+
    '<p>'+(again?'Spoolroom no longer accepts this computer\'s connection: it expired or was removed in Settings. Make a new code to check filament again.':'Connect this computer to your shelf, then every slice is checked against your spools.')+'</p>'+
    '<ol><li>In Spoolroom on the web, open <strong>Settings → Printers &amp; connections → OrcaSlicer</strong>.</li><li>Choose <strong>Connect OrcaSlicer</strong> and type the code here.</li></ol>'+
    '<div class="sr-code"><input class="sr-input" data-k="code" maxlength="9" placeholder="XXXX-XXXX" autocomplete="off" autocapitalize="characters" spellcheck="false" aria-label="Connection code" value="'+esc(ui.code||"")+'"><button class="sr-btn sr-btn--primary" id="connect" data-k="connect"'+(S.busy?' disabled':'')+'>'+(S.busy?'Connecting…':'Connect')+'</button></div>'+
    (S.pairingConflict&&!again?'<p class="sr-note">Older copies of the Spoolroom plugin on this computer were connected separately, maybe to different workspaces, so this one didn\'t choose between them. Make a code in the workspace you want and type it here. Then keep one Spoolroom: delete the others in OrcaSlicer\'s Plugins window.</p>':'')+
    (S.message?'<p class="sr-note" role="status">'+esc(S.message)+'</p>':'')+
    '<p class="sr-fine">The plugin never changes how much is on a spool and never controls a printer. The spools you choose here are counted when the print finishes.</p></div>';
}
function render(force){
  // The dock asked to review a filament: Print check, that row in view.
  if(S.focus&&S.focus.seq!==ui.seen){ui.seen=S.focus.seq;if(S.focus.slot!=null){ui.view="check";ui.pick=null;ui.mark=S.focus.slot;ui.markWhy="review";ui.scroll=S.focus.slot}}
  if(ui.mark!=null&&!rowOf(ui.mark))ui.mark=null;
  // Not connected: what was open, asked or searched goes with the connection
  // that ended, so connecting again opens on Print check. A code is used once.
  if(S.connected)ui.code="";
  else Object.assign(ui,{view:"check",q:"",mat:"",sort:"name",pick:null,mark:null,scroll:null,to:null,confirm:null,leaving:0,told:false,find:Object.create(null)});
  var key=drawn([S,ui]);if(!force&&key===last)return;last=key;
  var a=document.getElementById("sr"),act=document.activeElement,f=act&&act.dataset?act.dataset.k:null,sel=f&&act.selectionStart!=null?[act.selectionStart,act.selectionEnd]:null,h="";
  if(ui.to){f=ui.to;sel=null;ui.to=null}
  var on=S.connected;
  h+='<div class="sr-head"><div class="sr-brand">'+MARK+'<h1>Spool<i>room</i></h1><span>'+esc(on?(S.label||"Connected"):"Not connected")+'</span></div>';
  if(on)h+='<div class="sr-actions"><span class="sr-fresh">'+(S.spoolsAt==null?(S.shelfUnreadable?'Spools not loaded':S.offline?'Offline · spools not loaded':'Loading your spools…'):(S.shelfUnreadable?'Not updated · spools from ':S.offline?'Offline · spools from ':'Updated ')+esc(S.updatedAgo||"just now"))+'</span><button class="sr-btn" id="refresh" data-k="refresh"'+(S.busy?' disabled':'')+'>'+(S.busy?'Refreshing…':'Refresh')+'</button><button class="sr-btn sr-btn--ghost" id="panel" data-k="panel" title="A compact check in Prepare and Preview">Show beside 3D view</button></div>';
  h+='</div>';
  if(!on)h+=connect();
  else{
    var C=S.check,v=ui.view;
    // One tab stop for the three (the chosen one); arrows, Home and End move
    // between them and open the one they land on (the keydown handler).
    function tab(k,label,extra){var on=v===k;return '<button class="sr-tab" role="tab" id="sr-tab-'+k+'"'+(on?' aria-controls="sr-view"':'')+' tabindex="'+(on?0:-1)+'" data-view="'+k+'" data-k="tab-'+k+'" aria-selected="'+on+'">'+label+(extra||"")+'</button>'}
    h+='<div class="sr-tabs" role="tablist" aria-label="Spoolroom">'+tab("check","Print check",C.count?'<span class="sr-count '+(C.tone==="bad"?"bad":"warn")+'">'+C.count+'<span class="sr-vh"> to review</span></span>':"")+tab("shelf","Shelf")+tab("setup","Setup",S.updateAvailable?'<span class="sr-count">Update</span>':"")+'</div>';
    if(S.message&&C.state!=="unreadable"&&!S.offline)h+='<p class="sr-note sr-msg" role="status">'+esc(S.message)+'</p>';
    h+='<div role="tabpanel" id="sr-view" aria-labelledby="sr-tab-'+v+'">'+(v==="shelf"?shelf():v==="setup"?setup():check())+'</div>';
  }
  h+='<div class="sr-foot"><span>Spoolroom for OrcaSlicer '+esc(S.version)+'</span><span>'+esc((S.url||"").replace(/^https?:\/\//,""))+'</span></div>';
  a.innerHTML=h;
  // Every control carries data-k, so the keyboard keeps its place across a
  // re-render; a row asked for takes focus once and is scrolled into view.
  var el=null;
  if(ui.scroll!=null){el=document.getElementById("row-"+ui.scroll);ui.scroll=null;if(el){el.scrollIntoView({block:"center"});var b=el.querySelector("[data-k^=act-],[data-k^=pick-]");(b||el).focus()}}
  else if(f){el=byKey(a,f);if(el){el.focus({preventScroll:true});if(sel){try{el.setSelectionRange(sel[0],sel[1])}catch(e){}}}}
}
// A code works once: busy from the first press, not from the next state.
function join(){var c=(ui.code||"").trim();if(!c||S.busy)return;S.busy=true;send({type:"connect",code:c});render()}
function go(view){ui.view=view;ui.confirm=null;if(view!=="shelf")ui.pick=null;if(view!=="check")ui.mark=null;render()}
// A confirm opens on its way back, and closing it returns to its button.
function sure(what){if(what==="off")ui.leaving=0;ui.to=what?"keep":ui.confirm==="presets"?"premove":"off";ui.confirm=what||null;render()}
document.addEventListener("click",function(e){
  if(e.target.closest("summary")){ui.told=!ui.told;last=drawn([S,ui]);return}
  var t=e.target.closest("button");if(!t)return;var d=t.dataset;
  if(d.view){if(d.view==="check"&&ui.pick!=null){ui.mark=ui.pick;ui.markWhy="review";ui.scroll=ui.pick}go(d.view)}
  else if(d.review){var n=Number(d.review);ui.mark=n;ui.markWhy="review";ui.scroll=n;render(true)}
  else if(d.pick){ui.pick=Number(d.pick);ui.view="shelf";ui.q="";ui.mat="";ui.sort="name";render();var s=document.querySelector(".sr-search");if(s)s.focus()}
  else if(d.choose){var slot=ui.pick;ui.pick=null;ui.view="check";ui.mark=slot;ui.markWhy="updated";ui.scroll=slot;send({type:"assign",slot:slot,spoolId:Number(d.choose)});render()}
  else if(d.clear){var c=Number(d.clear);ui.pick=null;ui.view="check";ui.mark=c;ui.markWhy="updated";ui.scroll=c;send({type:"assign",slot:c,spoolId:null});render()}
  else if(d.accept){ui.mark=Number(d.accept);ui.markWhy="updated";send({type:"assign",slot:Number(d.accept),spoolId:Number(d.spool)})}
  else if(d.all){ui.q="";ui.mat="";ui.to="q";render()}
  else if(d.mat!=null){ui.mat=d.mat;render()}
  else if(d.confirm!=null)sure(d.confirm)
  else if(d.msg)send({type:d.msg})
  else if(t.id==="connect")join();
  // The question closes at once and a line takes the keyboard, so a second
  // press or a held Enter finds no button. Setup stays until the answer.
  else if(t.id==="forget"){send({type:t.id});ui.confirm=null;ui.leaving=1;waited=0;ui.to="leaving";render()}
  else if(t.id==="presets_remove"){send({type:t.id});sure(null)}
  else if(t.id==="more"){shown.from=shown.max;shown.max+=STEP;render(true);var c=document.getElementById("sr-from");if(c)c.focus()}
  else if(t.id){if(t.id==="loadout_open")ui.find=Object.create(null);send({type:t.id})}
});
document.addEventListener("input",function(e){var k=e.target.dataset&&e.target.dataset.k;if(k==="q"){ui.q=e.target.value;render()}else if(e.target.dataset&&e.target.dataset.find!=null){ui.find[e.target.dataset.find]=e.target.value;render()}else if(k==="code"){ui.code=e.target.value}});
document.addEventListener("change",function(e){var t=e.target,d=t.dataset||{};
  if(d.k==="sort"){ui.sort=t.value;render()}
  else if(d.k==="srprinter")send({type:"srprinter",printerId:t.value?Number(t.value):null});
  else if(d.lslot!=null){delete ui.find[d.lslot];send({type:"loadout_pick",slotOrTool:d.lslot,spoolId:t.value?Number(t.value):null})}});
var VIEWS=["check","shelf","setup"];
document.addEventListener("keydown",function(e){var d=e.target.dataset||{};
  if(e.target.getAttribute&&e.target.getAttribute("role")==="tab"){
    var i=VIEWS.indexOf(ui.view),n={ArrowRight:i+1,ArrowLeft:i+2,Home:0,End:2}[e.key];
    if(n!=null){e.preventDefault();var to=VIEWS[n%3];if(to==="check"&&ui.pick!=null){ui.mark=ui.pick;ui.markWhy="review"}go(to);var t=byKey(document,"tab-"+to);if(t)t.focus();return}}
  if(e.key==="Enter"&&d.k==="code")join();
  else if(e.key==="Escape"&&ui.view==="setup"&&ui.confirm)sure(null);
  else if(e.key==="Escape"&&ui.view==="shelf"&&ui.pick!=null){ui.mark=ui.pick;ui.markWhy="review";ui.scroll=ui.pick;go("check")}});
orca.onMessage(function(d){if(d&&d.type==="state"){if(!fill(d)){send({type:"poll"});return}
  // A disconnect takes well under a second. Five polls on, a state that says
  // connected means it did not happen. With no state, nothing is known.
  if(d.connected&&ui.leaving>0&&waited>=5)ui.leaving=-1;
  S=d;render()}});
send({type:"ready"});
// The wait is counted in polls, not by the clock, which runs on in sleep.
setInterval(function(){if(ui.leaving>0)waited++;send({type:"poll"})},2000);
})();
</script></body></html>""".replace("/*KIT_CSS*/", KIT_CSS).replace("/*KIT_JS*/", KIT_JS).replace(
    "/*LISTS_JS*/", LISTS_JS).replace("/*PICKER_JS*/", PICKER_JS)


# The tab's icon: the app's small mark, in the colors it has on a dark ground.
# OrcaSlicer draws it at 20 DIP on its tab bar, which is dark in both themes
# (teal when selected), and recolors only a list of its own colors in an SVG;
# neither of these is on it. Paths, strokes and transforms only: its SVG reader
# knows no filter, mask or CSS variable.
ICON_SVG = (
    '<svg xmlns="http://www.w3.org/2000/svg" width="20" height="20" viewBox="0 0 16 16">'
    '<g fill="none" stroke-width="2" stroke-linecap="round" stroke-linejoin="round">'
    '<path d="M2 9V5A3 3 0 0 1 5 2H9" stroke="#F45999"/>'
    '<path d="M2 9V5A3 3 0 0 1 5 2H9" stroke="#F45999" transform="rotate(180 8 8)"/>'
    '<path d="M2 14Q3 11 7 11H9.5A1.5 1.5 0 0 0 9.5 8H6.5A1.5 1.5 0 0 1 6.5 5H9Q13 5 14 2" stroke="#FFF4DE"/>'
    '</g></svg>'
)
# OrcaSlicer keeps a drawn icon by its path until it closes, so a changed
# drawing needs a new name to show at once after an update. The name before it
# is what there is to fall back on when the new file can't be written.
ICON_FILE = "spoolroom-mark.svg"
OLD_ICON_FILE = "spoolroom-icon.svg"


def write_icon(folder: Optional[str]) -> str:
    """The icon's path in `folder`, for get_icon(), which needs a file and has
    none beside a single-file plugin. Written when it is missing or differs. When
    it can't be: the icon already there, or "" for none."""
    if not folder:
        return ""
    path, want = os.path.join(folder, ICON_FILE), ICON_SVG.encode("utf-8")
    try:
        with open(path, "rb") as handle:
            if handle.read() == want:
                return path
    except OSError:
        pass
    try:
        _write_file(path, lambda handle: handle.write(want), mode="wb")
        return path
    except OSError:
        old = (path, os.path.join(folder, OLD_ICON_FILE))
        return next((p for p in old if os.path.isfile(p)), "")


# The compact check beside the 3D view (a dock panel, Prepare and Preview).
PANEL_HTML = r"""<!doctype html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width"><meta name="color-scheme" content="light dark">
<style>
/*KIT_CSS*/
/* The dock panel beside the 3D view: one status, the most important issue,
   one next action. The tab's own parts and the same result, closer together;
   never the shelf or setup. */
#sr{padding:.5rem .5rem .75rem}
.sr-status{gap:.1875rem .625rem;padding:.75rem}
.sr-status>svg{width:1.75rem;height:1.75rem;padding:.375rem;border-radius:.5rem}
#sr .sr-status h2{font-size:var(--text-body)}
#sr .sr-status p{font-size:var(--text-meta);line-height:1.4}
.sr-fix{display:grid;gap:.5rem;margin-top:.75rem;padding:.75rem}
.sr-fix b,.sr-fix .t{font-weight:600}
.sr-fix>.sr-btn{width:100%}
#sr .sr-fix .sr-sub{font-size:var(--text-meta)}
.sr-list{margin-top:.75rem}
#sr .sr-line{appearance:none;display:grid;grid-template-columns:1.75rem minmax(0,1fr) auto;gap:.25rem .5rem;align-items:start;width:100%;min-height:3.5rem;margin:0;padding:.625rem .75rem;border-width:0;border-radius:0;background:none;color:var(--color-ink);font:400 var(--text-meta)/1.35 var(--font-sans);text-align:left;box-shadow:none;filter:none;cursor:pointer;transition:background-color .15s}
#sr .sr-line+.sr-line{border-top:1px solid var(--color-border)}
#sr .sr-line:hover{background:color-mix(in srgb,var(--color-raised) 50%,transparent)}
#sr .sr-line:active{background:var(--color-overlay)}
#sr .sr-line:focus-visible{outline-offset:-2px}
#sr .sr-line.open{background:var(--color-raised)}
.sr-line.open{box-shadow:inset 2px 0 var(--color-accent)!important}
.sr-line .sr-num{display:grid;justify-items:center;gap:.1875rem;grid-row:span 2;line-height:1.35}
/* Two lines before a spool's name is cut, so its color name stays; the full name is its title. */
.sr-name{font-weight:500;overflow:hidden;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:2}
.sr-name.none{color:var(--color-ink-secondary)}
.sr-line .sr-v{white-space:nowrap}.sr-line .sr-v::first-letter{text-transform:uppercase}
.sr-line .sr-meter{grid-column:2/-1;margin-top:.0625rem}
.sr-cap{grid-column:2/-1;display:flex;flex-wrap:wrap;justify-content:space-between;gap:0 .5rem;font-size:var(--text-caption);color:var(--color-ink-secondary)}
/* A very narrow dock (large display scaling): the verdict goes under the spool's name. */
@media (max-width:15rem){#sr .sr-line{grid-template-columns:1.75rem minmax(0,1fr);padding-inline:.5rem}.sr-line .sr-num{grid-row:span 3}.sr-line .sr-v{white-space:normal}.sr-line :is(.sr-v,.sr-meter,.sr-cap){grid-column:2}.sr-status{grid-template-columns:minmax(0,1fr)}.sr-status>:not(svg,h2,.sr-total){grid-column:1}#sr .sr-btn{padding-inline:.5rem}}
</style></head><body><div id="sr"><p class="sr-vh" role="status">Loading…</p><div class="sr-card" style="padding:.75rem" aria-hidden="true"><span class="sr-bone" style="width:60%;height:1.125rem"></span><span class="sr-bone" style="margin-top:.625rem"></span><span class="sr-bone" style="width:75%;margin-top:.375rem"></span></div></div>
<script>
(function(){
var S=null,last="",open=null,find="";
/*KIT_JS*/
/*LISTS_JS*/
/*PICKER_JS*/
function rowOf(slot){var R=S.check.rows;for(var i=0;i<R.length;i++)if(R[i].slot===slot)return R[i];return null}
function render(){
  var key=drawn([S,open,find]);if(key===last)return;last=key;
  var el=document.getElementById("sr"),C=S.check,act=document.activeElement,f=act&&act.dataset?act.dataset.k:null,sel=f&&act.selectionStart!=null?[act.selectionStart,act.selectionEnd]:null,h="";
  // One status, from the same result as the tab.
  h+='<div class="sr-card sr-status '+esc(C.tone)+'" role="status">'+svg(ICON[C.tone])+'<h2>'+esc(C.headline)+'</h2><p>'+esc(C.detail)+'</p>';
  if(C.more)h+='<p>'+esc(C.more)+'</p>';
  if(S.offline&&S.message&&String(S.message).indexOf("Couldn't reach Spoolroom.")!==0)h+='<p>'+esc(S.message)+'</p>';
  var a=C.action,next="";
  // One main action at a time: with a filament open, it is that filament's.
  if(a&&a.kind==="review")next='<button class="sr-btn'+(open==null?' sr-btn--primary':'')+'" data-review="'+a.slot+'" data-k="next">'+esc(a.label)+'</button>';
  else if(a&&a.kind==="refresh")next='<button class="sr-btn sr-btn--primary" data-msg="refresh" data-k="next"'+(S.busy?' disabled':'')+'>'+(S.busy?'Trying again…':esc(a.label))+'</button>';
  else if(a&&(a.kind==="connect"||a.kind==="link"))next='<p>'+(a.kind==="connect"?'Open the Spoolroom tab to connect.':'Choose it on the Spoolroom tab, under Setup.')+'</p>';
  if(next)h+='<div class="sr-next">'+next+'</div>';
  h+='</div>';
  // The filament asked for, with its fix right here: OrcaSlicer has no call
  // to switch tabs, so the row is also waiting, marked, on the Spoolroom tab.
  var r=open!=null?rowOf(open):null;
  if(r){var I=r.issue,g=r.suggestion;
    h+='<div class="sr-card sr-fix"><div><span class="t">Filament '+r.slot+'</span><span class="sr-sub">Needs '+grams(r.grams)+(r.material?' of '+esc(r.material):'')+'</span></div>'+
      (I?(I.kind==="unassigned"||C.action&&C.action.slot===r.slot?'':'<div class="sr-sub">'+esc(I.reason)+'</div>'):'<div class="sr-sub">'+esc(r.verdict)+'</div>')+
      (g?'<div class="sr-sub">'+esc(g.label)+': '+esc(g.title)+', '+esc(leftText(g.amount))+'</div>':'')+
      (I&&(I.action.kind==="use"||I.action.kind==="confirm")?'<button class="sr-btn sr-btn--primary" data-accept="'+r.slot+'" data-spool="'+I.action.spoolId+'" data-k="act">'+esc(I.action.label)+'</button>':'')+
      picker({order:r.order,chosen:r.spoolId,none:r.spoolId!=null?"No spool":"Choose a spool…",find:find,key:r.slot,what:"filament "+r.slot,k:"pick",row:"slot",label:r.pickLabel+" for filament "+r.slot,note:"sr-sub"})+'<div class="sr-sub">Also marked on the Spoolroom tab, under Print check.</div></div>';
  }
  if(C.rows.length){h+='<div class="sr-list">';
    C.rows.forEach(function(r){var I=r.issue,cls=!I?"ok":I.kind==="unassigned"||I.kind==="unconfirmed"?"info":I.tone;
      h+='<button class="sr-line'+(r.slot===open?' open':'')+'" data-review="'+r.slot+'" data-k="row-'+r.slot+'" aria-label="Filament '+r.slot+': '+esc(r.verdict)+'. Review"><span class="sr-num">'+r.slot+swatch(26,r.color)+'</span>'+
        '<span class="sr-name'+(r.spoolTitle?'':' none')+'"'+(r.spoolTitle?' title="'+esc(r.spoolTitle)+'"':'')+'>'+esc(r.spoolTitle||(r.status==="unknown"?"Spool not read yet":"No spool chosen"))+'</span><span class="sr-v '+esc(cls)+'">'+esc(r.verdict.replace(/^(Enough|Estimate): /,""))+'</span>'+
        (r.spoolTitle?meter(r):'')+'<span class="sr-cap"><span>'+esc(r.spoolTitle?leftText(r.amount,true):(r.suggestion?r.suggestion.label:r.status==="unknown"?"":"Spoolroom asks after the print"))+'</span><span>needs '+grams(r.grams)+'</span></span></button>'});
    h+='</div>'}
  el.innerHTML=h;
  if(f){var k=byKey(el,f);if(k){k.focus({preventScroll:true});if(sel){try{k.setSelectionRange(sel[0],sel[1])}catch(e){}}}}
}
document.addEventListener("click",function(e){var t=e.target.closest("button");if(!t)return;var d=t.dataset;
  if(d.review){open=Number(d.review);find="";send({type:"review",slot:open});render();var s=document.querySelector("#sr select,#sr [data-k=act]");if(s)s.focus()}
  else if(d.accept)send({type:"assign",slot:Number(d.accept),spoolId:Number(d.spool)});
  else if(d.msg)send({type:d.msg})});
document.addEventListener("input",function(e){var t=e.target;if(t.dataset&&t.dataset.find!=null){find=t.value;render()}});
document.addEventListener("change",function(e){var t=e.target;if(t.dataset&&t.dataset.slot){find="";send({type:"assign",slot:Number(t.dataset.slot),spoolId:t.value?Number(t.value):null})}});
orca.onMessage(function(d){if(d&&d.type==="state"){if(!fill(d)){send({type:"poll"});return}S=d;if(open!=null&&!rowOf(open))open=null;render()}});
send({type:"ready"});
setInterval(function(){send({type:"poll"})},2000);
})();
</script></body></html>""".replace("/*KIT_CSS*/", KIT_CSS).replace("/*KIT_JS*/", KIT_JS).replace(
    "/*LISTS_JS*/", LISTS_JS).replace("/*PICKER_JS*/", PICKER_JS)


# ---------------------------------------------------------------------------
# OrcaSlicer glue
# ---------------------------------------------------------------------------

try:  # The orca module exists only inside OrcaSlicer; the tests import without it.
    import orca  # type: ignore
except ImportError:  # pragma: no cover - outside OrcaSlicer
    orca = None  # type: ignore


def _first(value: Any) -> Any:
    if isinstance(value, (list, tuple)):
        return value[0] if value else None
    if isinstance(value, str) and ";" in value:
        return value.split(";")[0]
    return value


def _nth(value: Any, index: int) -> Any:
    if isinstance(value, (list, tuple)):
        return value[index] if index < len(value) else None
    if isinstance(value, str) and ";" in value:
        parts = value.split(";")
        return parts[index] if index < len(parts) else None
    return value if index == 0 else None


def read_presets() -> tuple[str, list[dict]]:
    """The current printer preset's name and, per filament slot, its preset
    name, color and material. Best effort: anything the host does not answer
    is left blank, never guessed."""
    try:
        bundle = orca.host.preset_bundle()
    except Exception:  # noqa: BLE001
        return "", []
    printer = ""
    try:
        p = bundle.current_printer_preset()
        printer = getattr(p, "name", None) or str(p or "")
    except Exception:  # noqa: BLE001
        pass
    names: list = []
    try:
        names = list(bundle.current_filament_preset_names())
    except Exception:  # noqa: BLE001
        pass
    colors = materials = None
    try:
        colors = bundle.full_config_value("filament_colour")
        materials = bundle.full_config_value("filament_type")
    except Exception:  # noqa: BLE001
        pass
    presets: list = []
    try:
        presets = list(bundle.current_filament_presets())
    except Exception:  # noqa: BLE001
        pass
    slots = []
    for i, name in enumerate(names):
        color = _nth(colors, i)
        material = _nth(materials, i)
        preset = presets[i] if i < len(presets) else None
        if preset is not None:
            try:
                color = color or _first(preset.config_value("filament_colour"))
                material = material or _first(preset.config_value("filament_type"))
            except Exception:  # noqa: BLE001
                pass
        slots.append({"slot": i + 1, "name": name, "color": color, "material": material})
    return printer, slots


HOST_MESSAGES = ("panel", "presets_sync", "presets_remove")


def handle_page_message(ctl: "Controller", data: Any, run: Callable = lambda fn, *args: fn(*args)) -> Optional[str]:
    """What a message from the tab or the panel does to the controller.
    `run` starts network work (a thread inside OrcaSlicer; inline in tests).
    Returns the message's type when it is OrcaSlicer's to do (HOST_MESSAGES),
    else None. "ready" and "poll" only ask for the snapshot: the glue reads
    the presets for them."""
    data = data if isinstance(data, dict) else {}
    kind = data.get("type")

    def number(key: str) -> Optional[int]:
        try:
            return int(data.get(key)) if data.get(key) not in (None, "") else None
        except (TypeError, ValueError):
            return None

    if kind in HOST_MESSAGES:
        return kind
    if kind == "connect":
        run(ctl.connect, str(data.get("code") or ""))
    elif kind == "refresh":
        run(ctl.refresh_spools)
    elif kind == "forget":
        ctl.forget()
    elif kind == "confirm_picks":
        ctl.confirm_picks()
    elif kind == "assign" and number("slot") is not None:
        ctl.assign(number("slot"), number("spoolId"))
    elif kind == "accept_all":
        ctl.accept_suggestions()
    elif kind == "review":
        ctl.review(number("slot"))
    elif kind == "srprinter":
        run(ctl.set_spoolroom_printer, number("printerId"))
    elif kind == "loadout_open":
        run(ctl.open_loadout)
    elif kind == "loadout_pick":
        ctl.pick_loadout(str(data.get("slotOrTool") or ""), number("spoolId"))
    elif kind == "loadout_cancel":
        ctl.cancel_loadout()
    elif kind == "loadout_save":
        run(ctl.save_loadout)
    return None


def _enum_name(value: Any) -> str:
    """"GCodeExportFinished" from OrcaSlicer's LifecycleEvent.GCodeExportFinished
    (and "Ok" from LifecycleEvtCode.Ok); "" for none."""
    if value is None:
        return ""
    return str(getattr(value, "name", "") or str(value).rsplit(".", 1)[-1])


def _background(fn: Callable, *args: Any) -> None:
    threading.Thread(target=fn, args=args, daemon=True, name="spoolroom").start()


if orca is not None:  # pragma: no cover - runs only inside OrcaSlicer

    _controller: Optional[Controller] = None

    def controller() -> Controller:
        global _controller
        if _controller is None:
            folder = None
            try:
                # This copy's own folder; Controller keeps the state in
                # state_folder() of it (plugin_data/spoolroom_any for any
                # local install).
                folder = str(orca.host.plugin.storage())
            except Exception:  # noqa: BLE001 - a Hub install signed out of Orca Cloud: nothing is kept
                folder = None
            _controller = Controller(folder, plan_timer=threading.Timer)
        return _controller

    def _notify(verdicts: list) -> None:
        text, level = summary_line(verdicts)
        if not text:
            return
        try:
            lvl = orca.host.ui.NotificationLevel
            orca.host.ui.push_notification(
                lvl.WarningNotificationLevel if level == "warning" else lvl.RegularNotificationLevel,
                text,
            )
        except Exception:  # noqa: BLE001 - a missed notification still leaves the tab current
            pass

    def _data_dir() -> str:
        """OrcaSlicer's data folder: this file sits in <data_dir>/orca_plugins/."""
        parts = os.path.abspath(__file__).replace("\\", "/").split("/")
        if "orca_plugins" not in parts:
            raise RuntimeError("Install the Spoolroom plugin as a local OrcaSlicer plugin first.")
        return "/".join(parts[: parts.index("orca_plugins")])

    def _bundle_dir(bundle) -> str:
        """The bundle folder under this OrcaSlicer user's presets."""
        for collection in (bundle.filaments, bundle.prints, bundle.printers):
            for index in range(collection.size()):
                parts = os.path.normpath(collection.preset(index).file or "").replace("\\", "/").split("/")
                if "user" in parts and parts.index("user") + 1 < len(parts):
                    folder = parts[parts.index("user") + 1]
                    return os.path.join(_data_dir(), "user", folder, "_local", PRESET_BUNDLE_ID)
        return os.path.join(_data_dir(), "user", "default", "_local", PRESET_BUNDLE_ID)

    def _parent_for(bundle, material: Any) -> Optional[str]:
        """The preset a Spoolroom preset inherits: one of this printer's
        current filament presets of the same material family, else a system
        "Generic <material>" preset, else none (make_presets says what then)."""
        family = material_family(material)
        if not family:
            return None
        own = f"_local/{PRESET_BUNDLE_ID}/"
        try:
            for preset in bundle.current_filament_presets():
                name = getattr(preset, "name", "") or ""
                if preset is not None and not name.startswith(own):
                    if material_family(_first(preset.config_value("filament_type"))) == family:
                        return name
        except Exception:  # noqa: BLE001
            pass
        coll = bundle.filaments
        generic = None
        for index in range(coll.size()):
            name = coll.preset(index).name or ""
            if name.startswith(own):
                continue
            if name.lower().startswith(f"generic {family.lower()}"):
                if name.lower() == f"generic {family.lower()}":
                    return name
                generic = generic or name
        return generic

    def sync_presets() -> None:
        """Write presets for filaments with a spool in use, up to
        PRESETS_PER_RUN a press, and load them.
        UI thread (reload_local marshals itself, but presets are read here)."""
        ctl = controller()
        folder, mended = "", None
        try:
            spools = ctl.spools_for_presets()
            bundle = orca.host.preset_bundle()
            folder = _bundle_dir(bundle)
            mended = mend_preset_state(folder)
            text, left = make_presets(folder, spools, lambda material: _parent_for(bundle, material))
            orca.host.preset.bundles.reload_local(PRESET_BUNDLE_ID)
            ctl.presets_status, ctl.presets_left = text + mended_words(folder, mended), left
        except Exception as err:  # noqa: BLE001 - shown on the tab, nothing half-done stays hidden
            words = mended_words(folder, mended)
            ctl.presets_status = f"Couldn't make the presets: {err}" + (f".{words}" if words else "")
            if getattr(err, "code", None) == "shelf_unread":
                # Taking up another copy's connection dropped the shelf, and
                # nothing else reads the new one until the tab opens again.
                _background(ctl.resume)

    def unsync_presets() -> None:
        ctl = controller()
        folder, mended = "", None
        try:
            bundle = orca.host.preset_bundle()
            folder = _bundle_dir(bundle)
            mended = mend_preset_state(folder)
            removed = remove_preset_bundle(folder)
            orca.host.preset.bundles.reload_local(PRESET_BUNDLE_ID)
            ctl.presets_left = 0
            ctl.presets_status = f"Removed {plural_text(removed, 'Spoolroom preset')}." + mended_words(folder, mended)
        except Exception as err:  # noqa: BLE001
            words = mended_words(folder, mended)
            ctl.presets_status = f"Couldn't remove the presets: {err}" + (f".{words}" if words else "")

    def _notify_text(text: str) -> None:
        try:
            lvl = orca.host.ui.NotificationLevel
            orca.host.ui.push_notification(lvl.SeriousWarningNotificationLevel, text)
        except Exception:  # noqa: BLE001 - the tab still shows the same check
            pass

    def _file_name_step_on() -> Optional[bool]:
        """Whether the selected process preset lists the file-name step
        (slicing_pipeline_plugin holds capability names). None when
        OrcaSlicer can't be asked."""
        try:
            value = orca.host.preset_bundle().full_config_value("slicing_pipeline_plugin")
        except Exception:  # noqa: BLE001 - an older OrcaSlicer, or no preset yet
            return None
        if isinstance(value, str):
            value = [v for v in re.split(r"[;\n]", value) if v.strip()]
        names = [str(v).strip().strip('"') for v in (value or [])]
        return any(n == FILE_NAME_STEP or n.endswith("/" + FILE_NAME_STEP) for n in names)

    def handle_message(data) -> dict:
        """One handler for the tab and the panel; always on the UI thread
        (presets are read here, never on a worker). Returns the snapshot."""
        ctl = controller()
        kind = (data or {}).get("type")
        if kind in ("ready", "poll"):
            if ctl.set_presets(*read_presets()):
                # A new preset: nothing is "loaded" until this match answers.
                _background(ctl.refresh_loadout)
            if kind == "ready":
                # Reads the file again first: another copy may have
                # connected or disconnected since this one started.
                _background(ctl.resume)
            ctl.set_file_name_step(_file_name_step_on())
        host = handle_page_message(ctl, data, _background)
        if host == "panel":
            open_panel()
        elif host == "presets_sync":
            sync_presets()
        elif host == "presets_remove":
            unsync_presets()
        return ctl.page_state(data)

    _panel = None

    def open_panel() -> None:
        """Show the panel beside the 3D view, reusing it if it is open:
        creating another would open a second one. UI thread only."""
        global _panel
        try:
            if _panel is not None and _panel.is_open():
                _panel.show()
                return
        except Exception:  # noqa: BLE001 - a stale handle: make a new one
            _panel = None

        def on_panel_message(data):
            if _panel is not None:
                _panel.post(handle_message(data))

        def on_panel_close():
            global _panel
            _panel = None

        _panel = orca.host.ui.create_dock_panel(
            html=PANEL_HTML,
            title="Spoolroom",
            width=300,
            height=420,
            on_message=on_panel_message,
            on_close=on_panel_close,
            dock="right",
        )

    class SpoolroomPanelScript(orca.script.ScriptPluginCapabilityBase):
        """The plugin menu's "Spoolroom: check beside the 3D view"."""

        def get_name(self):
            return "Spoolroom: check beside the 3D view"

        def execute(self):
            open_panel()
            return orca.ExecutionResult.success("")

    class SpoolroomFileName(orca.slicing.SlicingPipelineCapabilityBase):
        """Learns the name a print host upload has on the printer. Listed
        under Process > Others > Slicing Pipeline Plugin; the member turns it
        on. Reads ctx.output_name and nothing else: it never opens or edits
        the G-code, and never returns a failure, so it cannot stop an export
        or an upload."""

        def get_name(self):
            return FILE_NAME_STEP

        def execute(self, ctx):
            try:
                if ctx.step == orca.slicing.Step.psGCodePostProcess:
                    controller().note_upload(ctx.gcode_path, ctx.host, ctx.output_name)
                    return orca.ExecutionResult.success("")
            except Exception:  # noqa: BLE001 - a name not learned leaves the print for the member
                pass
            return orca.ExecutionResult.skipped("")

    class SpoolroomPage(orca.pages.PagesPluginCapabilityBase):
        def get_name(self):
            return "Spoolroom"

        def get_ui(self):
            return PAGE_HTML

        def get_icon(self):
            return write_icon(controller().folder)

        def on_message(self, data):
            self.post_message(handle_message(data))

        def on_lifecycle_event(self, event, ctx):
            # Any thread OrcaSlicer fires from (the slicing worker, a send
            # job's thread): state changes here, everything else off it. The
            # host UI is never called from this thread.
            ctl = controller()
            actions = ctl.handle_event(
                _enum_name(event),
                name=getattr(ctx, "name", ""),
                code=_enum_name(getattr(ctx, "code", None)) or "Ok",
                msg=getattr(ctx, "msg", ""),
                device_id=getattr(ctx, "device_id", ""),
                job_id=getattr(ctx, "job_id", ""),
                source=getattr(ctx, "source", ""),
            )
            for action in actions:
                if action[0] == "read_slice":

                    def work(path=action[1], seq=action[2]):
                        if ctl.state.token and ctl.spools_at is None:
                            ctl.refresh_spools()
                        _notify(ctl.take_slice(path, seq))

                    # A file read can prompt: never on the slicing worker.
                    _background(work)
                elif action[0] == "warn":
                    # OrcaSlicer gives an event no way to stop a send: a
                    # warning, never a gate.
                    _background(_notify_text, action[1])
                elif action[0] == "push_plan":
                    _background(ctl.sync_plan, True, action[1])

    @orca.plugin
    class SpoolroomPlugin(orca.base):
        def register_capabilities(self):
            orca.request_permissions(network_http=[BASE_URL], threading=True)
            orca.register_capability(SpoolroomPage)
            orca.register_capability(SpoolroomFileName)
            orca.register_capability(SpoolroomPanelScript)
