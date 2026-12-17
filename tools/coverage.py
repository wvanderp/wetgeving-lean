"""Report which APV articles have a Lean formalization.

Convention: a Lean declaration belongs to an article when its name starts with
`art<hoofdstuk>_<nummer>`, e.g. `art2_29_lid1_inrichtingGesloten` -> 2:29, `art2_10a_...` -> 2:10a.

Usage:  python -I tools/coverage.py      (writes COVERAGE.md)
"""
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
DECL = re.compile(r"^\s*(?:theorem|def|structure|inductive|abbrev|instance\s*:\s*\w+)\s+(art(\d+)_(\d+[a-z]?)\w*)", re.M)


def main():
    artikelen = json.loads((ROOT / "bron" / "artikelen.json").read_text(encoding="utf-8"))
    found = {}
    for f in sorted((ROOT / "ApvNissewaard").rglob("*.lean")):
        rel = f.relative_to(ROOT).as_posix()
        for m in DECL.finditer(f.read_text(encoding="utf-8")):
            found.setdefault(f"{m.group(2)}:{m.group(3)}", set()).add(rel)

    actief = [a for a in artikelen if not a["vervallen"]]
    done = [a for a in actief if a["id"] in found]
    lines = ["# Dekking", "", "_Gegenereerd door `tools/coverage.py`._", "",
             f"**{len(done)} / {len(actief)}** geldende artikelen hebben een formalisering "
             f"({len(artikelen) - len(actief)} vervallen artikelen tellen niet mee).", ""]
    per_h = {}
    for a in actief:
        per_h.setdefault(a["hoofdstuk"], []).append(a)
    lines += ["| Hoofdstuk | Gedaan | Totaal |", "|---|---|---|"]
    for h, items in per_h.items():
        lines.append(f"| {h} | {sum(a['id'] in found for a in items)} | {len(items)} |")
    lines += ["", "## Per artikel", "", "| Artikel | Titel | Lean |", "|---|---|---|"]
    for a in actief:
        where = ", ".join(f"`{p}`" for p in sorted(found.get(a["id"], ()))) or ""
        lines.append(f"| {a['id']} | {a['titel']} | {'✅ ' + where if where else '⬜'} |")
    (ROOT / "COVERAGE.md").write_text("\n".join(lines) + "\n", encoding="utf-8")
    print(f"{len(done)}/{len(actief)} artikelen geformaliseerd")


if __name__ == "__main__":
    main()
