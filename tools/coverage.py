"""Report which APV articles have a Lean formalization.

Convention: a Lean declaration belongs to an article when its name starts with
`art<hoofdstuk>_<nummer>`, e.g. `art2_29_lid1_inrichtingGesloten` -> 2:29.
A duplicate source number uses `_<occurrence>_`, e.g. `art2_38a_2_lid1` -> 2:38a#2.

Usage:  python -I tools/coverage.py      (writes COVERAGE.md)
"""
import json
import pathlib
import re

ROOT = pathlib.Path(__file__).resolve().parent.parent
DECL = re.compile(
    r"^\s*(?:theorem|def|structure|inductive|abbrev)\s+art(\d+)_(\d+[a-z]?)(?:_(\d+)(?=_))?(?=_|\s|$)",
    re.M,
)


def main():
    artikelen = json.loads((ROOT / "bron" / "artikelen.json").read_text(encoding="utf-8"))
    found = {}
    for f in sorted((ROOT / "ApvNissewaard").rglob("*.lean")):
        rel = f.relative_to(ROOT).as_posix()
        for m in DECL.finditer(f.read_text(encoding="utf-8")):
            article = f"{m[1]}:{m[2]}" + (f"#{m[3]}" if m[3] else "")
            found.setdefault(article, set()).add(rel)

    vervallen = {a["id"] for a in artikelen if a["vervallen"]}
    gereserveerd = {
        a["id"] for a in artikelen
        if a["hoofdstuk"] == "2" and a["tekst"].strip().lower() == "[gereserveerd]"
    }
    actief = [a for a in artikelen if a["id"] not in vervallen | gereserveerd]
    done = [a for a in actief if a["id"] in found]
    lines = ["# Dekking", "", "_Gegenereerd door `tools/coverage.py`._", "",
             f"**{len(done)} / {len(actief)}** geldende artikelen hebben een formalisering "
             f"({len(vervallen)} vervallen en {len(gereserveerd)} gereserveerde artikelen tellen niet mee).", ""]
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
