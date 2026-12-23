"""Haal de tekst van een lokale regeling uit de officiële CVDR-XML van lokaleregelgeving.overheid.nl.

Gebruik:  python3 -I tools/bron_cvdr.py <map van de regeling>/bron/CVDR….xml

Schrijft naast de XML:
  artikelen.json   per artikel: nummer, hoofdstuk, paragraaf, titel, tekst
  artikelen.txt    de nummers van de niet-vervallen artikelen, voor `lake exe wetgeving`
  tekst/H<n>.md    leesbare tekst per hoofdstuk
"""
import json
import pathlib
import re
import sys
import xml.etree.ElementTree as ET

NS = "{http://standaarden.overheid.nl/cvdr/terms/}"


def text(el):
    if el is None:
        return ""
    return re.sub(r"\s+", " ", "".join(el.itertext())).strip()


def kop(el):
    k = el.find(NS + "kop")
    return text(k.find(NS + "nr")) if k is not None else "", text(k.find(NS + "titel")) if k is not None else ""


def render_block(el, indent=""):
    """De tekst van een artikel (al / lid / lijst) als Markdownregels."""
    out = []
    for child in el:
        tag = child.tag.replace(NS, "")
        if tag == "kop":
            continue
        if tag == "al":
            out.append(indent + text(child))
        elif tag == "lid":
            nr = text(child.find(NS + "lidnr"))
            inner = [c for c in child if c.tag != NS + "lidnr"]
            sub = render_block_list(inner, indent + "   ")
            first = sub[0].strip() if sub else ""
            out.append(f"{indent}{nr} {first}")
            out.extend(sub[1:])
        elif tag == "lijst":
            for li in child.findall(NS + "li"):
                nr = li.get("nr", "-")
                sub = render_block(li, indent + "   ")
                first = sub[0].strip() if sub else ""
                out.append(f"{indent}- {'' if nr == '-' else nr + ' '}{first}")
                out.extend(sub[1:])
        elif tag == "table":
            out.append(indent + "[tabel] " + text(child))
        else:
            t = text(child)
            if t:
                out.append(indent + t)
    return out


def render_block_list(children, indent):
    wrapper = ET.Element("x")
    wrapper.extend(children)
    return render_block(wrapper, indent)


def main(src):
    root = ET.parse(src).getroot()
    regeling = root.find(f".//{NS}regeling")
    articles, chapters = [], []
    seen = {}

    def walk(el, ch, par):
        for child in el:
            tag = child.tag.replace(NS, "")
            if tag == "hoofdstuk":
                nr, titel = kop(child)
                chapters.append({"nr": nr.rstrip("."), "titel": titel, "items": []})
                walk(child, chapters[-1], None)
            elif tag in ("paragraaf", "afdeling"):
                nr, titel = kop(child)
                ch["items"].append(("par", f"{nr} {titel}".strip()))
                walk(child, ch, f"{nr} {titel}".strip())
            elif tag == "artikel":
                nr, titel = kop(child)
                raw_id = nr
                norm_id = nr.replace(".", ":")  # de bron schrijft soms 2.38 voor 2:38
                # Bij APV Nissewaard 2:38 staat de titel in <nr>.
                if not titel and (embedded := re.fullmatch(r"(\d+:\d+[a-z]?)\s+(.+)", norm_id)):
                    norm_id, titel = embedded.groups()
                seen[norm_id] = seen.get(norm_id, 0) + 1
                key = norm_id if seen[norm_id] == 1 else f"{norm_id}#{seen[norm_id]}"
                body = render_block(child)
                vervallen = "vervallen" in titel.lower() or (not titel and len(" ".join(body)) < 40)
                if ch["nr"] in {"2", "4", "5"}:
                    # APV Nissewaard: in deze hoofdstukken staat "(vervallen)" soms alleen in de tekst.
                    vervallen = vervallen or "\n".join(body).strip().lower() in {"(vervallen)", "[vervallen]"}
                rec = {
                    "id": key,
                    "bron_nr": raw_id,
                    "hoofdstuk": ch["nr"],
                    "paragraaf": par,
                    "titel": titel,
                    "vervallen": vervallen,
                    "tekst": "\n".join(body),
                }
                articles.append(rec)
                ch["items"].append(("art", rec))
            else:
                walk(child, ch, par)

    tekst = regeling.find(f".//{NS}regeling-tekst")
    walk(tekst if tekst is not None else regeling, None, None)

    out = pathlib.Path(src).parent
    (out / "artikelen.json").write_text(json.dumps(articles, ensure_ascii=False, indent=1), encoding="utf-8", newline="\n")
    (out / "artikelen.txt").write_text(
        f"# {pathlib.Path(src).stem}; `#2` is het tweede artikel met hetzelfde nummer\n"
        + "\n".join(a["id"] for a in articles if not a["vervallen"]) + "\n", encoding="utf-8", newline="\n")
    tdir = out / "tekst"
    tdir.mkdir(exist_ok=True)
    for i, ch in enumerate(chapters, 1):
        lines = [f"# Hoofdstuk {ch['nr']} — {ch['titel']}", "",
                 "_Gegenereerd door tools/bron_cvdr.py uit de CVDR-XML. Niet met de hand bewerken._", ""]
        for kind, item in ch["items"]:
            if kind == "par":
                lines += [f"## {item}", ""]
            else:
                flag = " _(vervallen)_" if item["vervallen"] else ""
                note = f" _(in bron genummerd als `{item['bron_nr']}`)_" if item["bron_nr"] != item["id"].split("#")[0] else ""
                lines += [f"### Artikel {item['id']} {item['titel']}{flag}{note}", "", item["tekst"], ""]
        (tdir / f"H{i}.md").write_text("\n".join(lines), encoding="utf-8", newline="\n")

    dups = [a["id"] for a in articles if "#" in a["id"]]
    print(f"{len(articles)} artikelen in {len(chapters)} hoofdstukken; dubbele nummers: {dups}")


if __name__ == "__main__":
    main(sys.argv[1])
