# Zondagswet

BWBR0002120, toestand van 1994-04-01, [brontekst](https://wetten.overheid.nl/BWBR0002120/2024-02-09).

## Uitgewerkt

- Alle artikelen in `H01`, bron toestand 1 april 1994 (`BWBR0002120_1994-04-01_0.xml`), geldend op 9 februari 2024. `H01/Verboden.lean`: art. 1 (gelijkgestelde dagen; lid 2 alleen voor art. 2), art. 2–6 (verboden, ontheffingen, uitzonderingen) en art. 5a (provinciale aanwijzingen), met art. 7 lid 4 als kenmerk van de dag. `H01/Slotbepalingen.lean`: art. 7 lid 1–3 (grenzen voor gemeentelijke verordeningen en besluiten), art. 8 en 10 (straf: hechtenis ten hoogste twee maanden of geldboete tweede categorie; overtredingen), art. 12 en 13. Art. 9 en 11 zijn vervallen.
- Samenhang met de [Winkeltijdenwet](../Winkeltijdenwet/README.md): de dagen van art. 1 lid 1 zijn ook dagen waarop winkels dicht moeten (`art1_lid1_winkelsDicht`); voor art. 1 lid 2 geldt dat niet (Goede Vrijdag 10.00 uur, `art1_lid2_winkelsOpen`).
- `art3_lid2_geoorloofd`: wij lezen "geoorloofde" in art. 3 lid 2 zo dat een manifestatie die art. 5 verbiedt, niet onder de uitzondering valt.
- `Samenhang/`: wie bevoegd is en wat de raad niet mag verbieden (Gemeentewet), en de straf naast die van de Wet openbare manifestaties.
- `H01/Kalender.lean`: `Tijdstip.op` leidt zondag en feestdagen af uit de datum.
- De AMvB van art. 4 lid 4 is het [Besluit van 27 november 1953](../BesluitArt4Lid4Zondagswet/README.md); `art4_lid4_openbareVermakelijkheid` past haar toe. Of iets een vermakelijkheid in de gewone betekenis is, blijft een feit.
