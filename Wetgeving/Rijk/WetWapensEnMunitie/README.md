# Wet wapens en munitie

BWBR0008804, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0008804/2024-02-09).

## Uitgewerkt

- Bron: toestand 1 januari 2024 (`BWBR0008804_2024-01-01_0.xml`), geldend op 9 februari 2024. `H01/Wapens.lean` (§ 1): art. 1 onder 3° en art. 2 lid 1 en 4, `art2_inCategorie` en `art2_wapen` berekenen uit de kenmerken van een voorwerp of en in welke categorie het een wapen is. `H06/Verboden.lean`: art. 1 onder 9° en 10° (vervoer, dragen), 13 lid 1–2, 22 lid 1, 26 lid 1, 2 en 5, 27 lid 1–4. De messen en aangewezen voorwerpen komen uit de [Regeling wapens en munitie](../RegelingWapensEnMunitie/README.md).
- `H11a/Opsporing.lean` (§ 11a): art. 50 en 51 lid 1–3 en 5, 52 lid 2–4. `Bevel.geldig` is het koppelpunt voor art. 151b lid 1 [Gemeentewet](../Gemeentewet/README.md); of de plek in een veiligheidsrisicogebied ligt, komt van die wet.

## Interpretatiekeuzes

- de wet voorziet als het voorwerp een wapen in de zin van art. 2 is, ook als het bij zich hebben ervan niet verboden is (verpakt wapen van categorie IV, verlof). Alles wat de wet verbiedt, valt eronder (`bijZichHebben_verboden_voorziet`).

## Niet uitgewerkt

- Art. 50 lid 4, 51 lid 4 en 52 lid 1, 5 en 6. De bestuurlijke aanwijzing op grond van art. 174b Gemeentewet is er ook niet.
