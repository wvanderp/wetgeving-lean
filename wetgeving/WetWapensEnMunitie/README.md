# Wet wapens en munitie

[Brondocument](https://wetten.overheid.nl/BWBR0008804/2024-02-09)

- [x] Bron: toestand 1 januari 2024 (`BWBR0008804_2024-01-01_0.xml`), geldend op 9 februari 2024. `H01/Wapens.lean` (§ 1): art. 1 onder 3° en art. 2 lid 1 en 4, `art2_inCategorie` en `art2_wapen` berekenen uit de kenmerken van een voorwerp of en in welke categorie het een wapen is. `H06/Verboden.lean`: art. 1 onder 9° en 10° (vervoer, dragen), 13 lid 1–2, 22 lid 1, 26 lid 1, 2 en 5, 27 lid 1–4. De messen en aangewezen voorwerpen komen uit de [Regeling wapens en munitie](../RegelingWapensEnMunitie/README.md).
- [x] Koppelpunt APV 2:50a lid 3, 2:73a lid 5 en 2:73b lid 3: `voorwerp_voorziet (v : Voorwerp)` is gekoppeld in `Apv.H2.art2_50a_overtreding`; `art2_73a_verboden` en `art2_73b_verboden` hebben nog de invoer `wwmVoorziet`.
- [ ] Interpretatie: de wet voorziet als het voorwerp een wapen in de zin van art. 2 is, ook als het bij zich hebben ervan niet verboden is (verpakt wapen van categorie IV, verlof). Alles wat de wet verbiedt, valt eronder (`bijZichHebben_verboden_voorziet`).
- Bevinding: categorie IV onder 7° vangt elk voorwerp dat naar omstandigheden voor letsel of dreiging bestemd is. APV 2:50a heeft daardoor alleen betekenis voor messen en voorwerpen waarbij dat niet kan worden aangenomen (`art2_keukenmes`, `art2_anderVoorwerp`).
- Bevinding: APV 2:50a lid 2 (ingepakt, niet voor dadelijk gebruik gereed) volgt het onderscheid tussen dragen en vervoeren in art. 1 onder 9° en 10° (`art1_dragenOfVervoer`).
- [ ] Niet uitgewerkt: munitie (art. 2 lid 2; de APV spreekt van voorwerpen), hulpstukken en onderdelen (art. 3), handel, in- en uitvoer en overdracht (art. 9–20b, 31–32b), art. 50–52 (alleen in de toelichting bij APV 2:76) en de straffen (art. 54–56).

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0008804/2024-02-09)

- [x] APV 2:50a lid 3, 2:73a lid 5 en 2:73b lid 3 → art. 2 (categorieën), 13, 26 en 27 (handelingen met wapens), en eventuele toepasselijke uitvoeringsregels. Toelichting bij 2:76 → art. 50–52 voor de verhouding tot de veiligheidsrisicogebieden.
