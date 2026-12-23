# Verordening Winkeltijden Nissewaard 2021

Volledig geformaliseerd (art. 1–8) tegen [CVDR656966 versie 1](https://lokaleregelgeving.overheid.nl/CVDR656966/1),
vastgesteld 31 maart 2021, in werking 24 april 2021 en ongewijzigd geldend op 9 februari 2024. De verordening berust
op art. 3 [Winkeltijdenwet](../Winkeltijdenwet/README.md) en art. 149 [Gemeentewet](../Gemeentewet/README.md); de
beslistermijn hangt aan de [Awb](../AlgemeneWetBestuursrecht/README.md).

- [x] Art. 1 (begrippen) in `H01/Begrippen.lean`. `art1_feestdag_eq_wet` bewijst dat de feestdagen van de verordening precies de dagen en tijden van Wtw art. 2 lid 1 onder b zijn.
- [x] Art. 2 (algemene vrijstelling zon- en feestdagen, 09:00–20:00 uur) in `H01/Vrijstelling.lean`, met `art2_gewoneZondag` en voorbeelden voor Kerst, 24 december op zondag en 4 mei op Hemelvaartsdag.
- [x] Art. 3–5 (ontheffing, beslistermijn, intrekking) in `H01/Ontheffing.lean`. `art3_ontheffing_monotoon`: een ontheffing geeft alleen meer openingstijd. `art4_tenHoogste16Weken` en `art4_lid1_awb` (wettelijke termijn in de zin van Awb 4:13).
- [x] Art. 6–8 (toezicht, overgangsrecht, inwerkingtreding en citeertitel) in `H01/Slotbepalingen.lean`. `art7_lid3_oud_alleenBijBeschikking`: alleen een vóór de inwerkingtreding genomen beschikking valt nog onder de oude verordening.

## Bevindingen

- [ ] Art. 2 lid 2 maakt de vrijstelling voor Goede vrijdag, 4 mei en 24 december leeg: die dagen zijn pas feestdag na 19.00 uur en vanaf 19.00 uur geldt de uitzondering. **Bewezen** in `art2_avondfeestdag_geenVrijstelling`. Het noemen van deze dagen in art. 1 en art. 2 lid 1 heeft alleen effect als zo'n avond op een zondag of een hele feestdag valt (4 mei op Hemelvaartsdag sluit dan om 19.00 uur in plaats van 20.00 uur).
- [ ] Art. 2 lid 1: "tussen 09:00 uur tot 20:00 uur" mengt twee formuleringen. Gekozen: halfopen `[09:00, 20:00)`, net als "na 19 uur" (vanaf 19:00) en de APV (`Apv.tussen`).
- [ ] Art. 3 lid 1 geeft het college een algemene ontheffingsbevoegdheid van alle verboden van Wtw art. 2. Wtw art. 3 lid 2 vraagt dat de verordening "de gevallen" aanwijst en regels stelt; de verordening noemt alleen een weigeringsgrond (lid 3) en beperkingen (lid 2). De ontheffing reikt ook tot onder c (werkdagen voor 6 en na 22 uur) en lid 2 (verkoop buiten een winkel).
- [ ] Art. 3 lid 2 noemt alleen beperkingen; art. 5 onder d en art. 7 lid 2 spreken ook van voorschriften. De grondslag voor voorschriften is dan rechtstreeks Wtw art. 3 lid 3.
- [ ] Art. 3 lid 3 zegt "kan worden geweigerd als …" zonder "alleen". Of de weigeringsgrond limitatief is, blijft open; `art3_lid3_weigeringsgrond` legt alleen deze grond vast.
- [ ] Art. 4 lid 2: verdaging zonder eisen aan vorm of moment. Awb 4:14 (mededeling) en een eventuele positieve fictieve beschikking (Dienstenwet art. 28, paragraaf 4.1.3.3 Awb) zijn niet geregeld; uitzoeken of de Dienstenrichtlijn op deze ontheffing van toepassing is.
- [ ] Art. 1 definieert "College" en "De wet", maar art. 2–7 zeggen "burgemeester en wethouders" en "Winkeltijdenwet". "Werkdagen" (ma–za) wordt nergens gebruikt. Zie ook de Winkeltijdenwet-bevinding over art. 9.
- [ ] Art. 7 lid 3 spreekt van "die oude verordeningen" (meervoud), terwijl alleen de verordening van 2015 is genoemd. Elk lid van art. 7 eindigt met een puntkomma.
- [ ] Art. 7 lid 1 noemt de "Verordening winkeltijden Nissewaard 2015", art. 8 lid 1 de "Verordening winkeltijden Nissewaard van 2 januari 2015". Gelezen als dezelfde regeling.
- [ ] Art. 8 lid 2: citeertitel "Verordening winkeltijden Nissewaard 2021" (kleine w); de officiële titel en de kop schrijven "Winkeltijden".

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://lokaleregelgeving.overheid.nl/CVDR656966/1)

- [x] APV 2:29 lid 7 → `winkelGesloten` in `H01/Sluitingstijd.lean`: brengt Winkeltijdenwet art. 2, 6 en 8, het [Vrijstellingenbesluit](../VrijstellingenbesluitWinkeltijdenwet/README.md) en art. 2–3 van de verordening samen op een kalenderdag en minuut. `Apv.Moment` kent alleen de weekdag; voor de koppeling is een kalenderdag nodig.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:29 lid 7 → `art2_29_lid7_gesloten`, `art2_29_overtredingInrichting`.
- [ ] Bevinding: "dezelfde sluitingstijden als voor de winkel gelden" is gelezen als de wettelijk verplichte sluiting, niet als de tijden die de winkelier zelf kiest. Een inrichting in een vrijgestelde winkel heeft dan geen sluitingstijd (`vrijgesteldeWinkel_nooitGesloten`).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [ ] APV Toelichting 3:12 → alleen toelichting, geen norm; `winkelGesloten` geeft de tijden.

## Lean-modules

Importeer `wetgeving.WinkeltijdenNissewaard` voor art. 1–8 in `H01` (de verordening is doorlopend genummerd). Een tijdstip is `Winkeltijdenwet.Tijdstip`: zondag ja/nee, de feestdagen van die dag en de minuut. `Winkeltijdenwet.Tijdstip.op` leidt die af uit de datum. Open normen (art. 3 lid 3, art. 5 onder b en c) en de aanwijzing van toezichthouders (art. 6) zijn invoer.
