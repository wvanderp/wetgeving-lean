# Verordening Winkeltijden Nissewaard 2021

CVDR656966, [brontekst](https://lokaleregelgeving.overheid.nl/CVDR656966/1).

## Uitgewerkt

- Volledig geformaliseerd (art. 1–8) tegen [CVDR656966 versie 1](https://lokaleregelgeving.overheid.nl/CVDR656966/1), vastgesteld 31 maart 2021, in werking 24 april 2021 en ongewijzigd geldend op 9 februari 2024. De verordening berust op art. 3 [Winkeltijdenwet](../../../Rijk/Winkeltijdenwet/README.md) en art. 149 [Gemeentewet](../../../Rijk/Gemeentewet/README.md); de beslistermijn hangt aan de [Awb](../../../Rijk/AlgemeneWetBestuursrecht/README.md).
- Art. 1 (begrippen) in `H01/Begrippen.lean`. `art1_feestdag_eq_wet` bewijst dat de feestdagen van de verordening precies de dagen en tijden van Wtw art. 2 lid 1 onder b zijn.
- Art. 2 (algemene vrijstelling zon- en feestdagen, 09:00–20:00 uur) in `H01/Vrijstelling.lean`, met `art2_gewoneZondag` en voorbeelden voor Kerst, 24 december op zondag en 4 mei op Hemelvaartsdag.
- Art. 3–5 (ontheffing, beslistermijn, intrekking) in `H01/Ontheffing.lean`. `art3_ontheffing_monotoon`: een ontheffing geeft alleen meer openingstijd. `art4_tenHoogste16Weken` en `art4_lid1_awb` (wettelijke termijn in de zin van Awb 4:13).
- Art. 6–8 (toezicht, overgangsrecht, inwerkingtreding en citeertitel) in `H01/Slotbepalingen.lean`. `art7_lid3_oud_alleenBijBeschikking`: alleen een vóór de inwerkingtreding genomen beschikking valt nog onder de oude verordening.
- APV 2:29 lid 7 → `winkelGesloten` in `H01/Sluitingstijd.lean`: brengt Winkeltijdenwet art. 2, 6 en 8, het [Vrijstellingenbesluit](../../../Rijk/VrijstellingenbesluitWinkeltijdenwet/README.md) en art. 2–3 van de verordening samen op een kalenderdag en minuut. `APVNissewaard2020.Moment` kent alleen de weekdag; voor de koppeling is een kalenderdag nodig.
- Gekoppeld in `APVNissewaard2020/H2`: 2:29 lid 7 → `art2_29_lid7_gesloten`, `art2_29_overtredingInrichting`.
- `Samenhang/AlgemeneWetBestuursrecht.lean`: de toezichthouder van art. 6 is er een in de zin van art. 5:11 Awb.
- Importeer `Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard` voor art. 1–8 in `H01` (de verordening is doorlopend genummerd). Een tijdstip is `Winkeltijdenwet.Tijdstip`: zondag ja/nee, de feestdagen van die dag en de minuut. `Winkeltijdenwet.Tijdstip.op` leidt die af uit de datum. Open normen (art. 3 lid 3, art. 5 onder b en c) en de aanwijzing van toezichthouders (art. 6) zijn invoer.

## Niet uitgewerkt

- Over de weigeringsgrond (art. 3 lid 3) is nog geen stelling: beide gronden zijn een oordeel van het college.
- APV Toelichting 3:12 → alleen toelichting, geen norm; `winkelGesloten` geeft de tijden.
