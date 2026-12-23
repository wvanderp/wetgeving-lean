# Uitvoeringsbesluit ex artikel 437, eerste lid, van het Wetboek van Strafrecht

[H01/Handelaren.lean](H01/Handelaren.lean) formaliseert art. 1 en 2 naar de geconsolideerde tekst,
[BWBR0005381](https://wetten.overheid.nl/BWBR0005381/2024-02-09), toestand 2013-01-01_0.

- [x] Koppelpunt: `aanwijzing : Art437_Aanwijzing Handelaar` (art. 1). Daarnaast `art2_lid1_nageleefd`
  (identiteitscontrole bij contant betaald koper) en `art2_lid2_voldoet` (inkoopregister).
- [ ] Koppelen (fase 2): APV 2:32, 2:66, 2:67 en 2:68 → gebruik `aanwijzing` in plaats van de parameter `amvb` in
  `ApvNissewaard/H2/HelingEnVuurwerk.lean` en `ApvNissewaard/H2/OpenbareInrichtingen.lean`.
- Interpretatie: "gebruikte en ongeregelde goederen" zijn twee soorten. Naar de letter valt ook een handelaar in
  alleen nieuwe fietsen of auto's onder de aanwijzing.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Oorspronkelijk besluit, Stb. 1992, 36](https://zoek.officielebekendmakingen.nl/stb-1992-36.html)
en [wijziging, Stb. 2012, 480](https://zoek.officielebekendmakingen.nl/stb-2012-480.html).

- [x] APV 2:32 en 2:66 (via art. 437 lid 1 Sr) en 2:67–2:68 (via 2:66) → art. 1, categorieën aangewezen handelaren; art. 2 voor samenhang met het inkoopregister. Besluit van 6 januari 1992, de geconsolideerde tekst op 9 februari 2024 is vastgelegd.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:32 → `art2_32_overtreding`.
