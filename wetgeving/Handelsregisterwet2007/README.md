# Handelsregisterwet 2007

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0021777/2024-02-09)

- [x] Bronnen: Handelsregisterwet 2007, toestand 1 januari 2024, en Handelsregisterbesluit 2008 (BWBR0024067), toestand 15 december 2022, beide geldend op 9 februari 2024. `H02/Inschrijving.lean`: art. 5, 9, 11 en 12, `hrb_art2_onderneming`.
- [x] Koppelpunt `nummerVanVestigingOp register nummer adres dag` voor 2:28a lid 2 f (`Apv.H2.Art2_28a_Aanvraag.f`) en 2:38a lid 6 b (`Apv.H2.art2_38a_lid6_volledig`).
- [ ] Bevinding: "het nummer van inschrijving van de openbare inrichting" bestaat niet als zodanig. De wet kent een nummer voor de onderneming (9 a), de vestiging (11 lid 1 a) en de rechtspersoon (12 a). Het model aanvaardt elk van de drie als er een vestiging op het adres staat.
- [ ] Bevinding: bij een nog te openen inrichting is er mogelijk nog geen vestiging, terwijl 2:28a lid 2 f het nummer zonder "indien van toepassing" vraagt.
- [x] APV 2:28a lid 2 f en 2:38a lid 6 b → art. 5–6 en 9–12 (inschrijving, identificatie van onderneming en vestiging).
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28a lid 2 f → `Art2_28a_Aanvraag.f`.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] Koppelpunt `nummerVanOnderneming register nummer dag` (3:6 lid 2 b). Voor een beheerder (lid 3) die geen eigen onderneming heeft, bestaat zo'n nummer niet; 3:6 lid 3 vraagt het toch. APV 3:6 lid 2 b en lid 3 → art. 5–6 en 9–12 (inschrijving en identificatie); volg het Handelsregisterbesluit voor de registratiegegevens. Gekoppeld in `Apv.H3.art3_6_lid2_voldoet`.
