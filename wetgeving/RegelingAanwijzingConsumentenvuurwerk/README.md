# Regeling aanwijzing consumentenvuurwerk

[Brondocument](https://wetten.overheid.nl/BWBR0027932/2024-02-09)

- [x] Art. 1–3 en bijlagen I en II in `H01/Aanwijzing.lean`, bron toestand 1 januari 2024 (`BWBR0027932_2024-01-01_0.xml`). Beide bijlagen zijn een tabel (`Soort`, `maximumgewicht`, `Soort.basis`, `overigeEisen`); `art2_aangewezen` en `art3_fopEnScherts` rekenen uit of een concreet artikel is aangewezen. Art. 4 en bijlage III (theatervuurwerk) zijn vervallen. De officiële citeertitel is "Regeling aanwijzing consumentenvuurwerk" (art. 6).
- [x] Koppelpunt: `Vuurwerkbesluit.art2_1_1_aangewezen` ([Vuurwerkbesluit](../Vuurwerkbesluit/README.md)) gebruikt `art2_aangewezen`; APV 2:71 koppelt via dat besluit.
- [ ] Bevinding: alle aangewezen soorten zijn van categorie F1 of F2 (`art2_aangewezen_f1OfF2`). De F3 in APV 2:71 is op de peildatum een lege verwijzing. Losse Romeinse kaarsen (`art2_losseRomeinseKaars`), losse enkelschotsbuizen, vuurpijlen en knalvuurwerk staan niet als artikel in de bijlagen.
- [ ] Bevinding: bij flitstabletten (bijlage I) ontbreekt de zin "knallading is niet toegestaan", die bij vrijwel elke andere rij van bijlage I staat. We volgen de tekst.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0027932/2024-02-09)

- [x] APV 2:71 via Vuurwerkbesluit art. 2.1.1 → aanwijzingsartikelen en bijlagen per categorie; bewaar het onderscheid tussen de aangehaalde categorieën en de concreet aangewezen soorten.
