# Omgevingsbesluit

Nodig via de [Omgevingswet](../Omgevingswet/README.md): art. 2.7, 5.9–5.13 en 22.8 laten de invulling over aan dit besluit.

[Brondocument](https://wetten.overheid.nl/BWBR0041278/2024-02-09)

Formalisering: BWB-toestand `BWBR0041278_2024-01-01_0`, geldend op 9 februari 2024.

- [x] Art. 2.1 en 2.1a (`H02/GemeentelijkeRegels.lean`): welke gemeentelijke vergunningplichten in de overgangsfase als omgevingsvergunningplicht gelden. Koppelpunt `art2_1a_isOmgevingsvergunning` op een `LokaleActiviteit` uit de [Wabo](../WetAlgemeneBepalingenOmgevingsrecht/README.md), art. 2.2. APV 4:11 (kappen) en 2:12 (uitweg) zijn omgevingsvergunningen; 2:11 (weg aanleggen) alleen als ook een ruimtelijk plan een vergunning voor het werk eist (`art2_1a_apv`).
- [x] Afdeling 4.1 (`H04/BevoegdGezag.lean`): aanwijzing van het gezag per activiteit (`art4_1_aanwijzing`) en het gezag voor een aanvraag (`art4_1_bevoegdGezag`). Dit is het "bevoegd gezag" van APV 1:1 en 4:11 (gekoppeld in `Apv.H1.art1_1_bevoegdGezag`).
- Niet uitgewerkt, want zonder betekenis voor de APV: de zware milieubelastende activiteiten, ontgrondingen vanaf 100.000 m³ en mijnbouw als magneetactiviteit, art. 4.4a en 4.14 (meervoudige aanvraag zonder gemeentelijke activiteit) en art. 4.16 (eens bevoegd gezag).
- Bevinding: art. 2.1a hanteert art. 2.2 Wabo, waarvan onder d eist dat er "tevens" een planologisch verbod geldt. Of APV 2:11 een omgevingsvergunning oplevert, verschilt daardoor per locatie. Dat bepaalt of APV 1:2, 1:4, 1:5 en 1:6 op die vergunning van toepassing zijn.
