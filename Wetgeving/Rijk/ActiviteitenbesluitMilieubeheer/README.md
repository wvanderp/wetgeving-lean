# Activiteitenbesluit milieubeheer

BWBR0022762, toestand van 2023-07-01, [brontekst](https://wetten.overheid.nl/BWBR0022762/2023-12-31).

## Uitgewerkt

- Bron: toestand 1 juli 2023 (`BWBR0022762_2023-07-01_0.xml`), geldend op 31 december 2023.
- `H01/Begrippen.lean`: inrichting type A, B en C (art. 1.2), gevoelige gebouwen en terreinen (art. 1.1, 1.3c), zorgplicht voor lichthinder (art. 2.1, 2.1a).
- `H02/Geluid.lean`: art. 2.16b, 2.17 (tabellen 2.17a en 2.17c–g), 2.17a, 2.18 lid 1 en 5, 2.19a, 2.20, 2.21.
- `H03/Sportverlichting.lean`: art. 3.147 en 3.148.
- Niet gemodelleerd: de verordening voor agrarische gebieden (art. 2.17 lid 7–9), de meetregels van art. 2.18 lid 2–4 en 6–10, art. 2.22 en de overige activiteiten van hoofdstuk 3 en 4. De lijst van type A onder i (1°–16°) is uitgewerkt in `ActiviteitH3H4`; een andere activiteit uit hoofdstuk 3 of 4 is `.andere` met haar artikel. De vergunningplicht (type C) komt uit het [Besluit omgevingsrecht](../BesluitOmgevingsrecht/README.md).
- Art. 2.19 staat niet in de geldende tekst: art. 2.19a lid 1 geldt "tot de inwerkingtreding van artikel 2.19".
- Art. 4.113 is in deze tekst leeg; de regel over sportverlichting is art. 3.148.

## Interpretatiekeuzes

- tabel 2.17c noemt alleen gevoelige gebouwen *op* het bedrijventerrein. Voor een gebouw daarbuiten is het regime `.algemeen` bedoeld; de tekst zegt dat niet uitdrukkelijk.
