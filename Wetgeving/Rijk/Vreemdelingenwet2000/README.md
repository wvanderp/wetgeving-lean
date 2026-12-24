# Vreemdelingenwet 2000

BWBR0011823, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0011823/2024-02-09).

## Uitgewerkt

- Art. 1 (vreemdeling, gemeenschapsonderdaan), 8 (rechtmatig verblijf, a–m), 9 (document) en 12 (vrije termijn) in `H03/Verblijf.lean`, art. 108 (strafbare feiten) in `H08/Strafbepaling.lean`. Bron: toestand 1 januari 2024, geldend op 9 februari 2024. Of een vergunning terecht is verleend of geweigerd, wordt niet beoordeeld.
- De mvv (art. 1a, 2k, 2p, 2r lid 1 en 2s lid 3 en 4) in `H01a/Mvv.lean` en art. 72 lid 3 in `H07/Rechtsmiddelen.lean`, voor de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md). De minister kan geen ontheffing geven van de afgifte in persoon (`art2s_lid3_nietZonderVerschijnen`).
- De beslistermijn voor asiel (art. 42 lid 1, 4, 5 en 6 en art. 43 lid 1) in `H03/Beslistermijn.lean`.
- Art. 71b en 71c in `H07/NietTijdig2026.lean`, voor de [zaken over de dwangsom in asielzaken](../../../Rechtspraak/RechtbankDenHaag/DwangsomAsielHaarlemRb2026/README.md). **Dit is recht van ná de peildatum:** in 2024 bestonden deze artikelen niet. De versie is invoer (`Versie71b`), met het overgangsrecht van Stb. 2026, 315 en Stb. 2026, 127. In `bron/artikelen.txt` staan zij met een `+`, zodat zij niet meetellen voor de dekking.

## Niet uitgewerkt

- Art. 42 lid 2, 3 en 7 en art. 43 lid 2. De uitleg dat een besluitmoratorium de termijn alleen opschort, komt van de rechter en staat bij [ABRvS 9 september 2026](../../../Rechtspraak/RaadVanState/MoratoriumSyrieRvS2026/README.md).
- De versies van art. 43 en 71b tussen 2024 en 2026 die geen uitspraak nodig had.
- Invoer: verblijfsrecht op grond van het Unierecht (art. 8 e), uitzettingsbeletsel (art. 64), Associatiebesluit 1/80 en Dublinoverdracht.
