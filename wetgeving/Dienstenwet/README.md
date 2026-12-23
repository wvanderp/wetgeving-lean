# Dienstenwet

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Dienstenwet op de peildatum](https://wetten.overheid.nl/BWBR0026759/2024-02-09)

- [x] APV Toelichting 3:3 lid 4 → art. 28 in `H05/Fictie.lean` (`art28_fictieVanToepassing`), art. 1–2 in `H01/Toepassing.lean`. Bron: toestand 1 juli 2021, geldend op 9 februari 2024. Gekoppeld in `Apv.H3.art3_3_lid4_gevolg`.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:15, 5:18 en 5:23 → `art28_fictieVanToepassing` met `art2_dienstenvergunning`. Bevinding: deze artikelen zwijgen over paragraaf 4.1.3.3 Awb. Is de activiteit een dienst, dan ontstaat bij te laat beslissen een vergunning van rechtswege (`zwijgendArtikel_hangtAfVanDienst`). Gekoppeld in `Apv.H5.fictieBijZwijgen`.
