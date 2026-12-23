# Vreemdelingenbesluit 2000

Toelichting bij APV 1:8.

[Brondocument](https://wetten.overheid.nl/BWBR0011825/2024-02-09)

- [x] Art. 8.3 in `H08/Aanspraken.lean`: `art8_3_lid2_geenAanspraak`. Bevinding: wie geen rechtmatig verblijf heeft, kan geen aanspraak maken op gemeentelijke vergunningen voor standplaatsen, markten, venten, collecteren, evenementen of bedrijfsmatige activiteiten. Dit staat naast APV 1:8, dat deze grond niet noemt.
- [x] Art. 3.1 (uitzetting blijft achterwege) en 3.3 (vrije termijn) in `H03/Verblijf.lean`; de beperkingen van art. 3.4 lid 1 staan als `Vreemdelingenwet2000.Beperking`. Bron: toestand 1 januari 2024.
- [ ] Bevinding: art. 3.3 lid 5 geeft mobiele studenten 360 dagen, terwijl art. 12 lid 2 van de wet de termijn op ten hoogste 180 dagen stelt (`art3_3_lid5_bovenWettelijkMaximum`).

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:6 lid 2 h en lid 3, 3:7 lid 1 g en 3:14 lid 1 b → `vrijeTermijn` en art. 3.1 leveren de feiten voor `Vreemdelingenwet2000.art8_gronden`.
- [ ] De verleningsvoorwaarden van hoofdstuk 3 zijn niet uitgewerkt: de APV vraagt alleen naar een verleende titel.
