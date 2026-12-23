# Bekendmakingswet

[H01/Bekendmaking.lean](H01/Bekendmaking.lean) formaliseert art. 1, 2, 4–6, 8 en 10 (BWB-toestand 2024-01-01_0).

- [x] Koppelpunt: `verordening_inwerkingtreding plaatsing aangewezen` geeft de eerste dag waarop een gemeentelijke
  verordening geldt, of `none` zonder plaatsing in het gemeenteblad. `verordening_dagNaBekendmaking` past dit toe op
  de formulering van APV 6:6. `art4_5_6_voorgeschrevenBlad` geeft het blad voor elk ander besluit
  (de [Awb](../AlgemeneWetBestuursrecht/README.md), art. 3:42, gebruikt dit).
- [x] Gekoppeld: APV 6:6 in `ApvNissewaard/H6/Slotbepalingen.lean` (`art6_6_inwerkingtreding` neemt een `Plaatsing`).
- Bevinding: het gemodelleerde art. 6 geldt sinds de Wet elektronische publicaties. De APV is op 28 april 2020
  bekendgemaakt, onder de toen geldende Gemeentewet. Die oude tekst staat in `H09/Bekendmaking2020.lean` van de [Gemeentewet](../Gemeentewet/README.md) en geeft dezelfde dag; de feiten van plaatsing in het
  gemeenteblad en de dag zijn invoer.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Doelbron: [Bekendmakingswet](https://wetten.overheid.nl/BWBR0004287/2024-02-09).

- [x] 6:6 → art. 2, 6 en 8 (gemeenteblad, bekendmaking en inwerkingtreding). Gebruik voor de oorspronkelijke bekendmaking op 28 april 2020 ook de toen geldende Gemeentewet. Verifieer wijzigingen via de afzonderlijke bekendmaking.
