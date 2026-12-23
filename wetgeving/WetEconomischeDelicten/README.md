# Wet op de economische delicten

[H01/Delicten.lean](H01/Delicten.lean) formaliseert art. 1a (voor zover het Omgevingswet 5.1 lid 1 onder a betreft), 2
leden 1 en 4 en 6 lid 1 (BWB-toestand 2024-01-01_0).

- [x] Koppelpunt: `art1a_apvVergunning vergunningVereist alleenInOmgevingsplan belangen`, dan `art2_feitsoort` en
  `art6_lid1`. De doorwerking loopt via art. 22.8 van de [Omgevingswet](../Omgevingswet/README.md).
- [x] Gekoppeld: APV 6:1 lid 3 in `ApvNissewaard/H6/Strafbepaling.lean` (`art6_1_lid3_economischDelict`).
- Bevinding: art. 1a noemt geen gemeentelijke verordening. Het geldt voor APV 2:10 lid 2 d, 2:11 en 2:12 alleen voor
  zover de vergunning een omgevingsvergunning is.
- Bevinding: APV 6:1 lid 3 noemt 2:11 lid 2. Dat lid is een uitzondering en bevat geen verbod; het verbod staat in 2:11
  lid 1.
- Met welk belang het APV-verbod is gesteld, is invoer. Bij een belang uit art. 1a onder 1° is het maximum zes jaar bij
  opzet, bij andere belangen twee jaar.

[H01/Artikel1.lean](H01/Artikel1.lean) formaliseert art. 1 onder 1° en 4° voor de Wet arbeid vreemdelingen en de Alcoholwet.

- [x] Gekoppeld: APV 3:7 lid 1 h en i gebruiken `Voorschrift.feitsoort`. Van de Wav is alleen art. 17b lid 6 strafbaar; een
  overtreding van de Alcoholwet is nooit een misdrijf (`alcoholwet_nooitMisdrijf`).

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Wet op de economische delicten op 9 februari 2024](https://wetten.overheid.nl/BWBR0002063/2024-02-09)

- [x] APV Toelichting 4:11 → art. 1a en 2 (kwalificatie en opzet), zowel historisch bij de Wabo als op de peildatum bij de Omgevingswet. Interne verwijzing naar 6:1 lid 3 afzonderlijk controleren.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:1 lid 3 → art. 1a, 2 en 6 voor de exacte kwalificatie, de koppeling met de Omgevingswet, opzet en sanctie op 9 februari 2024. Onderscheid dit van de verwijzingsgebreken bij APV 2:10 lid 2 d en 2:11 lid 2. Volg ook de historische WED/Wabo bij de toelichting.
