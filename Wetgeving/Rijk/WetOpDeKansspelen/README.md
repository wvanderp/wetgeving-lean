# Wet op de kansspelen

BWBR0002469, toestand van 2025-02-12, [brontekst](https://wetten.overheid.nl/BWBR0002469/2025-02-12).

## Uitgewerkt

| Onderwerp | Artikelen | Bestand |
|---|---|---|
| Kansspel en speelcasino | 1, 2, 27g | `Titel1/Kansspel.lean` |
| De vier verboden, meespelen zonder vergunning | 1 | `Titel1/Deelnemen.lean` |
| De staatsloterij | 8, 9, 14 | `Titel2/Staatsloterij.lean` |
| Speelautomaten | 30, 30b, 30c, 30h | `Titel5a/Speelautomaten.lean` |
| Boete en straf, alleen voor art. 1 en 14 | 35a, 35b, 36, 36a | `Titel6/Sancties.lean` |
| Een prijs opeisen | 38, 39 | `Titel7/Speelschuld.lean` |

`Titel1/Kansspel.lean` en `Titel5a/Speelautomaten.lean` zijn geschreven naar de toestand van 1 oktober 2022. De artikelen 1, 2, 27g, 30, 30b, 30c
en 30h luiden in de toestand van 12 februari 2025 hetzelfde.

`Samenhang/EconomischeDelicten.lean` bewijst dat art. 36 en de Wet op de economische delicten voor art. 1 en 14 dezelfde uitkomst geven.

## Scenario's

- [Iemand wint de staatsloterij](Scenarios/WintDeStaatsloterij.lean): waarom het mag, de kansspelbelasting en box 3.
- [Iemand wint een loterij zonder vergunning](Scenarios/WintIllegaleLoterij.lean): verboden, omstreden of de prijs is op te eisen, wel belast.
- [Een zestienjarige wint de staatsloterij](Scenarios/MinderjarigeWintDeStaatsloterij.lean): meedoen en uitkeren mogen niet.

## Niet uitgewerkt

- Vergunningen voor andere loterijen (art. 3), sportweddenschappen, totalisator, lotto en kansspelen op afstand.
- Het toezicht en de regels over reclame en verslaving (art. 4a).

Wat opvalt in de wettekst, staat in [BEVINDINGEN.md](BEVINDINGEN.md).
