# Regeling opvang ontheemden Oekraïne

BWBR0046503, toestand van 2026-08-01, [brontekst](https://wetten.overheid.nl/BWBR0046503/2026-08-01). Sinds 27 juni 2024 berust zij op art. 3 lid 1 van de
[Tijdelijke wet opvang ontheemden Oekraïne](../TijdelijkeWetOpvangOntheemdenOekraine/README.md).

## Uitgewerkt

- Art. 1 (alleenstaande minderjarige), 2 lid 1 en 2, 2a, 4, 16a (de naam van de wet) en 16b in `H01/Opvangrecht.lean`.
- Art. 6 lid 1 onder b, 10 lid 1–3, 11a lid 3 en 12 lid 2–5 in `H01/Toelage.lean`: de toelage.
- Art. 2b, 7 (lid 1 onder b, 2 en 4–6), 8 en 13 (lid 1 onder b, 2 en 3) in `H01/EigenBijdrage.lean`: wanneer de toelage vervalt en wat iemand bijdraagt.
- `Samenhang/TijdelijkeWet.lean` legt de regeling naast de wet waarop zij berust.
- Scenario: [werkloos in de sporthal](Scenarios/WerkloosInDeSporthal.lean).

## Interpretatiekeuzes

- **Art. 2b lid 3.** De bijdrage gaat niet van de inkomsten af voordat zij met de grens worden vergeleken, omdat de grens al met de bijdrage is verhoogd. Letterlijk ("de inkomsten … na toepassing daarvan") telt zij twee
  keer (`art2b_lid3_dubbelGeteld`).
- "Het bedrag, bedoeld in artikel 6, eerste lid, onder b" is de toelage van het hele huishouden, met voedsel en kleding. "115% van het bedrag … vermeerderd met" is gelezen als: eerst 115%, dan de vergoeding erbij.
- "Geheel of ten dele": de regels geven het hoogste bedrag dat het college mag vragen.
- Het maximum van art. 7 lid 5 is twee keer het voedselbedrag van art. 10 lid 2 onder a, omdat lid 4 naar dat onderdeel verwijst.

## Niet uitgewerkt

- Art. 2 lid 3, 3, 5, 6 lid 1 (behalve b), 2 en 3, 7 lid 1 onder a, c en d, 9, 10 lid 4–8, 11, 11a lid 1, 2 en 4, 12 lid 1 en 6–10, 15, 16 en de waarborg van art. 16a zelf: vooral zorgplichten en open normen.
