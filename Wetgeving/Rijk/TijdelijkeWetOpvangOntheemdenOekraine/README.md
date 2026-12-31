# Tijdelijke wet opvang ontheemden Oekraïne

BWBR0049876, toestand van 2025-07-01, [brontekst](https://wetten.overheid.nl/BWBR0049876/2025-07-01). De tekst van art. 8 en 9 komt uit
[Stb. 2024, 190](https://zoek.officielebekendmakingen.nl/stb-2024-190.html), omdat het Basiswettenbestand alleen "Wijzigt …" toont.

## Uitgewerkt

De hele wet, art. 1 tot en met 11.

- Art. 1 (ontheemde), 2 (taak, en het betreden van een verlaten opvangplek), 10 (inwerkingtreding en verval) en 11 in `H01/Opvangtaak.lean`. "Ontheemde" rekent met art. 1 en 45
  [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md) en met [Uitvoeringsbesluit (EU) 2022/382](../../Europa/UitvoeringsbesluitTijdelijkeBescherming/README.md).
- Art. 3 en 5 (ministeriële regelingen), 4 (specifieke uitkering), 6 en 7 (persoonsgegevens), 8 en 9 (Wet COA) in `H01/RegelsEnGegevens.lean`.
- `Samenhang/`: het [COA](../WetCentraalOrgaanOpvangAsielzoekers/README.md), de [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md), de
  [AVG](../../Europa/AVG/README.md) en de [bekostigingsregeling](../RegelingTijdelijkeBekostigingOpvang/README.md).
- Of de minister binnen art. 3 bleef, staat bij de [Regeling opvang ontheemden Oekraïne](../RegelingOpvangOntheemdenOekraine/README.md).

## Hoe lang geldt de wet?

De Europese bescherming loopt nu tot en met 4 maart 2028. De wet moet dan uiterlijk op 5 maart 2029 vervallen (`art10_uiterlijk5Maart2029`). Een nieuwe Europese verlenging schuift die dag
vanzelf op. Het koninklijk besluit dat de vervaldag vaststelt, is er nog niet; de vervaldag is daarom invoer.

## Interpretatiekeuzes

- Het Europese besluit eindigt aan het eind van zijn laatste dag. "De dag voorafgaand aan het eindigen" is dan die laatste dag, en "één jaar nadat" loopt vanaf de dag erna. Eindigt het besluit al
  op 4 maart zelf, dan is alles een dag eerder.
- "Omdat hij onder de reikwijdte valt" is gelezen als: hij geniet tijdelijke bescherming én valt onder het Europese besluit.
- Wie een opvangwoning kennelijk heeft verlaten, is afwezig in de zin van art. 7 lid 2 Algemene wet op het binnentreden. De andere lezing is dat de ruimte dan geen woning meer is; dan geldt die wet
  niet, maar dan was ook "zonder toestemming van de bewoner" niet nodig geweest.
- In het laatste jaar is niemand meer ontheemde in de zin van de Wet COA, omdat niemand nog tijdelijke bescherming "geniet". De andere lezing is dat de nawerking van art. 10 lid 2 ook voor art. 3 lid 4
  Wet COA geldt.

## Invoer

Of de Nederlandse overheid lid 2 en 3 van art. 2 van het Europese besluit toepast, of iemand asielzoeker is, of een plek kennelijk is verlaten, of een gegeven noodzakelijk is en hoeveel de opvang waard is.

## Breekproef

Op 31 december 2026 zijn alle 234 veranderingen geprobeerd in de regels van deze wet en van wat er samen mee is geschreven: het Europese besluit, de twee ministeriële regelingen, en de nieuwe delen van
de Vreemdelingenwet 2000, de Wet COA, de Financiële-verhoudingswet en de Wet SUWI. Eerst werden er 215 gevangen; na drie nieuwe stellingen 223. De elf die overblijven, veranderen de betekenis niet: negen
gaan over datums van verzonnen personen (`dienstplichtige`, `oekraienser`), één over de vraag of het om een eerste asielaanvraag gaat, wat hier niet uitmaakt, en één over een huishouden van één of twee, dat
hetzelfde bedrag krijgt. De elf veranderingen in de nieuwe bestanden in `Samenhang/` werden allemaal gevangen.
