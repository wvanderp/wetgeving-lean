# Wet algemene regels herindeling

BWBR0003718, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0003718/2024-01-01).

Wat gebeurt er als gemeenten samengaan of een grens verschuift: wie beslist, welke regels gelden er daarna, wie neemt schulden en personeel over, en wanneer
kiest de nieuwe gemeente een raad?

## Uitgewerkt

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [H01/Begrippen](H01/Begrippen.lean) | 1, 2 | indelingswijziging of grenscorrectie, datum van herindeling, grensbeschrijving |
| [H02/Bevoegdheid](H02/Bevoegdheid.lean) | 3, 4, 13, 14 | wie beslist en wie adviseert |
| [H02/Voorbereiding](H02/Voorbereiding.lean) | 5–12, 15–20 | wie voorgaat, termijnen, wie het ontwerp krijgt |
| [H02/Zienswijzen](H02/Zienswijzen.lean) | 8 | de raad reageert na de inwoners |
| [H04/Toezicht](H04/Toezicht.lean) | 21 | goedkeuring van uitgaven vóór een opheffing |
| [H05/Voorschriften](H05/Voorschriften.lean) | 28–30, 32–35, 37–40 | welke verordeningen en belastingen gelden |
| [H05/Samenwerking](H05/Samenwerking.lean) | 31, 41, 43, 43a | commissies, gemeenschappelijke regelingen, ombudsman |
| [H06/Rechtsopvolging](H06/Rechtsopvolging.lean) | 36, 39, 41, 44–46, 48, 50, 51, 57, 70, 71a, 74 | opvolger, aanwijzingen, register, verrekening |
| [H07/Verkiezing](H07/Verkiezing.lean) | 52, 53, 55, 56 | verkiezing, grootte van de raad, eerste vergadering |
| [H07/Zittingsduur](H07/Zittingsduur.lean) | 56a–56e | hoe lang de oude en de nieuwe raad zit |
| [H08/Personeel](H08/Personeel.lean) | 57, 59, 60, 75 | personeel, secretaris en griffier, lopende rechtszaken |

Een paar uitkomsten:

- Een gebiedswijziging is altijd óf een wijziging van de indeling óf een grenscorrectie (`Gebiedswijziging.eenVanBeide`).
- Doet een bestaande gemeente niets, dan geldt er in toegevoegd gebied op elke dag precies één stel regels (`art28_30_sluitAan`). Een nieuwe gemeente die twee
  jaar niets besluit, heeft daarna geen verordeningen meer (`nieuweGemeente_leeg`).
- De stemming is altijd op een woensdag van 18 tot en met 24 november (`art55_stemmingInNovember`).
- De eerste raad na een herindeling zit drie tot ruim zes jaar, afhankelijk van het jaar (`aftreedjaar_uitkomst`).
- Een nieuwe gemeente zit geen dag zonder secretaris (`art59_60_geenGat`).

Scenario: [twee gemeenten gaan samen](Scenarios/TweeGemeentenGaanSamen.lean). Een echte toepassing is de
[Wet herindeling gemeenten Hilversum en Wijdemeren](../WetHerindelingHilversumWijdemeren/README.md).

## Verhouding tot andere wetten

- [Grondwet](Samenhang/Grondwet.lean): art. 123 (wie een gemeente opheft of een grens wijzigt) en 129 lid 4 (vier jaar zitting, behoudens uitzonderingen bij wet).
- [Gemeentewet](Samenhang/Gemeentewet.lean): de eerste vergadering en de ombudsman. De grootte van de raad, de belastingverordening en de aanwijzing van de
  secretaris rekenen rechtstreeks met de Gemeentewet.
- Kieswet: de gewone verkiezingskalender en de termijnen voor partijnamen, in `H07/`.
- Algemene wet bestuursrecht: goedkeuring, in `H04/`. Burgerlijk Wetboek: art. 3:24, in `H06/`.
- [Wet op de rechterlijke indeling](../WetOpDeRechterlijkeIndeling/Samenhang/Herindeling.lean): lopende zaken.

## Interpretatiekeuzes

- **"Gedurende twee jaren na die datum", art. 28 en 30.** Van 1 januari tot en met 31 december twee jaar later. Telt men vanaf de dag erna, dan komt er één dag bij.
- **Termijnen van ten hoogste drie maanden** verlengt de Algemene termijnenwet als zij in een weekend of op een feestdag eindigen. Dat geldt hier ook voor
  termijnen die een bestuur binden.
- **Werkdag, art. 56 lid 3.** Een dag die volgens de Algemene termijnenwet meetelt. De wet omschrijft het woord niet.
- **Commissie van provincies, art. 19 lid 2.** De commissie van art. 15 moet stoppen als de minister zich meldt, net als gedeputeerde staten.
- **Dag van de gewone verkiezingen, art. 56e.** De dag van de stemming. Met de dag van de kandidaatstelling is de uitkomst dezelfde, want ook die ligt na 1 januari.

De memorie van toelichting en rechtspraak zijn voor deze keuzes niet geraadpleegd.

## Niet uitgewerkt

- Art. 1 lid 1 onder c (10% bij een provinciegrens) en art. 2 lid 1 (kaarten).
- Art. 47 (comptabel beheer), 49, 50 lid 2 en 3, 51 lid 2 en 79 (voorbereiding in overleg).
- Art. 54, 55 lid 3 tot en met 7 en 56 lid 1 en 2: het kiezersregister, afwijkende termijnen, lijstnummers, stembureaus en geloofsbrieven.
- Art. 57 lid 2 en 3, 58, 59 lid 3, 60 lid 3 en 61: scholen, transitievergoeding, instructies en personeel van gemeenschappelijke regelingen. Boek 7 BW staat nog niet in Lean.
- Art. 67–69, 70 lid 3 en 4, 71, 72, 73, 74 lid 1 tot en met 3 en 76: onderwijs, inzage in archief, adressen, bijstand, dienstplicht, wegenlegger en notarissen.
- Art. 38 lid 2: het toezicht op waterschappen. Art. 95, 97 en 98: slotbepalingen.
- Belangenafwegingen, zoals "zwaarwegende redenen" in art. 55 lid 2, zijn open normen.

Dit model is niet door een jurist gecontroleerd.
