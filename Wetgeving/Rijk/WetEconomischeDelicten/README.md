# Wet op de economische delicten

BWBR0002063, toestand van 2026-11-10, [brontekst](https://wetten.overheid.nl/BWBR0002063/2026-11-10).

Veel wetten bevatten zelf geen straf. Zij staan in art. 1 of 1a van deze wet, en die bepaalt dan of een overtreding een misdrijf is en welke straf erop staat. Alle 81 geldende artikelen staan in Lean.

## Is dit een economisch delict?

```lean
({ wet := .wetMilieubeheer, artikel := nr!"10.2", lid := some 1 } : Voorschrift).feitsoort true  -- some .misdrijf
```

- `Voorschrift.vindplaatsen` geeft de categorieën, met de voorwaarden die de wet stelt.
- `Voorschrift.categorieen` geeft de categorieën waarvan alle voorwaarden in `vervuld` staan. Leeg betekent: geen economisch delict.
- `Voorschrift.feitsoort opzettelijk` geeft misdrijf, overtreding of `none`; `art6_maximum` geeft het strafmaximum.

Een voorschrift uit een besluit of verordening krijgt het nummer van het wetsartikel waarop het berust.

## Uitgewerkt

- [H01/Wetten.lean](H01/Wetten.lean), [H01/Artikel1.lean](H01/Artikel1.lean) en [H01/Artikel1a.lean](H01/Artikel1a.lean): de volledige lijsten van art. 1 en 1a, met 1338 bepalingen uit 135 regelingen. [H01/Notatie.lean](H01/Notatie.lean) legt de notatie uit.
- [H01/Delicten.lean](H01/Delicten.lean): opzoeken in de lijsten, misdrijf of overtreding, deelneming en poging (art. 1–4), en de weg via de [Omgevingswet](../Omgevingswet/README.md) voor vergunningen uit een APV (`art1a_lokaleVergunning`).
- [H01/Artikel1aTot2026.lean](H01/Artikel1aTot2026.lean): de oude indeling van art. 10.60 Wet milieubeheer. Zij blijft gelden voor transporten van afval die volgens de oude Europese verordening zijn gemeld (art. V van Stb. 2026, 330).
- [H01/Samenloop.lean](H01/Samenloop.lean): bewezen is dat geen bepaling zonder voorwaarde in twee categorieën staat.
- [H02/Straffen.lean](H02/Straffen.lean) en [H02/Uitvoering.lean](H02/Uitvoering.lean): straffen, maatregelen, bewind en overlijden (art. 5–16). De boetes komen uit het [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md).
- [H03/Opsporing.lean](H03/Opsporing.lean): opsporingsambtenaren en hun bevoegdheden (art. 17–26). Voor een woning geldt ook de [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md).
- [H03/Kostenbeslag.lean](H03/Kostenbeslag.lean): beslag om de kosten van vernietiging later te kunnen innen (art. 18a, sinds 1 januari 2026), met art. 94a en 103 Wetboek van Strafvordering.
- [H04/VoorlopigeMaatregelen.lean](H04/VoorlopigeMaatregelen.lean): bevelen van officier en gerecht, duur, beroep en tegemoetkoming (art. 28–32a), met termijnen volgens de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md).
- [H05/Ontduiking.lean](H05/Ontduiking.lean): handelen in strijd met een straf of maatregel, en nietigheid (art. 33–35).
- [H06/Strafbeschikking.lean](H06/Strafbeschikking.lean): art. 36, met art. 257a [Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md).
- [H07/Berechting.lean](H07/Berechting.lean): titel VII, VIII en IX (art. 38–55).
- [H11/Samenwerking.lean](H11/Samenwerking.lean) en [H12/Overgang.lean](H12/Overgang.lean): art. 58–87.
- [Samenhang/](Samenhang/): verboden energiehandel is ook zonder opzet een misdrijf, en de lichte straf voor gedoogplichten mist een artikel.
- [Samenhang/Procesgang.lean](Samenhang/Procesgang.lean): hoe de titels in één zaak op elkaar aansluiten, van een geweigerde vordering tot het bewind en het overlijden van de veroordeelde.
- [Samenhang/Handelsregister.lean](Samenhang/Handelsregister.lean): een bewind hoort in het handelsregister als de onderneming daarin staat (art. 11 lid 2 met de [Handelsregisterwet 2007](../Handelsregisterwet2007/README.md)).
- [Samenhang/Grondwet.lean](Samenhang/Grondwet.lean): een besluit geeft het voorschrift, deze wet de straf (art. 89 lid 2 Grondwet).

## Hoe de lijsten zijn gecontroleerd

De lijsten zijn met een script uit de officiële XML gemaakt. Clausules als "voor zover …" zijn met de hand ingekort. Daarna is per vermelding gecontroleerd of elk gecodeerd artikel in Lean staat en of de leden overeenkomen met de rangtelwoorden in de tekst. De clausules zelf zijn alleen gelezen, niet automatisch vergeleken.

Op 26 december 2026 zijn de lijsten opnieuw per vermelding vergeleken, nu met de tekst van 10 november 2026. Ook is per vermelding nagegaan of het artikel en het lid in de genoemde wet nog bestaan. Of een artikel dat nog bestaat inmiddels over iets anders gaat, is niet nagekeken. Europese verordeningen zijn niet vergeleken.

## Nagekeken

Op 1 januari 2027 zijn art. 3 tot en met 59 lid voor lid naast de officiële tekst gelegd: geen fouten.

## Interpretatiekeuzes

- **Twee categorieën.** Voldoet een feit aan de voorwaarden van twee categorieën, dan telt de zwaarste. De wet zegt dit niet.
- **Reeksen.** "12 tot en met 19" bevat ook ingevoegde artikelen als 15a, maar niet 19a.
- **Clausule aan het eind van een vermelding.** Bij de Algemene douanewet, Sanctiewet 1977, Binnenvaartwet en Boek 2 van het Burgerlijk Wetboek geldt de clausule hier voor alle genoemde artikelen. Bij de Wet bemanning zeeschepen hoort zij bij art. 84, dat alleen de grondslag voor nadere regels is. Bij de andere regelingen geldt zij alleen voor het artikel waar zij bij staat.
- **Art. 5:20 Algemene wet bestuursrecht** staat in art. 1 onder 2° bij de Wet toezicht trustkantoren 2018. Hier telt het alleen bij het toezicht op die wet. Letterlijk zou elke weigering om mee te werken met een toezichthouder een economisch delict zijn.
- **Weigeren mee te werken, art. 26.** Wie volgens art. 24a niet hoeft mee te werken, is hier niet strafbaar. Art. 26 zegt dat niet uitdrukkelijk.
- **Ambtshalve bevel, art. 29.** Behandelt het gerecht de zaak op zijn zitting, dan kan het hier ook tijdens de behandeling een maatregel bevelen.
- **Handelsregister, art. 11 lid 2.** Een onderneming die niet in het register staat, kan er geen bewind laten inschrijven. Dan volstaan de Staatscourant en een nieuwsblad.
- **Beroep van het openbaar ministerie, art. 30.** De termijn begint hier op de dag van de beschikking; de wet noemt alleen voor de verdachte een begin.

## Niet uitgewerkt

- Of een lagere regeling een voorschrift "als strafbaar feit" aanduidt. Dat staat in die regeling en is een voorwaarde in `vervuld`.
- De bepalingen uit andere wetten die nog niet in Lean staan of nog niet zijn gekoppeld. Zij staan als `vereist` in de code; `lake exe wetgeving nodig WetEconomischeDelicten` toont ze. De artikelen van het Wetboek van Strafvordering zijn wel gekoppeld.
- Art. 64–86 wijzigden in 1951 andere wetten. De officiële tekst geeft hun inhoud niet meer; in Lean staat alleen dat het wijzigingsartikelen zijn.
