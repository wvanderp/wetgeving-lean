# Waterschapswet

BWBR0005108, toestand van 1 januari 2026, [brontekst](https://wetten.overheid.nl/BWBR0005108/2026-01-01). Op 26 december 2026 is dat de geldende tekst.

Elk geldend artikel met een norm heeft een regel, en elke regel doet mee in een andere regel of een stelling. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Naast de Gemeentewet en de Provinciewet

Veel artikelen lijken op die voor [gemeenten](../Gemeentewet/README.md) en [provincies](../Provinciewet/README.md). De feiten (een stemming, een geheim, een aanslag) zijn in Lean dezelfde begrippen; heet een veld naar de raad of het college, dan gaat het hier om het
algemeen of het dagelijks bestuur. De regels staan hier zoals de Waterschapswet ze geeft, en `Samenhang/` bewijst waar zij gelijk zijn of verschillen.

| Onderwerp | Waterschap | Gemeente en provincie |
|---|---|---|
| bevoegdheid (art. 56) | alleen taken uit het reglement | de hele eigen huishouding |
| volksvertegenwoordiging (13) | 18–30, ook even; vier geborgde zetels | altijd oneven, alles gekozen |
| dagelijks bestuur (41) | uit het algemeen bestuur | geen lid van de raad of provinciale staten |
| staking van stemmen (38c) | geen besluit | uitstel, of de voorzitter beslist |
| getuigen over het debat (39) | verplicht | beschermd |
| vernietiging (156) | door gedeputeerde staten | bij koninklijk besluit |
| begroting (99) | nooit goedkeuring nodig | wel als zij niet sluit |
| belastingen (113) | vijf, met een formule voor de verdeling | twaalf en drie |

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Waterschap.lean`](H01/Waterschap.lean), [`H02/Reglement.lean`](H02/Reglement.lean) | 1–10, 164 | taken, organen, instellen en reglementeren |
| [`H04/Samenstelling.lean`](H04/Samenstelling.lean) | 12–14, 26, 28, 29 | geborgde zetels en de verkiezing met de Kieswet |
| [`H04/Vereisten.lean`](H04/Vereisten.lean) | 31–34, 47, 50, 51ae–51ah, 51an, 51d, 51e | wie lid kan zijn, onverenigbare betrekkingen, eed, verboden handelingen |
| [`H04/Lidmaatschap.lean`](H04/Lidmaatschap.lean), [`H04/Vergoeding.lean`](H04/Vergoeding.lean) | 15–24, 32a | toelating en vervanging bij de geborgde zetels |
| [`H04/Vergadering.lean`](H04/Vergadering.lean) | 35–39, 45 | vergaderen en stemmen |
| [`H04/DigitaalVergaderen.lean`](H04/DigitaalVergaderen.lean) | nieuw 35 en 37 | **geldt pas vanaf 1 januari 2027** |
| [`H05/DagelijksBestuur.lean`](H05/DagelijksBestuur.lean), [`H06/Voorzitter.lean`](H06/Voorzitter.lean) | 40–51a, 173 | benoeming, bezoldiging, verlof, waarneming |
| [`H06a/Rekenkamer.lean`](H06a/Rekenkamer.lean), [`H06a/Ombudsman.lean`](H06a/Ombudsman.lean), [`H12a/`](H12a/Rekenkameronderzoek.lean) | 51aa–51l, 97a–97e | rekenkamer en ombudsman |
| [`H08/Secretaris.lean`](H08/Secretaris.lean), [`H08a/Geheimhouding.lean`](H08a/Geheimhouding.lean) | 53–55d | secretaris en geheimen |
| [`H09/`](H09/AlgemeneBepalingen.lean), [`H10/`](H10/AlgemeenBestuur.lean), [`H11/`](H11/DagelijksBestuurEnVoorzitter.lean) | 56–97, 172 | bevoegdheden, keur, bestuursdwang, noodmaatregelen |
| [`H13/`](H13/Kosten.lean), [`H14/`](H14), [`H15/`](H15/Controle.lean) | 98–109c | kosten, begroting, jaarrekening, controle |
| [`H16/Belastingen.lean`](H16/Belastingen.lean) | 110–115a | het gesloten stelsel, precario, rechten |
| [`H17/Kostentoedeling.lean`](H17/Kostentoedeling.lean), [`H17/Watersysteemheffing.lean`](H17/Watersysteemheffing.lean) | 116–122b | watersysteemheffing en wegenheffing |
| [`H17b/Zuiveringsheffing.lean`](H17b/Zuiveringsheffing.lean) | 122c–122l, 166 | zuiveringsheffing en het overgangsrecht van 2026 |
| [`H18/Heffing.lean`](H18/Heffing.lean), [`H18/Invordering.lean`](H18/Invordering.lean) | 123–147 | heffen en innen |
| [`H21/Vernietiging.lean`](H21/Vernietiging.lean), [`Overgang/Evaluatie.lean`](Overgang/Evaluatie.lean) | 156–163, 165 | toezicht, verslagen |
| [`Samenhang/`](Samenhang) | | gemeente en provincie ([bestuur](Samenhang/Bestuur.lean), [bevoegdheden](Samenhang/Bevoegdheden.lean), [financiën](Samenhang/Financien.lean)), [Grondwet](Samenhang/Grondwet.lean), [Awb](Samenhang/Rechtsbescherming.lean), [Wet open overheid](Samenhang/WetOpenOverheid.lean), [Waterwet](Samenhang/Waterwet.lean) |

Zonder regel: art. 180, dat alleen de citeertitel geeft.

## Koppelingen

- [Kieswet](../Kieswet/README.md): de zetelverdeling onder de lijsten, opvolging, aftreden, het onderzoek van geloofsbrieven, verlof en vervallenverklaring.
- [Grondwet](../Grondwet/README.md) art. 133, [Awb](../AlgemeneWetBestuursrecht/README.md) (goedkeuring, vernietiging, bestuursdwang, welke rechter), [Omgevingswet](../Omgevingswet/README.md) art. 2.16, 2.17 en 2.39, [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md) art. 3:24 en de
  rangorde van schuldeisers.
- [Wet gemeenschappelijke regelingen](../WetGemeenschappelijkeRegelingen/README.md): doet er een waterschap mee, dan rekent die wet met de begroting, de belastingen en de onschendbaarheid van hier.
- De [Waterschapsverordening Hollandse Delta](../../Waterschap/HollandseDelta/WaterschapsverordeningHollandseDelta/README.md) steunt op art. 2.5 Omgevingswet; voor art. 56 van deze wet is dat medebewind.
- Wat nog niet kan, staat als `vereist` bij de regel; `lake exe wetgeving nodig Waterschapswet` toont het. Het zijn vooral de Wet waardering onroerende zaken, de Algemene wet inzake rijksbelastingen en de Invorderingswet 1990.

## De belastingen van 2026

De Wet van 10 februari 2025 (Stb. 2025, 63) geldt sinds 1 januari 2026. Zij verdeelt de kosten van het waterbeheer met een formule, laat woningen en andere gebouwen een eigen tarief hebben en zet elk bedrijf eerst in klasse acht. Overgangsrecht is er alleen voor de
zuiveringsheffing: wie in een andere klasse zat, houdt die hooguit tot 2036 (art. 166). Voor de watersysteemheffing is er geen.

De **verontreinigingsheffing** staat niet in deze wet maar in hoofdstuk 7 van de Waterwet. Art. 113 en 128a verwijzen ernaar. De [Waterwet](../Waterwet/README.md) rekent met art. 122g–122k en 166 van deze wet; [`Samenhang/Waterwet.lean`](Samenhang/Waterwet.lean) legt de verbanden de andere kant op.

## Komt eraan

De Wet digitaal vergaderen decentrale overheden (Stb. 2026, 409, art. III) gaat in op 1 januari 2027 (Stb. 2026, 475). Zij voegt art. 37 en een nieuw art. 35 lid 2 toe. `art37_vanaf2027` bewijst vanaf welke dag het kan. Bij het bijwerken schuiven de leden van art. 35 op.

## Gekozen lezingen

- **Formules voor de kosten (art. 120).** De uitkomst is een fractie, geen percentage. Lean rekent met de gebroken macht zelf en bewijst een boven- en ondergrens.
- **Dertig procent afwijken (art. 120 lid 7)** is een deel van het kostendeel, geen procentpunten. **Opslagen (art. 122 lid 4)** worden opgeteld.
- **Aftreden van het dagelijks bestuur (art. 41 lid 4).** Wat het eerst komt: de helft is benoemd, of drie maanden zijn voorbij.
- **Melden voor vernietiging (art. 158).** Binnen twee dagen, zoals in de Provinciewet.
- **Vrijwillige hulpverleners.** De uitzondering geldt voor de ambtenaar, ook waar art. 51af naar een verkeerde letter wijst.
- **Zetels bij een fusie (art. 29).** Restzetels gaan naar de grootste overschotten.
- **Evenwicht (art. 99)** betekent dat de baten de lasten dekken, of dat het laatste jaar van de meerjarenraming sluit.
- **Gemeenten die deels in het waterschap liggen.** Of een adres binnen het gebied valt, is invoer.

## Wat ontbreekt

- De reglementen van de waterschappen, het Rechtspositiebesluit, het Waterschapsbesluit en de ministeriële regelingen waar de wet naar verwijst, zijn niet opgezocht. Wat zij over vergaderen, staking van stemmen en het aantal leden zeggen, weet het model dus niet.
- De regels zijn niet op een bestaand waterschap toegepast: aantallen inwoners en hectaren in voorbeelden zijn verzonnen.
