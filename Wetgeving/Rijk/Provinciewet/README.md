# Provinciewet

BWBR0005645, toestand van 2026-07-01, [brontekst](https://wetten.overheid.nl/BWBR0005645/2026-07-01). Op 26 december 2026 is dat de geldende tekst.

Elk geldend artikel heeft een regel, en elke regel doet mee in een andere regel of een stelling. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Naast de Gemeentewet

De Provinciewet volgt de [Gemeentewet](../Gemeentewet/README.md) vaak woord voor woord. Elk artikel is naast zijn tegenhanger gelegd. De feiten (een stemming, een geheim, een begroting) zijn in Lean dezelfde begrippen; heet een veld naar de raad of het
college, dan gaat het hier om provinciale of gedeputeerde staten. De regels staan hier zoals de Provinciewet ze geeft, en `Samenhang/` bewijst per regel dat zij gelijk is aan die van de Gemeentewet, of waar zij verschilt. Wie in een van beide wetten een
getal of voorwaarde verkeerd overneemt, laat zo'n bewijs mislukken.

De belangrijkste verschillen:

| Onderwerp | Provincie | Gemeente |
|---|---|---|
| leden (art. 8) | 39–55 | 9–45 |
| niet-Nederlanders (10) | nooit | na vijf jaar, EU-burgers meteen |
| deuren sluiten (23) | een tiende van de aanwezigen | een vijfde |
| bestuurders (35a) | 3–7, in deeltijd tot 9 | een vijfde van de raad, in deeltijd een kwart |
| woonplicht van de voorzitter (70) | geen ontheffing | tot drie jaar ontheffing |
| toezichthouder (121, 198, 207) | de minister | gedeputeerde staten, soms de minister |
| medebewind doorgeven (107), medewerking vorderen (146) | ja | nee |
| eigen belastingen (221) | opcenten, precario, rechten | twaalf |

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| [`H01/Provinciebestuur.lean`](H01/Provinciebestuur.lean), [`H01/Begripsbepalingen.lean`](H01/Begripsbepalingen.lean) | 1–6, 297 | organen, inwonertal, ingezetene |
| [`H02/Samenstelling.lean`](H02/Samenstelling.lean) | 7–16, 27, 35c, 40a, 40c, 64, 67, 68, 79f–79h, 79t, 98 | leden, onverenigbare betrekkingen, eed, verboden handelingen |
| [`H02/Vergadering.lean`](H02/Vergadering.lean) | 9, 17–33, 57 | vergaderen en stemmen |
| [`H02/DigitaalVergaderen.lean`](H02/DigitaalVergaderen.lean) | 19a, nieuw 20 | **geldt pas vanaf 1 januari 2027** |
| [`H03/Gedeputeerden.lean`](H03/Gedeputeerden.lean), [`H03/Vergadering.lean`](H03/Vergadering.lean) | 34–60 | gedeputeerden en gedeputeerde staten |
| [`H04/Commissaris.lean`](H04/Commissaris.lean) | 61–79 | benoeming, rechtspositie, waarneming |
| [`H04a/Rekenkamer.lean`](H04a/Rekenkamer.lean), [`H04c/Ombudsman.lean`](H04c/Ombudsman.lean) | 79a–79aa | rekenkamer en ombudsman |
| [`H05/Commissies.lean`](H05/Commissies.lean), [`H05a/Geheimhouding.lean`](H05a/Geheimhouding.lean), [`H06/Vergoedingen.lean`](H06/Vergoedingen.lean), [`H07/SecretarisGriffier.lean`](H07/SecretarisGriffier.lean) | 80–104e | commissies, geheimen, vergoedingen, ondersteuning |
| [`H08/AlgemeneBepalingen.lean`](H08/AlgemeneBepalingen.lean), [`H08/Indeplaatsstelling.lean`](H08/Indeplaatsstelling.lean) | 105–141, 153, 165 | autonomie, het Rijk, taakverwaarlozing, bestuursdwang |
| [`H09/Staten.lean`](H09/Staten.lean), [`H09/Onderzoek.lean`](H09/Onderzoek.lean) | 143–156 | verordeningen, straf, overdracht, onderzoek |
| [`H10/GedeputeerdeStaten.lean`](H10/GedeputeerdeStaten.lean), [`H10/Geschillen.lean`](H10/Geschillen.lean) | 158–174, 180 | bevoegdheden, verantwoording, administratieve geschillen |
| [`H11/Commissaris.lean`](H11/Commissaris.lean), [`H11a/Rekenkameronderzoek.lean`](H11a/Rekenkameronderzoek.lean) | 175–186a | ambtsinstructie, onderzoek door de rekenkamer |
| [`H12/`](H12/Informatie.lean), [`H13/`](H13), [`H14/`](H14/Controle.lean) | 190–219 | informatie, begroting, jaarrekening, controle |
| [`H15/Verordening.lean`](H15/Verordening.lean), [`H15/Opcenten.lean`](H15/Opcenten.lean), [`H15/Heffing.lean`](H15/Heffing.lean), [`H15/Invordering.lean`](H15/Invordering.lean) | 220–232h | belastingen |
| [`H17/Goedkeuring.lean`](H17/Goedkeuring.lean), [`H18/Vernietiging.lean`](H18/Vernietiging.lean), [`Overgang/Overgangsrecht.lean`](Overgang/Overgangsrecht.lean) | 253–283 | goedkeuring, vernietiging, overgangsrecht |
| [`Samenhang/`](Samenhang) | | de Gemeentewet per hoofdstuk, [Grondwet](Samenhang/Grondwet.lean), [Kieswet](Samenhang/Kieswet.lean), [Awb](Samenhang/Rechtsbescherming.lean), [Wet open overheid](Samenhang/WetOpenOverheid.lean) |

## Koppelingen

- [Grondwet](../Grondwet/README.md): art. 124–127, 129–132. Alle verwijzingen van hoofdstuk 7 naar deze wet zijn bewezen.
- [Kieswet](../Kieswet/README.md): kiezen en gekozen worden (B 2), opvolging (W 2, W 4), aftreden (C 4), verlof (X 10), vervallenverklaring (X 7).
- [Awb](../AlgemeneWetBestuursrecht/README.md): administratief beroep, goedkeuring, vernietiging, toezicht, en welke rechter bevoegd is. [Bekendmakingswet](../Bekendmakingswet/README.md) art. 19. [Wet open overheid](../WetOpenOverheid/README.md) art. 5.1, 4.1
  en de bijlage.
- [Wet gemeenschappelijke regelingen](../WetGemeenschappelijkeRegelingen/README.md): doet er een provincie mee, dan rekent die wet met de regels van hier voor vergaderen, geheimen, vergoedingen, begroting en belastingen. Andersom gebruiken de rekenkamer, het
  onderzoek en de belastingambtenaar haar vormen en hoofdstukken.
- Wat nog niet kan, staat als `vereist` bij de regel; `lake exe wetgeving nodig Provinciewet` toont het. Het zijn vooral de [Wet op de motorrijtuigenbelasting 1994](../WetOpDeMotorrijtuigenbelasting1994/README.md), de Financiële-verhoudingswet, de
  Invorderingswet 1990 en de Wet op de Raad van State.

## Komt eraan

De Wet digitaal vergaderen decentrale overheden (Stb. 2026, 409, art. II) gaat in op 1 januari 2027 (Stb. 2026, 475). Zij voegt art. 19a toe en wijzigt art. 20, 29, 80 en 81. De wetstekst in het Basiswettenbestand heeft dat nog niet;
`art19a_vanaf2027` bewijst vanaf welke dag het kan. Bij het bijwerken schuiven art. 20 lid 2 en 3 door naar lid 3 en 4.

## Gekozen lezingen

Bij de gelijke artikelen gelden dezelfde keuzes als bij de Gemeentewet. Daarnaast:

- **Vrijwillige hulpverleners.** De uitzondering geldt voor de ambtenaar, ook waar art. 35c en 79f naar een verkeerde letter wijzen.
- **Tijdbesteding.** Art. 35a lid 4 wordt vergeleken met zeven voltijdse gedeputeerden, omdat het letterlijk niets begrenst.
- **Statenlid en gedeputeerde.** Tijdelijk beide kan alleen in dezelfde provincie, ook bij art. 13 lid 2.
- **Waarneming.** Art. 75 gaat als bijzondere regel voor art. 78.
- **Bezoldiging van de commissaris.** De verwijzingen in art. 65 zijn gelezen als die in art. 66 Gemeentewet.
- **Massa van een auto.** Tussen twee regels van de tabel van art. 222 wordt afgerond zoals in de Wet op de motorrijtuigenbelasting 1994.
- **Raad van State bij goedkeuring.** Art. 259 lid 3 zegt niet uitdrukkelijk dat zij moet worden gehoord; de regel eist het dus niet.

## Historische opcenten

[H15/Opcenten2026.lean](H15/Opcenten2026.lean) bewaart het oude art. 222 lid 4 en rekent met het
plafond van art. 84a lid 2 van de Wet op de motorrijtuigenbelasting 1994. Beide bepalingen zijn per
1 januari 2027 vervallen.

## Wat ontbreekt

- De algemene maatregelen van bestuur waar de wet naar verwijst zijn niet opgezocht: de ambtsinstructie van de commissaris, het rechtspositiebesluit en het besluit begroting en verantwoording.
- Het maximum van 144,00 opcenten is dat van de geldende tekst; de ministeriële regeling voor 2027 is niet opgezocht.
- Wat het inwonertal van een echte provincie is, staat hier niet. De regels zijn niet op een bestaande provincie toegepast.
