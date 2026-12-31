# Gemeentewet

BWBR0005416, toestand van 2026-10-01, [brontekst](https://wetten.overheid.nl/BWBR0005416/2026-10-01).

Elk geldend artikel heeft een regel. Wat in de tekst niet klopt of opvalt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| `H01/Gemeentebestuur.lean` | 6 | raad, college, burgemeester (`Orgaan`) |
| `H01/Begripsbepalingen.lean` | 1–5, 310 | inwonertal, ingezetene, woonplaats |
| `H02/Samenstelling.lean` | 7–15 | raadsgrootte, vereisten, onverenigbare en verboden handelingen |
| `H02/Vergadering.lean` | 16–33 | oproep, elektronisch vergaderen, quorum, stemmen, beslotenheid, fracties |
| `H03/College.lean` | 34 | samenstelling van het college |
| `H03/Wethouders.lean` | 35–50 | aantal, benoeming, ontslag, inkomsten, verlof |
| `H03/Vergadering.lean` | 52–60 | vergaderen en ondertekenen door het college |
| `H04/Burgemeester.lean` | 61–81bis | benoeming, ontslag, waarneming |
| `H04a/Rekenkamer.lean` | 81a–81o | rekenkamer |
| `H04c/Ombudsman.lean` | 81p–81z | ombudsman |
| `H05/Commissies.lean` | 82–85 | raads-, bestuurs- en andere commissies |
| `H05a/Geheimhouding.lean` | 87–89 | opleggen, verstrekken, opheffen |
| `H06/Vergoedingen.lean` | 95–99 | vergoedingen voor raads- en commissieleden |
| `H07/SecretarisGriffier.lean` | 100–107e | secretaris en griffier |
| `H08/AlgemeneBepalingen.lean` | 108, 121, 125, 145 | autonomie en medebewind, bestuursdwang, termijnen |
| `H08/Verhouding.lean` | 108–122 | verhouding tot het Rijk en de provincie |
| `H08/Indeplaatsstelling.lean` | 123–124h | taakverwaarlozing |
| `H09/Raad.lean` | 147–156 | verordeningen, cameratoezicht, ophouding, delegatie |
| `H09/Voorstel.lean` | 147–155 | voorstellen, participatie, amendementen, vragen en interpellatie |
| `H09/OverlastBoete.lean` | 154b–154n | bestuurlijke boete voor overlast |
| `H09/Onderzoek.lean` | 155a–155h | onderzoek door de raad |
| `H09/Bekendmaking2020.lean` | 139, 142 | bekendmaking zoals die op 28 april 2020 gold |
| `H10/College.lean`, `H10/Uitoefening.lean` | 157–170 | bevoegdheden van college en burgemeester, mandaat, verantwoording |
| `H11/Burgemeester.lean`, `H11/OpenbareOrde.lean` | 171–180 | openbare orde, sluiting, nood, verantwoording |
| `H11a/Rekenkameronderzoek.lean` | 182–185a | onderzoek door de rekenkamer |
| `H12/Informatie.lean` | 186, 187 | regels voor de financiële stukken |
| `H13/Begroting.lean`, `H13/Jaarrekening.lean` | 189–211 | evenwicht, termijnen, goedkeuring, verplichte uitgaven |
| `H14/Controle.lean` | 212–215 | financiële verordeningen en accountant |
| `H15/Verordening.lean` | 216–219, 229c, 243, 244, 257 | gesloten stelsel, maatstaf, vrijstelling |
| `H15/OnroerendeZaakbelastingen.lean` | 220–221a | maatstaf, tarieven, wie betaalt, leegstand |
| `H15/AndereBelastingen.lean` | 222–229b | baat, forensen, toeristen, parkeren, honden, precario, riool, rechten |
| `H15/Belastingen.lean`, `H15/Heffing.lean` | 230–233a, 236–239, 242, 246a | wie heft, welke rijksregels gelden, aangifte, termijnen |
| `H15/Parkeernaheffing.lean` | 234, 235 | naheffing en wielklem |
| `H15/Invordering.lean` | 249–256 | betaaldag, verhaal, kwijtschelding |
| `H16/Goedkeuring.lean` | 259, 266 | goedkeuring |
| `H17/Vernietiging.lean` | 268–281a | schorsing, vernietiging, beroep |
| `Overgang/Overgangsrecht.lean` | 290–292 | overgangsrecht |
| `H11/Samenhang.lean` | 171–178 | stellingen over de grenzen van bevelen, sluitingen en noodrecht |
| `Samenhang/Grondwet.lean` | 6, 10, 13, 15, 23, 61, 108, 124, 147, 259, 268 | bewijzen dat deze artikelen binnen hoofdstuk 7 van de Grondwet blijven |
| `Samenhang/Rechtsvordering.lean` | 22, 57 | getuigen over het raadsdebat (nooit) en over het collegeberaad (wel), met art. 165 Wetboek van Burgerlijke Rechtsvordering |
| `Samenhang/Raadszetel.lean` | 10, 36a | van strafvonnis tot raadszetel: één persoon door het Wetboek van Strafrecht, de Kieswet, de Gemeentewet en de Grondwet |
| `Samenhang/Basisregistratie.lean` | 154e | de onbestelbare boete en het adres in de basisregistratie personen |
| `Samenhang/Administratieplicht.lean` | 236, 246a | geen administratieplicht voor gemeentelijke belastingen, tenzij een algemene maatregel van bestuur haar terughaalt |
| `Scenarios/VeroordeeldeWilInDeRaad.lean` | 10 | scenario: een inwoner met een ontzetting bij de raadsverkiezingen van 2022 en 2026 |

## Nagekeken

Op 31 december 2026: hoofdstuk XI (art. 170–180) naast de officiële tekst. Eén fout, hersteld: bij het bevel aan ouders (art. 172b lid 1 onder b) werden alleen begin en einde van het tijdvak
bekeken, waardoor een verbod van 5 uur 's ochtends tot 22 uur 's avonds ook als avondklok telde (`art172b_avondklok`).

Breekproef op `H11/`, alle 150 veranderingen: 75 bleven eerst onopgemerkt, na de stellingen in `H11/Samenhang.lean` geen enkele.

## Gewijzigd sinds de toestand van 31 januari 2024

De tekst van alle artikelen is met een script vergeleken. Gewijzigd zijn:

- **19a** (nieuw, **geldt vanaf 1 januari 2027**, Stb. 2026, 409 en 475): de raad kan dan bij uitzondering elektronisch vergaderen, maar niet besloten (`art19a_vanaf2027`).
- **81j, 81l–81n, 184, 185**: de raad neemt griffiepersoneel voor de rekenkamer aan; waterschappen kunnen meedoen.
- **124–124b en de bijlage**: een ingreep staat in het provinciaal blad of de Staatscourant, niet meer in het gemeenteblad. Er zijn twee wetten bij, waarvan een bij twee ministers.
- **150, 170**: participatie bij voorbereiding, uitvoering en evaluatie. Inspraak volgens de Awb geldt alleen nog als de raad daarvoor kiest. Het overgangsrecht voor bestaande verordeningen is niet nagegaan.
- **169 lid 5**: bij spoed achteraf inlichten geldt voor rechtsgedingen (e), niet meer voor civiele verdediging (f).
- **176 lid 1**: mededeling in het gemeenteblad na een andere bekendmaking.
- **207**: een beslistermijn voor de al ingezonden begroting; de oude leden 1 en 2 zijn nu 2 en 3.
- **221a** (nieuw): leegstandbelasting. **228**: de Energiewet vervangt de Elektriciteitswet 1998 en de Gaswet. **236**: art. 66a en 66b van de Algemene wet inzake rijksbelastingen gelden niet.

## Gekozen lezingen

De docstring bij de regel noemt steeds de andere lezing.

- **Eigen gemeente.** "Lid van de rekenkamer" en "ombudsman" in art. 13, 36b en 68 zijn die van de eigen gemeente.
- **Stemmen.** Een blanco briefje telt als deelneming, niet als uitgebrachte stem (art. 30 en 32).
- **Deeltijdwethouders.** De norm van art. 36 lid 4 wordt vergeleken met het hoogste aantal wethouders van lid 1.
- **Waarneming.** Art. 77 gaat als bijzondere regel voor art. 80.
- **Hogere regels.** Art. 122 ziet alleen op hogere regels die later komen dan de verordening.
- **Toezichtsbevoegdheden.** "5:15 tot en met 5:17" in art. 124e en 124g omvat ook art. 5:16a Awb.
- **Cameratoezicht.** De vier weken van art. 151c lid 9 gelden voor de beelden; andere gegevens volgen art. 8 lid 6 Wet politiegegevens.
- **Onbestelbare boete.** Art. 154e geldt ook als het opgegeven adres het adres in de basisregistratie is.
- **Gemeenschappelijk onderzoek.** Art. 155g lid 7 is letterlijk gelezen, met de verwijzing naar het vervallen art. 86.
- **Gebiedsverbod.** Art. 172a lid 5 geldt niet voor een bevel op grond van lid 2.
- **Sluiting.** De duur in art. 174a lid 3 loopt tot, niet tot en met, de einddatum.
- **Begroting.** Structureel evenwicht betekent dat structurele baten de structurele lasten dekken. Herstel is aannemelijk als het laatste jaar van de meerjarenraming in evenwicht is.
- **In hoofdzaak.** Bij de onroerende-zaakbelastingen is dat ten minste 70% van de waarde.
- **Verbod op draagkracht.** Art. 219 lid 2 verbiedt een inkomensafhankelijk tarief ook waar een andere regel de maatstaf voorschrijft.
- **Leegstand.** De twaalf maanden van art. 221a moeten bij het begin van het kalenderjaar voorbij zijn.
- **Forensen.** Nachten voor de openbare dienst tellen niet mee; de persoon is verder niet vrijgesteld (art. 223 lid 2).
- **Parkeren.** De tariefgronden van art. 225 lid 8 zijn een volledige lijst. Een huurder gaat voor een andere houder. Bij langer onbetaald parkeren wordt nageheven over de werkelijke duur, op hele uren naar boven.
- **Rechten en riool.** De baten van rechten worden per verordening met de lasten vergeleken, niet per dienst. Ook de rioolheffing mag niet meer opbrengen dan de kosten.
- **Wielklem.** Kon er geen bericht worden gestuurd, dan houdt dat de verkoop na drie maanden niet tegen (art. 235 lid 11).
- **Schorsing.** Is de minister van BZK zelf degene wie het aangaat, dan is overleg niet nodig (art. 274 lid 2).

Open normen en feiten zijn invoer: of iets nodig is voor de openbare orde, of een ruimte tot woning dient, wat een zaak waard is.

## Koppelingen

- **Awb**: goedkeuring (10.2.1), vernietiging en schorsing (10.2.2 en 10.2.3), toezicht, bestuursdwang en voorlopige voorziening.
- **Belastingen**: [Algemene wet inzake rijksbelastingen](../AlgemeneWetInzakeRijksbelastingen/README.md) en [Invorderingswet 1990](../Invorderingswet1990/README.md), met de artikelen die art. 236 en 249 uitzetten.
- **Politie en orde**: [Wet wapens en munitie](../WetWapensEnMunitie/README.md) (151b), [Politiewet 2012](../Politiewet2012/README.md) en [Wet politiegegevens](../WetPolitiegegevens/README.md) (151c), [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md) (151d), [Wegenverkeerswet 1994](../Wegenverkeerswet1994/README.md) (154, 225, 235), [Besluit bestuurlijke boete overlast](../BesluitBestuurlijkeBoeteOverlast/README.md) (154b).
- **Provinciewet**: de [Provinciewet](../Provinciewet/README.md) bewijst in haar `Samenhang/` per artikel waar zij gelijk is aan deze wet en waar zij verschilt.
- **Gemeente**: de [APV](../../Gemeente/Nissewaard/APVNissewaard2020/README.md) en andere regels van Nissewaard steunen op art. 149 en verder; de [machtiging gebiedsontzegging](../../Gemeente/Nissewaard/GebiedsontzeggingNissewaard/README.md) op art. 177.
- **Rechtspraak**: `H15/Belastingen.lean` dient de [zaak over aanmaningskosten in Renkum](../../../Rechtspraak/GerechtshofArnhemLeeuwarden/AanmaningskostenRenkumHof2025/README.md).

## Zonder regel

Geen enkel geldend artikel. Art. 139 en 142 zijn vervallen, maar staan er in de tekst van 2020 omdat de bekendmaking van de APV daaraan is getoetst.
