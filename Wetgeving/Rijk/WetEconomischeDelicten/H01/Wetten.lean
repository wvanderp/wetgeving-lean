/-!
# Wet op de economische delicten: de regelingen uit art. 1 en 1a

De 135 wetten en Europese verordeningen waarvan art. 1 en 1a voorschriften noemen, met hun nummer in het
Basiswettenbestand. Een Europese verordening heeft daar geen nummer; het Burgerlijk Wetboek heeft er een
per boek.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Een regeling die art. 1 of 1a noemt. -/
inductive Wet where
  | aanpassingswetAlgemeneDouanewet
  | aanpassingswetTwaalfdeRichtlijn
  | alcoholwet
  | algemeneDouanewet
  | algemeneWetBestuursrecht
  | arbeidsomstandighedenwet
  | arbeidstijdenwet
  | bankwet1998
  | binnenvaartwet
  | bodemproductiewet1939
  | buitengewoonBesluitArbeidsverhoudingen1945
  | burgerlijkWetboek
  | distributiewet
  | drinkwaterwet
  | energiewet
  | erfgoedwet
  | geneesmiddelenwet
  | hamsterwet
  | handelsregisterwet2007
  | implementatiewetUboTrusts
  | kernenergiewet
  | landbouwkwaliteitswet
  | landbouwuitvoerwet1938
  | landbouwwet
  | luchtvaartwet
  | meststoffenwet
  | metrologiewet
  | mijnbouwwet
  | noodwetFinancieelVerkeer
  | noodwetVoedselvoorziening
  | omgevingswet
  | overgangswetElektriciteitsproductiesector
  | plantgezondheidswet
  | prijzennoodwet
  | prijzenwet
  | reconstructiewetConcentratiegebieden
  | sanctiewet1977
  | scheepvaartverkeerswet
  | spoorwegwet
  | tabaksEnRookwarenwet
  | telecommunicatiewet
  | uitvoeringswetEesv
  | uitvoeringswetVerdragBiologischeWapens
  | uitvoeringswetVerdragChemischeWapens
  | uitvoeringswetVerordening11Eeg
  | verordening1210_2010
  | verordening1338_2001
  | verordening1435_2003
  | verordening2016_1011
  | verordening2017_1129
  | verordening2019_452
  | verordening2023_1114
  | verordening2100_94
  | verordening2137_85
  | verordening2157_2001
  | verordening2271_96
  | verordening596_2014
  | verordening600_2014
  | visserijwet1963
  | waarborgwet2019
  | warenwet
  | wedervergeldingswetZeescheepvaart
  | wegenverkeerswet1994
  | wetAansprakelijkheidOlietankschepen
  | wetAgrarischGrondverkeer
  | wetAllocatieArbeidskrachtenDoorIntermediairs
  | wetAmbtelijkToezichtBijOpenbareVerkopingen
  | wetArbeidVreemdelingen
  | wetBemanningZeeschepen
  | wetBeschermingAntarctica
  | wetBestrijdingMaritiemeOngevallen
  | wetCapaciteitsbeheersingBinnenvaartvloot
  | wetDieren
  | wetExplosievenVoorCivielGebruik
  | wetFinancieleBetrekkingenBuitenland1994
  | wetGewasbeschermingsmiddelenEnBiociden
  | wetGiraalEffectenverkeer
  | wetGoedkeuringEnUitvoeringMarkhamOvereenkomst
  | wetHavenstaatcontrole
  | wetImplementatieNagoyaProtocol
  | wetInformatieUitwisselingNetten
  | wetInzakeSpaarbewijzen
  | wetKabelbaaninstallaties
  | wetKinderopvang
  | wetKwaliteitIncassodienstverlening
  | wetKwaliteitKlachtenEnGeschillenZorg
  | wetLadenEnLossenZeeschepen
  | wetLokaalSpoor
  | wetLuchtvaart
  | wetMarktordeningGezondheidszorg
  | wetMilieubeheer
  | wetMinimumeisenLegkippen
  | wetMinimumloonEnMinimumvakantiebijslag
  | wetOpBijzondereMedischeVerrichtingen
  | wetOpDeFormeelBuitenlandseVennootschappen
  | wetOpDeKansspelen
  | wetOpDeLoonvorming
  | wetOpDeOndernemingsraden
  | wetOpDeSociaaleconomischeRaad
  | wetOpHetConsumentenkrediet
  | wetOpHetFinancieelToezicht
  | wetOpHetNotarisambt
  | wetParticuliereBeveiligingsorganisatiesEnRecherchebureaus
  | wetPersonenvervoer2000
  | wetPleziervaartuigen2016
  | wetPrecursorenVoorExplosieven
  | wetPubliekeGezondheid
  | wetRuimtevaartactiviteiten
  | wetSchadefondsOlietankschepen
  | wetScheepsuitrusting2016
  | wetStrategischeDiensten
  | wetTerBeschermingKoopvaardij
  | wetToezichtAccountantsorganisaties
  | wetToezichtTrustkantoren2018
  | wetUitvoeringEUHandelingenEnergieEfficientie
  | wetUitvoeringInternationaalEnergieprogramma
  | wetVeiligheidEnKwaliteitLichaamsmateriaal
  | wetVeiligheidsregios
  | wetVeiligheidstoetsInvesteringen
  | wetVerbodPelsdierhouderij
  | wetVervoerBederfelijkeLevensmiddelen
  | wetVervoerGevaarlijkeStoffen
  | wetVervoerOverZee
  | wetVerzekeringZeeschepen
  | wetVoorkomingMisbruikChemicalien
  | wetVoorkomingVerontreinigingDoorSchepen
  | wetVoorraadvormingAardolieproducten2012
  | wetWegvervoerGoederen
  | wetWindenergieOpZee
  | wijzigingswetAfvalstoffen1993
  | wijzigingswetTaxivervoer
  | winkeltijdenwet
  | woningwet
  | wwft
  | zaaizaadEnPlantgoedwet2005
  deriving DecidableEq, Repr

/-- De naam van de regeling, bij lange titels ingekort. -/
def Wet.naam : Wet → String
  | .aanpassingswetAlgemeneDouanewet => "Aanpassingswet Algemene douanewet"
  | .aanpassingswetTwaalfdeRichtlijn =>
      "Wet van 19 december 1991, Stb. 710 (twaalfde richtlijn vennootschapsrecht)"
  | .alcoholwet => "Alcoholwet"
  | .algemeneDouanewet => "Algemene douanewet"
  | .algemeneWetBestuursrecht => "Algemene wet bestuursrecht"
  | .arbeidsomstandighedenwet => "Arbeidsomstandighedenwet"
  | .arbeidstijdenwet => "Arbeidstijdenwet"
  | .bankwet1998 => "Bankwet 1998"
  | .binnenvaartwet => "Binnenvaartwet"
  | .bodemproductiewet1939 => "Bodemproductiewet 1939"
  | .buitengewoonBesluitArbeidsverhoudingen1945 =>
      "Buitengewoon Besluit Arbeidsverhoudingen 1945"
  | .burgerlijkWetboek => "Burgerlijk Wetboek"
  | .distributiewet => "Distributiewet"
  | .drinkwaterwet => "Drinkwaterwet"
  | .energiewet => "Energiewet"
  | .erfgoedwet => "Erfgoedwet"
  | .geneesmiddelenwet => "Geneesmiddelenwet"
  | .hamsterwet => "Hamsterwet"
  | .handelsregisterwet2007 => "Handelsregisterwet 2007"
  | .implementatiewetUboTrusts =>
      "Implementatiewet registratie uiteindelijk belanghebbenden van trusts en soortgelijke juridische constructies"
  | .kernenergiewet => "Kernenergiewet"
  | .landbouwkwaliteitswet => "Landbouwkwaliteitswet"
  | .landbouwuitvoerwet1938 => "Landbouwuitvoerwet 1938"
  | .landbouwwet => "Landbouwwet"
  | .luchtvaartwet => "Luchtvaartwet"
  | .meststoffenwet => "Meststoffenwet"
  | .metrologiewet => "Metrologiewet"
  | .mijnbouwwet => "Mijnbouwwet"
  | .noodwetFinancieelVerkeer => "Noodwet financieel verkeer"
  | .noodwetVoedselvoorziening => "Noodwet voedselvoorziening"
  | .omgevingswet => "Omgevingswet"
  | .overgangswetElektriciteitsproductiesector => "Overgangswet elektriciteitsproductiesector"
  | .plantgezondheidswet => "Plantgezondheidswet"
  | .prijzennoodwet => "Prijzennoodwet"
  | .prijzenwet => "Prijzenwet"
  | .reconstructiewetConcentratiegebieden => "Reconstructiewet concentratiegebieden"
  | .sanctiewet1977 => "Sanctiewet 1977"
  | .scheepvaartverkeerswet => "Scheepvaartverkeerswet"
  | .spoorwegwet => "Spoorwegwet"
  | .tabaksEnRookwarenwet => "Tabaks- en rookwarenwet"
  | .telecommunicatiewet => "Telecommunicatiewet"
  | .uitvoeringswetEesv =>
      "Wet van 28 juni 1989, Stb. 245 (Europese economische samenwerkingsverbanden)"
  | .uitvoeringswetVerdragBiologischeWapens => "Uitvoeringswet verdrag biologische wapens"
  | .uitvoeringswetVerdragChemischeWapens => "Uitvoeringswet verdrag chemische wapens"
  | .uitvoeringswetVerordening11Eeg =>
      "Wet tot uitvoering van de Verordening No. 11 van de Raad van de Europese Economische Gemeenschap"
  | .verordening1210_2010 => "Verordening (EU) nr. 1210/2010 (echtheid van euromunten)"
  | .verordening1338_2001 => "Verordening (EG) nr. 1338/2001 (valsemunterij)"
  | .verordening1435_2003 =>
      "Verordening (EG) nr. 1435/2003 (Europese Coöperatieve Vennootschap)"
  | .verordening2016_1011 => "Verordening (EU) 2016/1011 (benchmarks)"
  | .verordening2017_1129 => "Verordening (EU) 2017/1129 (prospectus)"
  | .verordening2019_452 =>
      "Verordening (EU) 2019/452 (screening van buitenlandse directe investeringen)"
  | .verordening2023_1114 => "Verordening (EU) 2023/1114 (cryptoactiva)"
  | .verordening2100_94 => "Verordening (EG) nr. 2100/94 (communautair kwekersrecht)"
  | .verordening2137_85 =>
      "Verordening (EEG) nr. 2137/85 (Europese economische samenwerkingsverbanden)"
  | .verordening2157_2001 => "Verordening (EG) nr. 2157/2001 (Europese vennootschap)"
  | .verordening2271_96 =>
      "Verordening (EG) nr. 2271/96 (extraterritoriale wetgeving van derde landen)"
  | .verordening596_2014 => "Verordening (EU) nr. 596/2014 (marktmisbruik)"
  | .verordening600_2014 =>
      "Verordening (EU) nr. 600/2014 (markten in financiële instrumenten)"
  | .visserijwet1963 => "Visserijwet 1963"
  | .waarborgwet2019 => "Waarborgwet 2019"
  | .warenwet => "Warenwet"
  | .wedervergeldingswetZeescheepvaart => "Wedervergeldingswet zeescheepvaart"
  | .wegenverkeerswet1994 => "Wegenverkeerswet 1994"
  | .wetAansprakelijkheidOlietankschepen => "Wet aansprakelijkheid olietankschepen"
  | .wetAgrarischGrondverkeer => "Wet agrarisch grondverkeer"
  | .wetAllocatieArbeidskrachtenDoorIntermediairs =>
      "Wet allocatie arbeidskrachten door intermediairs"
  | .wetAmbtelijkToezichtBijOpenbareVerkopingen =>
      "Wet ambtelijk toezicht bij openbare verkopingen"
  | .wetArbeidVreemdelingen => "Wet arbeid vreemdelingen"
  | .wetBemanningZeeschepen => "Wet bemanning zeeschepen"
  | .wetBeschermingAntarctica => "Wet bescherming Antarctica"
  | .wetBestrijdingMaritiemeOngevallen => "Wet bestrijding maritieme ongevallen"
  | .wetCapaciteitsbeheersingBinnenvaartvloot => "Wet capaciteitsbeheersing binnenvaartvloot"
  | .wetDieren => "Wet dieren"
  | .wetExplosievenVoorCivielGebruik => "Wet explosieven voor civiel gebruik"
  | .wetFinancieleBetrekkingenBuitenland1994 => "Wet financiële betrekkingen buitenland 1994"
  | .wetGewasbeschermingsmiddelenEnBiociden => "Wet gewasbeschermingsmiddelen en biociden"
  | .wetGiraalEffectenverkeer => "Wet giraal effectenverkeer"
  | .wetGoedkeuringEnUitvoeringMarkhamOvereenkomst =>
      "Wet goedkeuring en uitvoering Markham-overeenkomst"
  | .wetHavenstaatcontrole => "Wet havenstaatcontrole"
  | .wetImplementatieNagoyaProtocol => "Wet implementatie Nagoya Protocol"
  | .wetInformatieUitwisselingNetten =>
      "Wet informatie-uitwisseling bovengrondse en ondergrondse netten en netwerken"
  | .wetInzakeSpaarbewijzen => "Wet inzake spaarbewijzen"
  | .wetKabelbaaninstallaties => "Wet kabelbaaninstallaties"
  | .wetKinderopvang => "Wet kinderopvang"
  | .wetKwaliteitIncassodienstverlening => "Wet kwaliteit incassodienstverlening"
  | .wetKwaliteitKlachtenEnGeschillenZorg => "Wet kwaliteit, klachten en geschillen zorg"
  | .wetLadenEnLossenZeeschepen => "Wet laden en lossen zeeschepen"
  | .wetLokaalSpoor => "Wet lokaal spoor"
  | .wetLuchtvaart => "Wet luchtvaart"
  | .wetMarktordeningGezondheidszorg => "Wet marktordening gezondheidszorg"
  | .wetMilieubeheer => "Wet milieubeheer"
  | .wetMinimumeisenLegkippen =>
      "Wet houdende vaststelling van minimumeisen voor het houden van legkippen"
  | .wetMinimumloonEnMinimumvakantiebijslag => "Wet minimumloon en minimumvakantiebijslag"
  | .wetOpBijzondereMedischeVerrichtingen => "Wet op bijzondere medische verrichtingen"
  | .wetOpDeFormeelBuitenlandseVennootschappen =>
      "Wet op de formeel buitenlandse vennootschappen"
  | .wetOpDeKansspelen => "Wet op de kansspelen"
  | .wetOpDeLoonvorming => "Wet op de loonvorming"
  | .wetOpDeOndernemingsraden => "Wet op de ondernemingsraden"
  | .wetOpDeSociaaleconomischeRaad => "Wet op de sociaaleconomische Raad"
  | .wetOpHetConsumentenkrediet => "Wet op het consumentenkrediet"
  | .wetOpHetFinancieelToezicht => "Wet op het financieel toezicht"
  | .wetOpHetNotarisambt => "Wet op het notarisambt"
  | .wetParticuliereBeveiligingsorganisatiesEnRecherchebureaus =>
      "Wet particuliere beveiligingsorganisaties en recherchebureaus"
  | .wetPersonenvervoer2000 => "Wet personenvervoer 2000"
  | .wetPleziervaartuigen2016 => "Wet pleziervaartuigen 2016"
  | .wetPrecursorenVoorExplosieven => "Wet precursoren voor explosieven"
  | .wetPubliekeGezondheid => "Wet publieke gezondheid"
  | .wetRuimtevaartactiviteiten => "Wet ruimtevaartactiviteiten"
  | .wetSchadefondsOlietankschepen => "Wet schadefonds olietankschepen"
  | .wetScheepsuitrusting2016 => "Wet scheepsuitrusting 2016"
  | .wetStrategischeDiensten => "Wet strategische diensten"
  | .wetTerBeschermingKoopvaardij => "Wet ter Bescherming Koopvaardij"
  | .wetToezichtAccountantsorganisaties => "Wet toezicht accountantsorganisaties"
  | .wetToezichtTrustkantoren2018 => "Wet toezicht trustkantoren 2018"
  | .wetUitvoeringEUHandelingenEnergieEfficientie =>
      "Wet uitvoering EU-handelingen energie-efficiëntie"
  | .wetUitvoeringInternationaalEnergieprogramma =>
      "Wet uitvoering Internationaal Energieprogramma"
  | .wetVeiligheidEnKwaliteitLichaamsmateriaal =>
      "Wet veiligheid en kwaliteit lichaamsmateriaal"
  | .wetVeiligheidsregios => "Wet veiligheidsregio’s"
  | .wetVeiligheidstoetsInvesteringen =>
      "Wet veiligheidstoets investeringen, fusies en overnames"
  | .wetVerbodPelsdierhouderij => "Wet verbod pelsdierhouderij"
  | .wetVervoerBederfelijkeLevensmiddelen =>
      "Wet grensoverschrijdend vervoer van aan bederf onderhevige levensmiddelen"
  | .wetVervoerGevaarlijkeStoffen => "Wet vervoer gevaarlijke stoffen"
  | .wetVervoerOverZee => "Wet vervoer over zee"
  | .wetVerzekeringZeeschepen => "Wet verzekering zeeschepen"
  | .wetVoorkomingMisbruikChemicalien => "Wet voorkoming misbruik chemicaliën"
  | .wetVoorkomingVerontreinigingDoorSchepen => "Wet voorkoming verontreiniging door schepen"
  | .wetVoorraadvormingAardolieproducten2012 => "Wet voorraadvorming aardolieproducten 2012"
  | .wetWegvervoerGoederen => "Wet wegvervoer goederen"
  | .wetWindenergieOpZee => "Wet windenergie op zee"
  | .wijzigingswetAfvalstoffen1993 =>
      "Wet van 13 mei 1993, Stb. 283 (Wet milieubeheer, afvalstoffen)"
  | .wijzigingswetTaxivervoer =>
      "Wet houdende wijziging van de Wet personenvervoer voor het taxivervoer (deregulering taxivervoer)"
  | .winkeltijdenwet => "Winkeltijdenwet"
  | .woningwet => "Woningwet"
  | .wwft => "Wet ter voorkoming van witwassen en financieren van terrorisme"
  | .zaaizaadEnPlantgoedwet2005 => "Zaaizaad- en plantgoedwet 2005"

/-- Het nummer in het Basiswettenbestand. -/
def Wet.bwb : Wet → Option String
  | .aanpassingswetAlgemeneDouanewet => some "BWBR0023754"
  | .aanpassingswetTwaalfdeRichtlijn => some "BWBR0005334"
  | .alcoholwet => some "BWBR0002458"
  | .algemeneDouanewet => some "BWBR0023746"
  | .algemeneWetBestuursrecht => some "BWBR0005537"
  | .arbeidsomstandighedenwet => some "BWBR0010346"
  | .arbeidstijdenwet => some "BWBR0007671"
  | .bankwet1998 => some "BWBR0009508"
  | .binnenvaartwet => some "BWBR0023009"
  | .bodemproductiewet1939 => some "BWBR0001996"
  | .buitengewoonBesluitArbeidsverhoudingen1945 => some "BWBR0002014"
  | .distributiewet => some "BWBR0001997"
  | .drinkwaterwet => some "BWBR0026338"
  | .energiewet => some "BWBR0050714"
  | .erfgoedwet => some "BWBR0037521"
  | .geneesmiddelenwet => some "BWBR0021505"
  | .hamsterwet => some "BWBR0002389"
  | .handelsregisterwet2007 => some "BWBR0021777"
  | .implementatiewetUboTrusts => some "BWBR0046156"
  | .kernenergiewet => some "BWBR0002402"
  | .landbouwkwaliteitswet => some "BWBR0002755"
  | .landbouwuitvoerwet1938 => some "BWBR0001990"
  | .landbouwwet => some "BWBR0002252"
  | .luchtvaartwet => some "BWBR0002267"
  | .meststoffenwet => some "BWBR0004054"
  | .metrologiewet => some "BWBR0019517"
  | .mijnbouwwet => some "BWBR0014168"
  | .noodwetFinancieelVerkeer => some "BWBR0003173"
  | .noodwetVoedselvoorziening => some "BWBR0002392"
  | .omgevingswet => some "BWBR0037885"
  | .overgangswetElektriciteitsproductiesector => some "BWBR0012088"
  | .plantgezondheidswet => some "BWBR0043194"
  | .prijzennoodwet => some "BWBR0003734"
  | .prijzenwet => some "BWBR0002353"
  | .reconstructiewetConcentratiegebieden => some "BWBR0013399"
  | .sanctiewet1977 => some "BWBR0003296"
  | .scheepvaartverkeerswet => some "BWBR0004364"
  | .spoorwegwet => some "BWBR0015007"
  | .tabaksEnRookwarenwet => some "BWBR0004302"
  | .telecommunicatiewet => some "BWBR0009950"
  | .uitvoeringswetEesv => some "BWBR0004579"
  | .uitvoeringswetVerdragBiologischeWapens => some "BWBR0003385"
  | .uitvoeringswetVerdragChemischeWapens => some "BWBR0007434"
  | .uitvoeringswetVerordening11Eeg => some "BWBR0002419"
  | .visserijwet1963 => some "BWBR0002416"
  | .waarborgwet2019 => some "BWBR0042284"
  | .warenwet => some "BWBR0001969"
  | .wedervergeldingswetZeescheepvaart => some "BWBR0003104"
  | .wegenverkeerswet1994 => some "BWBR0006622"
  | .wetAansprakelijkheidOlietankschepen => some "BWBR0002976"
  | .wetAgrarischGrondverkeer => some "BWBR0003386"
  | .wetAllocatieArbeidskrachtenDoorIntermediairs => some "BWBR0009616"
  | .wetAmbtelijkToezichtBijOpenbareVerkopingen => some "BWBR0002798"
  | .wetArbeidVreemdelingen => some "BWBR0007149"
  | .wetBemanningZeeschepen => some "BWBR0050681"
  | .wetBeschermingAntarctica => some "BWBR0009449"
  | .wetBestrijdingMaritiemeOngevallen => some "BWBR0037162"
  | .wetCapaciteitsbeheersingBinnenvaartvloot => some "BWBR0012950"
  | .wetDieren => some "BWBR0030250"
  | .wetExplosievenVoorCivielGebruik => some "BWBR0006803"
  | .wetFinancieleBetrekkingenBuitenland1994 => some "BWBR0006547"
  | .wetGewasbeschermingsmiddelenEnBiociden => some "BWBR0021670"
  | .wetGiraalEffectenverkeer => some "BWBR0003109"
  | .wetGoedkeuringEnUitvoeringMarkhamOvereenkomst => some "BWBR0005766"
  | .wetHavenstaatcontrole => some "BWBR0008999"
  | .wetImplementatieNagoyaProtocol => some "BWBR0037150"
  | .wetInformatieUitwisselingNetten => some "BWBR0040728"
  | .wetInzakeSpaarbewijzen => some "BWBR0003797"
  | .wetKabelbaaninstallaties => some "BWBR0016366"
  | .wetKinderopvang => some "BWBR0017017"
  | .wetKwaliteitIncassodienstverlening => some "BWBR0046685"
  | .wetKwaliteitKlachtenEnGeschillenZorg => some "BWBR0037173"
  | .wetLadenEnLossenZeeschepen => some "BWBR0017718"
  | .wetLokaalSpoor => some "BWBR0034363"
  | .wetLuchtvaart => some "BWBR0005555"
  | .wetMarktordeningGezondheidszorg => some "BWBR0020078"
  | .wetMilieubeheer => some "BWBR0003245"
  | .wetMinimumeisenLegkippen => some "BWBR0003684"
  | .wetMinimumloonEnMinimumvakantiebijslag => some "BWBR0002638"
  | .wetOpBijzondereMedischeVerrichtingen => some "BWBR0008974"
  | .wetOpDeFormeelBuitenlandseVennootschappen => some "BWBR0009191"
  | .wetOpDeKansspelen => some "BWBR0002469"
  | .wetOpDeLoonvorming => some "BWBR0002698"
  | .wetOpDeOndernemingsraden => some "BWBR0002747"
  | .wetOpDeSociaaleconomischeRaad => some "BWBR0002058"
  | .wetOpHetConsumentenkrediet => some "BWBR0004815"
  | .wetOpHetFinancieelToezicht => some "BWBR0020368"
  | .wetOpHetNotarisambt => some "BWBR0010388"
  | .wetParticuliereBeveiligingsorganisatiesEnRecherchebureaus => some "BWBR0008973"
  | .wetPersonenvervoer2000 => some "BWBR0011470"
  | .wetPleziervaartuigen2016 => some "BWBR0037546"
  | .wetPrecursorenVoorExplosieven => some "BWBR0037995"
  | .wetPubliekeGezondheid => some "BWBR0024705"
  | .wetRuimtevaartactiviteiten => some "BWBR0021418"
  | .wetSchadefondsOlietankschepen => some "BWBR0003400"
  | .wetScheepsuitrusting2016 => some "BWBR0038498"
  | .wetStrategischeDiensten => some "BWBR0030545"
  | .wetTerBeschermingKoopvaardij => some "BWBR0042278"
  | .wetToezichtAccountantsorganisaties => some "BWBR0019468"
  | .wetToezichtTrustkantoren2018 => some "BWBR0041583"
  | .wetUitvoeringEUHandelingenEnergieEfficientie => some "BWBR0029672"
  | .wetUitvoeringInternationaalEnergieprogramma => some "BWBR0003235"
  | .wetVeiligheidEnKwaliteitLichaamsmateriaal => some "BWBR0014682"
  | .wetVeiligheidsregios => some "BWBR0027466"
  | .wetVeiligheidstoetsInvesteringen => some "BWBR0046747"
  | .wetVerbodPelsdierhouderij => some "BWBR0032739"
  | .wetVervoerBederfelijkeLevensmiddelen => some "BWBR0003186"
  | .wetVervoerGevaarlijkeStoffen => some "BWBR0007606"
  | .wetVervoerOverZee => some "BWBR0003528"
  | .wetVerzekeringZeeschepen => some "BWBR0030651"
  | .wetVoorkomingMisbruikChemicalien => some "BWBR0007286"
  | .wetVoorkomingVerontreinigingDoorSchepen => some "BWBR0003642"
  | .wetVoorraadvormingAardolieproducten2012 => some "BWBR0032775"
  | .wetWegvervoerGoederen => some "BWBR0024800"
  | .wetWindenergieOpZee => some "BWBR0036752"
  | .wijzigingswetAfvalstoffen1993 => some "BWBR0005986"
  | .wijzigingswetTaxivervoer => some "BWBR0010955"
  | .winkeltijdenwet => some "BWBR0007952"
  | .woningwet => some "BWBR0005181"
  | .wwft => some "BWBR0024282"
  | .zaaizaadEnPlantgoedwet2005 => some "BWBR0018040"
  | _ => none

end Wetgeving.WetEconomischeDelicten
