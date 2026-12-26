import Basis.Verwijzing
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Notatie
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Wetten

/-!
# Wet op de economische delicten, art. 1: de lijst van economische delicten

Bron: BWBR0002063, toestand van 10 november 2026; art. 1 luidt zo sinds 22 september 2026. Onder 1°–4° volledig, in de
volgorde van de wet; onder 5° staat in `Delicten.lean`. De notatie staat in `Notatie.lean`. De lijst is met
een script uit de officiële XML gemaakt; clausules zijn met de hand ingekort.

Een vermelding geldt voor "voorschriften, gesteld bij of krachtens" de bepaling. Een voorschrift uit een
besluit krijgt dus het nummer van het wetsartikel waarop het berust.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Een regeling met de bepalingen die art. 1 of 1a van haar noemt. -/
structure Vermelding where
  wet : Wet
  /-- Een voorwaarde die voor alle genoemde bepalingen geldt. -/
  mits : Option String
  bepalingen : List Bepaling
  deriving DecidableEq, Repr

/-- Schrijfwijze voor de lijsten: regeling, eventueel een algemene voorwaarde, bepalingen. -/
def Vermelding.van (wet : Wet) (bepalingen : List Bepaling) (mits : Option String := none) : Vermelding :=
  ⟨wet, mits, bepalingen⟩

/-- Art. 1 onder 1°. -/
@[artikel "1"]
def art1_onder1 : List Vermelding := [
    .van .aanpassingswetAlgemeneDouanewet bepalingen!"49 lid 1",
    .van .algemeneDouanewet
      (mits := "voor goederen die als strategische goederen zijn aangemerkt")
      bepalingen!"1:4 lid 1,2; 3:1",
    .van .arbeidsomstandighedenwet
      bepalingen!"6 lid 1 (eerste volzin); 28 lid 6,7; 28a lid 6; 32; 6 lid 1 (tweede volzin, voor zover \
      aangewezen als strafbare feiten); 16 lid 10 (voor zover aangewezen als strafbare feiten)",
    .van .arbeidstijdenwet
      bepalingen!"8:3; 8:3a lid 6; 11:3 (een niet naleven als daar bedoeld)",
    .van .distributiewet bepalingen!"4; 5; 6; 7; 8; 15 lid 2,4,5; 16; 17",
    .van .drinkwaterwet bepalingen!"4 lid 1; 21; 22; 23; 25 t/m 35; 38; 49; 51",
    .van .geneesmiddelenwet
      bepalingen!"18 lid 1; 28 lid 1; 34; 37 lid 3; 38 lid 1; 39 lid 1; 40 lid 1,2; 61 lid 1; 62 lid 1,3; \
      67; 67a lid 1",
    .van .hamsterwet bepalingen!"3; 4",
    .van .landbouwwet bepalingen!"19",
    .van .mijnbouwwet
      bepalingen!"6; 13; 22 lid 5; 23; 24b; 24w; 24y; 24z; 24al; 25; 29 lid 1,3,4; 31d lid 1; 31i; 33; \
      33a; 34 lid 1,3; 36 lid 2,3; 39; 41; 42; 44; 44a lid 1,4; 44b lid 1,3; 44c lid 1,2,4; \
      45; 45b; 45c; 45d; 45e; 45f; 45g; 45h; 45i; 45j; 45k; 45l; 45m; 45n; 45o; 45p; 45q; 46; \
      47; 48; 49; 50; 51; 52; 52g lid 1 onder b; 52g lid 3; 91 lid 2; 97e lid 1; 102; \
      120; 123; 130; 151",
    .van .noodwetFinancieelVerkeer bepalingen!"3; 4; 5; 6; 11; 12; 17; 18; 26; 28 lid 2",
    .van .noodwetVoedselvoorziening
      bepalingen!"6; 7; 9; 10; 11 lid 2; 12; 13; 22; 23; 24 lid 1; 25; 29",
    .van .overgangswetElektriciteitsproductiesector bepalingen!"8 lid 2; 12",
    .van .prijzennoodwet
      bepalingen!"5; 6 lid 2; 8 (voor zover aangeduid als strafbare feiten); 9 (voor zover aangeduid als \
      strafbare feiten)",
    .van .sanctiewet1977
      (mits := "voor zover betrekking hebbend op de onderwerpen van artikel 3")
      bepalingen!"2; 7; 9",
    .van .spoorwegwet bepalingen!"96 lid 2",
    .van .telecommunicatiewet
      bepalingen!"3.13 lid 1; 3.22; 10.1; 10.11 lid 2; 10.11c; 10.11d; 10.15 lid 1; 10.17 lid 1; 11a.1 lid \
      5,6; 14a.9 lid 2; 18.9",
    .van .uitvoeringswetVerdragBiologischeWapens bepalingen!"2 lid 1,3; 3; 4",
    .van .uitvoeringswetVerdragChemischeWapens bepalingen!"2; 3 lid 1",
    .van .verordening2023_1114 bepalingen!"89; 91",
    .van .verordening596_2014 bepalingen!"14; 15",
    .van .wetAllocatieArbeidskrachtenDoorIntermediairs bepalingen!"22 lid 6",
    .van .wetArbeidVreemdelingen bepalingen!"17b lid 6",
    .van .wetDieren
      bepalingen!"2.2 lid 5; 2.2 lid 9,10 (onderwerpen van lid 10 onder a, e en n, en onder r voor \
      regels als bedoeld onder e); 2.7 lid 1,2 (onderwerpen van lid 2 onder a, 1°); 2.10 lid \
      2,3,4; 2.12; 2.17; 2.18 lid 1,2; 2.20; 2.22 lid 1,3; 2.25 lid 1,3; 3.1 lid 1,2 (onderwerpen \
      van lid 2 onder a, b, d, f, i, j, k, l, m en n); 3.2; 5.1 lid 3 (tweede volzin); 5.4 lid 1; \
      5.5 lid 1; 5.6 lid 1; 5.11 lid 1; 5.12 lid 1; 5.15 lid 1,4; 8.4; 2.8 lid 1,3,4 (onderwerpen \
      van lid 4 onder a, b en c, in de uitoefening van een bedrijf); 5.10 lid 1 (in de uitoefening \
      van een bedrijf); 6.2 lid 1 (in samenhang met een van de onder 1° genoemde bepalingen); 6.4 \
      lid 1 (in samenhang met een van de onder 1° genoemde bepalingen); 7.5 lid 3 (in samenhang \
      met een van de onder 1° genoemde bepalingen)",
    .van .wetGoedkeuringEnUitvoeringMarkhamOvereenkomst bepalingen!"6",
    .van .wetFinancieleBetrekkingenBuitenland1994 bepalingen!"5 lid 1",
    .van .wetLokaalSpoor bepalingen!"49 lid 2",
    .van .wetMinimumloonEnMinimumvakantiebijslag bepalingen!"18i lid 6",
    .van .wetPrecursorenVoorExplosieven bepalingen!"3 lid 1",
    .van .wetRuimtevaartactiviteiten bepalingen!"3 lid 1,3; 7 lid 3; 10",
    .van .wetStrategischeDiensten
      bepalingen!"2 lid 1,2,4,5; 3 lid 1; 4 lid 1,3,4,5; 5 lid 1,2; 6 lid 1,2; 7 lid 1,2,3; 8; 9 lid 1; 10 \
      lid 1; 11; 14 lid 1,6; 15; 22",
    .van .wetVeiligheidstoetsInvesteringen
      bepalingen!"10 lid 1; 13 lid 4; 14 lid 4 (eerste volzin); 16 lid 2 (tweede volzin); 17 lid 2 (tweede \
      volzin); 26 lid 1; 28 lid 5,6; 30; 31; 32 lid 3 (eerste volzin); 34 lid 6,7,8; 35 lid 1; \
      37 lid 2; 38 lid 3; 40 lid 1,2,5,6,7; 41 lid 1,2; 42 lid 2,3; 43 lid 1 onder b; 43 lid \
      2,3,4,5; 44 lid 1,4,5,8; 45 lid 1,2,3,4; 58 lid 2",
    .van .wetVoorkomingMisbruikChemicalien bepalingen!"2 onder a; 4 lid 2; 4a lid 1"]

/-- Art. 1 onder 2°. -/
@[artikel "1"]
def art1_onder2 : List Vermelding := [
    .van .algemeneDouanewet
      (mits := "voor goederen die niet als strategische goederen zijn aangemerkt")
      bepalingen!"1:4 lid 1,2; 3:1",
    .van .bankwet1998 bepalingen!"9a lid 1,2,3",
    .van .bodemproductiewet1939 bepalingen!"3",
    .van .drinkwaterwet bepalingen!"15; 17 lid 2",
    .van .erfgoedwet bepalingen!"4.2; 4.3; 4.4; 4.5; 4.6; 4.7; 4.8; 4.22; 4.23; 4.23a lid 1",
    .van .landbouwwet bepalingen!"17; 18; 20; 22; 24; 25; 26; 27; 28; 29; 47; 51",
    .van .telecommunicatiewet
      bepalingen!"3.20 lid 1,2,3; 10.8; 10.16 lid 1 (laatste volzin); 13.1; 13.2; 13.2a; 13.2b; 13.4 lid \
      1; 13.5; 13.8",
    .van .verordening2100_94 bepalingen!"13 lid 2; 17 lid 1,2; 18 lid 3",
    .van .verordening2271_96 bepalingen!"2 lid 1,2; 5 lid 1",
    .van .verordening1338_2001 bepalingen!"6 lid 1",
    .van .verordening2023_1114
      bepalingen!"4 lid 1 onder d; 5 lid 1 onder d; 16 lid 1; 25 lid 1; 30 lid 2; 34 lid 12; 35 lid 1,3; \
      36 lid 1,9,10; 37; 48 lid 1; 58 lid 1,2; 59 lid 1; 65 lid 1; 67 lid 1,4; 88 lid 1,2,3; 90",
    .van .verordening1210_2010 bepalingen!"3; 4",
    .van .verordening2016_1011 bepalingen!"29 lid 1; 34 lid 1",
    .van .verordening596_2014 bepalingen!"17; 18; 19; 20",
    .van .verordening600_2014 bepalingen!"27quater",
    .van .verordening2017_1129 bepalingen!"3 lid 1,3",
    .van .verordening2019_452 bepalingen!"9 lid 4 (tweede volzin)",
    .van .wetDieren
      bepalingen!"2.2 lid 9,10 (onderwerpen van lid 10 onder f tot en met m en onder p, en onder r \
      voor regels als bedoeld onder f tot en met p); 2.2 lid 12; 2.3 lid 1; 2.5 lid 1,2; 2.6 lid \
      1,2 (onderwerpen van lid 2 onder a, 2° en 3°); 2.7 lid 1,2 (onderwerpen van lid 2, behalve \
      onder a, 1°); 2.8 lid 3,4 (onderwerpen van lid 4 onder f); 2.16 lid 1,3,4; 2.23; 2.2 lid \
      9,10 (onderwerpen van lid 10 onder b, c en d, en onder r voor regels als bedoeld onder b, c \
      en d, in de uitoefening van een bedrijf); 2.3 lid 3,4 (in de uitoefening van een bedrijf); \
      2.4 lid 1,2,3 (in de uitoefening van een bedrijf); 6.2 lid 1 (in samenhang met een van de \
      onder 2° genoemde bepalingen); 6.4 lid 1 (in samenhang met een van de onder 2° genoemde \
      bepalingen); 7.5 lid 3 (in samenhang met een van de onder 2° genoemde bepalingen)",
    .van .wetExplosievenVoorCivielGebruik bepalingen!"3; 10; 17 lid 1",
    .van .wetOpHetFinancieelToezicht
      bepalingen!"1:74 lid 1; 2:3a lid 1; 2:3e lid 1; 2:3f lid 1; 2:3g lid 1; 2:3.0a lid 1; 2:3.0c \
      lid 1; 2:3.0e lid 1; 2:3.0f lid 1; 2:4 lid 1; 2:6 lid 1; 2:8 lid 1; 2:10a lid 1; 2:10e lid \
      1; 2:10f lid 1; 2:11 lid 1; 2:15 lid 2; 2:16 lid 1,3; 2:18 lid 2; 2:20 lid 1; 2:25 lid 2; \
      2:26; 2:27 lid 1; 2:36 lid 1,2; 2:40 lid 1; 2:48 lid 1; 2:50 lid 1; 2:54i lid 1; 2:54l lid \
      1; 2:54n lid 1; 2:54o; 2:55 lid 1; 2:60 lid 1; 2:64a; 2:65; 2:69b lid 1,2; 2:75 lid 1; 2:80 \
      lid 1; 2:86 lid 1; 2:92 lid 1; 2:96; 2:99a; 2:106a lid 1; 2:106.0a lid 1; 2:121a lid 1; 3:5 \
      lid 1; 3:6 lid 1; 3:7 lid 1,4; 3:19a; 3:20a; 3:29a lid 1,2; 3:29b; 3:29c lid 1; 3:30 lid 1; \
      3:35 lid 1; 3:35a lid 1; 3:44 lid 1; 3:51; 3:53 lid 1; 3:54 lid 3; 3:55 lid 2; 3:57 lid 1,4; \
      3:57a; 3:59; 3:62 lid 2; 3:63 lid 1,2,3; 3:67 lid 1,2,3,4,5; 3:67a; 3:68 lid 1,3; 3:68a lid \
      1,2; 3:69 lid 1; 3:73a lid 1,2; 3:74b lid 1,2; 3:77; 3:88 lid 1,2; 3:89 lid 1; 3:95 lid 1; \
      3:96a lid 1; 3:96c lid 1; 3:97; 3:104 lid 3; 3:132 lid 1; 3:135 lid 1,3; 3:136 lid 1; 3:137; \
      3:143; 3:144 lid 1; 3:155 lid 2; 3:158 lid 3,4; 3:175 lid 3; 3:196; 3:267a; 3:267b lid \
      1,2,3; 3:267 lid 1,3; 3:267e lid 1; 3:279 lid 1,4; 3:281; 3:288a lid 1,2,3,5; 3:288e lid 1; \
      3:288f lid 1; 3:288h lid 2,3; 3:288i lid 1; 3:296 lid 1,2,3,4,8; 3:297 lid 1,2,5; 3:298 lid \
      1,2; 4:3 lid 1; 4:4 lid 1; 4:4a; 4:24 lid 3; 4:26 lid 1; 4:27 lid 1,2,4; 4:31 lid 1,2,3; \
      4:37l lid 1,2; 4:37o lid 1,2; 4:37s lid 1; 4:49 lid 1,2,3,4; 4:50 lid 2; 4:52 lid 1; 4:53; \
      4:59c lid 4; 4:60 lid 3; 4:62 lid 1; 4:71; 4:71b lid 2,3; 4:71c lid 1,2; 4:71d; 4:76a lid \
      1,2,3; 4:76b lid 1,2; 4:90b lid 4,5,6; 4:91a lid 9; 4:91b lid 3,4; 4:91da lid 5; 4:100c; \
      5:26 lid 1; 5:28 lid 2; 5:30; 5:32 lid 1,4; 5:32d lid 1; 5:34 lid 1,2; 5:35 lid 1,2,3,4; \
      5:36; 5:38 lid 1,2,3; 5:39 lid 1,2; 5:40; 5:41 lid 1,2; 5:42; 5:43 lid 1,2; 5:48 lid \
      3,4,5,6,7,8; 5:68 lid 1; 5:79",
    .van .wetFinancieleBetrekkingenBuitenland1994 bepalingen!"3; 4; 6 lid 3; 8",
    .van .wetGiraalEffectenverkeer
      bepalingen!"49b lid 4,5; 49da lid 1,2,3,5; 49db lid 1,2,3; 49dc",
    .van .wetKinderopvang bepalingen!"1.45; 1.66",
    .van .wetKwaliteitKlachtenEnGeschillenZorg bepalingen!"11i lid 2",
    .van .wetLadenEnLossenZeeschepen bepalingen!"19 lid 2,3,4,5",
    .van .wetMarktordeningGezondheidszorg
      bepalingen!"25 lid 2; 35; 35a; 35b; 36 lid 1,2; 38 lid 1,2,4; 40 lid 1,2,3; 40a; 40b; 60; 63; 66 lid \
      1; 36 lid 3 (regels krachtens); 37 lid 1 (regels krachtens); 38 lid 7 (regels \
      krachtens); 40 lid 4 (regels krachtens); 45 (regels krachtens); 46 (regels krachtens)",
    .van .wetOpHetNotarisambt bepalingen!"127 lid 2",
    .van .wetPrecursorenVoorExplosieven bepalingen!"4 lid 5; 9 lid 1",
    .van .wwft
      bepalingen!"1f; 2; 2a; 3 lid 1; 4 lid 1; 5 lid 1,2,3; 8; 9 lid 1; 16; 17 lid 2; 17a lid 4; 23 \
      lid 1,2,4; 23a; 23b; 23e; 23g; 23h; 23i; 23j; 28; 33; 34; 38",
    .van .wetToezichtAccountantsorganisaties bepalingen!"5 lid 1; 6 lid 3; 21a; 29a",
    .van .wetToezichtTrustkantoren2018
      bepalingen!"3; 3a; 4; 5; 6 lid 3; 8; 10; 11; 12; 13; 14; 15; 16; 17; 18; 19; 20; 21; 22; 23; 23a; \
      25; 26; 27; 28; 29; 30; 31; 32; 33; 34; 35; 37; 38; 39; 40; 67; 68",
    .van .algemeneWetBestuursrecht (mits := "bij het toezicht op de Wet toezicht trustkantoren 2018")
      bepalingen!"5:20 lid 1",
    .van .wetVoorkomingMisbruikChemicalien bepalingen!"2 onder b",
    .van .zaaizaadEnPlantgoedwet2005
      bepalingen!"39; 40; 41; 42; 46; 48 lid 3; 48a; 57 t/m 60; 85; 87"]

/-- Art. 1 onder 3°. -/
@[artikel "1"]
def art1_onder3 : List Vermelding := [
    .van .energiewet bepalingen!"2.66",
    .van .prijzenwet bepalingen!"2; 3; 11 (voor zover aangeduid als strafbare feiten)",
    .van .verordening596_2014 bepalingen!"11",
    .van .warenwet bepalingen!"21 lid 2; 27 lid 2; 30 lid 3; 32g lid 2; 32h lid 2",
    .van .wetOpHetFinancieelToezicht bepalingen!"5:70 lid 1; 5:72; 5:74 lid 1,4; 5:76; 5:77",
    .van .wetLuchtvaart bepalingen!"6.52",
    .van .wetOpDeKansspelen
      bepalingen!"1 lid 1 onder a,b,d; 7c lid 2; 13; 14; 27; 30b lid 1; 30h lid 1; 30m lid 1; 30t lid \
      1,2,5",
    .van .wetPersonenvervoer2000 bepalingen!"7; 76 lid 1; 76e lid 2,3",
    .van .woningwet bepalingen!"29a"]

/-- Art. 1 onder 4°. -/
@[artikel "1"]
def art1_onder4 : List Vermelding := [
    .van .alcoholwet
      bepalingen!"2; 2a; 3; 4; 12 t/m 19; 20 lid 1,2,3,4,5; 20a lid 2,3,4; 21; 22 lid 1,2; 24; 25; 25a t/m \
      25g; 29 lid 3; 35 lid 2,4; 38",
    .van .binnenvaartwet
      (mits := "voor zover niet strafbaar op grond van artikel 32 van de Herziene Rijnvaartakte")
      bepalingen!"5 lid 1; 6 lid 1,6; 7 lid 1; 8 lid 3; 10 lid 2; 11; 12; 13 lid 4; 17 lid 5; 21 lid 1; 22 \
      lid 9; 23 lid 1; 25 lid 4,5; 28 lid 7; 31 lid 4; 33 lid 2; 36 lid 4; 37 lid 2; 39c lid \
      3; 39e; 43 lid 2",
    .van .buitengewoonBesluitArbeidsverhoudingen1945 bepalingen!"8",
    .van .drinkwaterwet bepalingen!"14; 36; 37; 42 lid 1; 43; 44; 47",
    .van .handelsregisterwet2007 bepalingen!"27; 47",
    .van .implementatiewetUboTrusts bepalingen!"11 lid 1,2,5; 12",
    .van .landbouwkwaliteitswet bepalingen!"2 lid 1,2; 3 lid 2",
    .van .landbouwuitvoerwet1938 bepalingen!"2; 4; 7",
    .van .luchtvaartwet bepalingen!"37ab lid 3; 37ae lid 1; 37f lid 3; 37g lid 2; 37r",
    .van .metrologiewet
      bepalingen!"22 lid 1; 23 lid 1,2; 23 lid 5 (tweede volzin); 23a; 23b; 24 lid 1,2,3; 24 lid 4 (tweede \
      volzin); 25; 25a; 26; 36",
    .van .plantgezondheidswet bepalingen!"8 lid 3; 13 lid 2; 15 lid 4; 20 lid 2; 24 lid 3; 25",
    .van .reconstructiewetConcentratiegebieden bepalingen!"36 lid 1,3; 47 lid 1",
    .van .scheepvaartverkeerswet
      bepalingen!"4 (voor zover het de melding van de met het schip vervoerde lading betreft)",
    .van .spoorwegwet
      bepalingen!"26a lid 1,2; 26c lid 4; 26h lid 6; 26k lid 1,6; 26l; 26q lid 1,2; 26s lid 10; 27 lid 2 \
      onder a,b,c; 27a lid 1 (in verbinding met lid 3); 36 lid 2; 37; 53; 74a; * (krachtens \
      hoofdstuk 2a, 3 of 4, behalve 64 lid 2 en 65 lid 1, voor zover aangeduid als strafbare \
      feiten)",
    .van .tabaksEnRookwarenwet
      bepalingen!"2; 3; 3a; 3b; 3c; 3e; 4a; 4b; 4c; 4h; 4i; 5; 5a; 7; 8; 9; 9a; 10; 11; 17a; 18",
    .van .telecommunicatiewet
      bepalingen!"3.9; 5.4 lid 1,2; 5.6 lid 2,3; 7.7 lid 3,4; 10.12; 10.13; 13.4 lid 2,3,4; 18.2 (voor \
      zover het bevoegdheden van de Minister van Economische Zaken en Klimaat betreft); 18.7; \
      18.12 (voor zover het bevoegdheden van de Minister van Economische Zaken en Klimaat \
      betreft); 18.17 lid 1,3",
    .van .uitvoeringswetVerdragChemischeWapens bepalingen!"4 t/m 8",
    .van .verordening1435_2003 bepalingen!"11 lid 4",
    .van .verordening2137_85
      bepalingen!"7 (tweede alinea, onder i); 25 lid 1 onder a,c,d,e; 25 lid 2",
    .van .verordening2157_2001 bepalingen!"12 lid 4",
    .van .waarborgwet2019 bepalingen!"2; 40 lid 1; * (bij of krachtens hoofdstuk 4 of 5)",
    .van .warenwet
      bepalingen!"1a; 4 t/m 11; 11a; 13 t/m 20; 21 lid 1; 21b; 24 lid 5; 26 lid 2; 27 lid 1 (laatste \
      volzin); 31; 32k",
    .van .wedervergeldingswetZeescheepvaart
      bepalingen!"2 lid 1; 5; 9 lid 3; 10 lid 1; 11c lid 1,2; 11d; 17",
    .van .wetAansprakelijkheidOlietankschepen
      bepalingen!"11; 12; 18 lid 1; 20; 22; 23; 24; 26 lid 2",
    .van .wetAgrarischGrondverkeer bepalingen!"61; 64 lid 3",
    .van .wetBemanningZeeschepen
      bepalingen!"4 lid 4; 67 t/m 75; 84 (voor zover aangeduid als strafbaar feit)",
    .van .wetCapaciteitsbeheersingBinnenvaartvloot
      bepalingen!"6; * (krachtens deze wet, voor zover aangeduid als strafbare feiten)",
    .van .wetOpDeSociaaleconomischeRaad
      bepalingen!"32 (voor zover aangewezen als strafbare feiten)",
    .van .wetOpHetConsumentenkrediet bepalingen!"47; 48 lid 2",
    .van .wetDieren
      bepalingen!"2.2 lid 7; 2.2 lid 9,10 (onderwerpen van lid 10 onder q); 2.6 lid 1,2 (onderwerpen van \
      lid 2 onder a, 1°, b, c, d, e en f); 2.6 lid 3; 2.7 lid 3; 2.13; 3.1 lid 1,2 \
      (onderwerpen van lid 2 onder c, e, g en h); 5.10 lid 1; 10.2; 6.2 lid 1 (in samenhang \
      met een van de onder 4° genoemde bepalingen); 6.4 lid 1 (in samenhang met een van de \
      onder 4° genoemde bepalingen); 7.5 lid 3 (in samenhang met een van de onder 4° genoemde \
      bepalingen)",
    .van .wetExplosievenVoorCivielGebruik bepalingen!"7a; 7b; 14; 15 lid 3; 16; 21; 21a",
    .van .wetGoedkeuringEnUitvoeringMarkhamOvereenkomst bepalingen!"3 lid 3; 4 lid 2",
    .van .wetHavenstaatcontrole bepalingen!"12 lid 1,3,4; 13 lid 1,2,3",
    .van .wetMinimumeisenLegkippen bepalingen!"2; 3 lid 1",
    .van .wijzigingswetTaxivervoer bepalingen!"5",
    .van .wetUitvoeringEUHandelingenEnergieEfficientie
      bepalingen!"10; 11 lid 2,3; 12; 13; 16 lid 2,3,4,5; 18 lid 1,2; 33 lid 2,3",
    .van .wetInformatieUitwisselingNetten bepalingen!"2 lid 2,3; 15",
    .van .wetKabelbaaninstallaties bepalingen!"31; 32; 33",
    .van .wetKwaliteitIncassodienstverlening bepalingen!"4",
    .van .wetLadenEnLossenZeeschepen
      bepalingen!"7; 8 lid 1 onder b,c; 8 lid 2; 9 lid 3; 10; 11 lid 1; 12; 13; 14 lid 1,2; 19 lid 1; 24 \
      lid 7; 24 lid 1,2,3 (voor zover aangeduid als strafbare feiten)",
    .van .wetLokaalSpoor
      bepalingen!"26 lid 1 onder a,c; 27 lid 7; 32 lid 1,5,7; 33 lid 1; 35 lid 1,3; 37 lid 1,2; 39; 40 lid \
      1",
    .van .wetLuchtvaart
      bepalingen!"4.1 lid 1,3; * (krachtens hoofdstuk 4, voor zover aangeduid als strafbare feiten)",
    .van .wetOpDeFormeelBuitenlandseVennootschappen bepalingen!"2; 3; 5 lid 4",
    .van .wetOpDeLoonvorming bepalingen!"10 lid 5",
    .van .wetOpDeOndernemingsraden bepalingen!"26 lid 6; 36 lid 5",
    .van .wetParticuliereBeveiligingsorganisatiesEnRecherchebureaus bepalingen!"2; 5 lid 2,4",
    .van .wetPersonenvervoer2000
      bepalingen!"8; 12; 13; 19 lid 1,2; 30 lid 3; 39 lid 1; 43a lid 4; 51; 76 lid 3; 76e lid 1; 85; 8 \
      (voor zover aangeduid als strafbare feiten); 9 lid 5 (voor zover aangeduid als strafbare \
      feiten); 76 lid 3,5 (voor zover aangeduid als strafbare feiten); 76 lid 6 (voor zover \
      aangeduid als strafbare feiten, en voor zover dat lid naar andere bepalingen verwijst \
      dan 11 lid 2 en 3); 77 (voor zover aangeduid als strafbare feiten); 78 (voor zover \
      aangeduid als strafbare feiten); 79 (voor zover aangeduid als strafbare feiten); 80 \
      (voor zover aangeduid als strafbare feiten); 82a (voor zover aangeduid als strafbare \
      feiten); 82b (voor zover aangeduid als strafbare feiten); 83 (voor zover aangeduid als \
      strafbare feiten); 104 (voor zover aangeduid als strafbare feiten)",
    .van .wetPleziervaartuigen2016 bepalingen!"12 (behalve lid 2 en lid 5 onder b)",
    .van .wetPrecursorenVoorExplosieven bepalingen!"8 lid 1; 9 lid 4",
    .van .wetRuimtevaartactiviteiten bepalingen!"11 lid 2,4",
    .van .wetSchadefondsOlietankschepen bepalingen!"5 lid 1; 8",
    .van .wetScheepsuitrusting2016 bepalingen!"22 (behalve lid 1 en lid 5 onder a en d)",
    .van .wetInzakeSpaarbewijzen
      bepalingen!"3 lid 2,3; 3a; 2 (voor zover aangeduid als strafbare feiten)",
    .van .wetAmbtelijkToezichtBijOpenbareVerkopingen bepalingen!"1",
    .van .wetTerBeschermingKoopvaardij bepalingen!"3 lid 1,2; 12 lid 3",
    .van .wetUitvoeringInternationaalEnergieprogramma
      bepalingen!"3 lid 1,2; 6 lid 3; 10 lid 1; 11 lid 2; 9 (juncto 3 lid 1 of 2, of 6 lid 3)",
    .van .uitvoeringswetVerordening11Eeg bepalingen!"2; 3",
    .van .wetOpBijzondereMedischeVerrichtingen bepalingen!"2; 3; 4; 6a; 9",
    .van .wetVervoerBederfelijkeLevensmiddelen
      bepalingen!"3 (juncto 8 lid 1); 4; 5; 7; 9 lid 2,4; 11; 12",
    .van .wetVeiligheidEnKwaliteitLichaamsmateriaal
      bepalingen!"3; 3a; 8; 8a; 8b; 8e lid 2; 8f; 8g; 9 lid 1,8; 9a lid 1,4; 10 lid 4,5; 12 lid 1; 14; 20; \
      21; 21a lid 4; 22 lid 2",
    .van .wetVerbodPelsdierhouderij bepalingen!"2; 3 lid 1,2,3; 4",
    .van .wetVervoerOverZee
      bepalingen!"2 lid 1,2; 3 lid 1,3; 4 lid 1,2,4; 7; 9; 10 lid 3; 12 lid 1; 15; 17; 18 lid 1; 20 lid 1; \
      23; 25; 30; 31",
    .van .wetVerzekeringZeeschepen bepalingen!"3 lid 1",
    .van .wetVoorkomingMisbruikChemicalien bepalingen!"2 onder c",
    .van .wetVoorraadvormingAardolieproducten2012
      bepalingen!"4 lid 4; 7 lid 1 onder b; 16 lid 2,3,5; 18; 19 lid 6; 29; 30",
    .van .wetWegvervoerGoederen
      bepalingen!"2.2 lid 1,3,5,8; 2.3 lid 1,3,5,6; 2.5; 2.6; 2.7; 2.11; 2.13; 2.14; 2.3 lid 4 (voor zover \
      aangeduid als strafbare feiten)",
    .van .uitvoeringswetEesv bepalingen!"3 lid 4",
    .van .aanpassingswetTwaalfdeRichtlijn
      bepalingen!"4 lid 1; 4 lid 2 (eerste en tweede volzin)",
    .van .burgerlijkWetboek
      (mits := "voor zover van (overeenkomstige) toepassing op een stichting of vereniging als \
        bedoeld in artikel 360 lid 3, een coöperatie, onderlinge waarborgmaatschappij, nv, \
        bv, SE, EESV, SCE of formeel buitenlandse vennootschap")
      bepalingen!"2:10 lid 1; 2:19 lid 5 (tweede volzin); 2:19b lid 1; 2:56 lid 2; 2:61 onder b,d; 2:63b; \
      2:75; 2:76a lid 2; 2:85; 2:91a; 2:94b lid 4; 2:94c lid 5; 2:96 lid 3,4; 2:96a lid 7 \
      (tweede volzin); 2:105 lid 4 (laatste zin); 2:120 lid 4; 2:153; 2:154 lid 3; 2:186; \
      2:194; 2:230 lid 4; 2:263; 2:264 lid 3; 2:290; 2:359b lid 5; 2:362 lid 6 (laatste zin); \
      2:391a lid 2; 2:393 lid 1; 2:394 lid 3; 2:395; 2:451 lid 2; 2:452 lid 4; 2:455 lid 2",
    .van .burgerlijkWetboek bepalingen!"3:15d lid 1,2; 3:15e lid 1,2; 3:15i",
    .van .winkeltijdenwet bepalingen!"2; 3 lid 3; 6 lid 2; 8 lid 2"]

end Wetgeving.WetEconomischeDelicten
