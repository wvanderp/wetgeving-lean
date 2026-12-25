import Wetgeving.Rijk.WetEconomischeDelicten.H01.Artikel1

/-!
# Wet op de economische delicten, art. 1a: de lijst van milieudelicten

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 1a volledig, in de volgorde van
de wet en met dezelfde notatie als art. 1. Art. 9.2.2.1a Wet milieubeheer (het vuurwerkverbod) staat er al bij; dat is
sinds 1 augustus 2026 in de lijst opgenomen.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Art. 1a onder 1°. -/
@[artikel "1a"]
def art1a_onder1 : List Vermelding := [
    .van .kernenergiewet
      bepalingen!"15; 15f lid 1,6; 21; 21a; 21e lid 1; 29 lid 1; 31; 32 lid 1; 34 lid 1,5,6; 37b; 38a; 46 \
      lid 1; 47 lid 1; 49b lid 1; 49d; 75 lid 2; 76a",
    .van .luchtvaartwet bepalingen!"37x lid 1",
    .van .meststoffenwet
      bepalingen!"7; 14 lid 1; 19 lid 1,2; 20 lid 1,3; 21 lid 1; 21b lid 1,3; 22 lid 3; 22a lid 3; 26 lid \
      6; 33a lid 1,4,5,7; 33d",
    .van .omgevingswet
      bepalingen!"1.7a; 4.1 lid 1 (in een waterschapsverordening of omgevingsverordening, met het oog op \
      de veiligheid, de gezondheid, het milieu, de kwaliteit van watersystemen, de werking van \
      een zuiveringtechnisch werk of (archeologische) monumenten); 4.3 lid 1 onder \
      b,c,f,h,i,n; 4.3 lid 2 onder a,b; 4.3 lid 3 onder b,c,d; 5.1 lid 1 onder a (met het oog \
      op de veiligheid, de gezondheid, het milieu, de kwaliteit van watersystemen, de werking \
      van een zuiveringtechnisch werk of (archeologische) monumenten); 5.1 lid 1 onder b,d; \
      5.1 lid 2 onder b,c,f,g; 5.3 (met het oog op de kwaliteit van watersystemen of de \
      werking van een zuiveringtechnisch werk); 5.4 (met het oog op de veiligheid, de \
      gezondheid, het milieu, de kwaliteit van watersystemen, de werking van een \
      zuiveringtechnisch werk of (archeologische) monumenten); 5.5 lid 1; 5.5 lid 4 onder a; \
      5.5 lid 5 onder a; 5.37 lid 1; 5.52 lid 2 onder a (in verbinding met 5.1 lid 1 onder a \
      met het oog op (archeologische) monumenten, 5.1 lid 1 onder b of d, 5.1 lid 2 onder b, c \
      of f, 5.5 lid 1, 5.5 lid 4 onder a of 5.5 lid 5 onder a); 18.8; 18.16a lid 1; 18.16b lid \
      2; 19.3 lid 2; 19.4 lid 1,2; 19.9 (in verbinding met 19.3 lid 2); 19.9b lid 3 (in \
      verbinding met 19.3 lid 2); 19.9c lid 1,2 (in verbinding met 19.4 lid 1 en 2); 19.12 lid \
      1,2; 19.18 lid 2,3; 23.3 lid 5,6",
    .van .visserijwet1963
      bepalingen!"3a (voor zover de EU-verordening de overtreding als ernstige inbreuk aanmerkt); 5; 7 \
      (vissen anders dan met de hengel of de peur); 21 (vissen anders dan met de hengel of de \
      peur); * (voorschriften verbonden aan een toestemming of huurovereenkomst op grond van 7 \
      en 21)",
    .van .wetBestrijdingMaritiemeOngevallen
      bepalingen!"5 lid 1,2,3; 6; 9 lid 1 onder a,b; 15; 17 lid 1,2; 26; 32 lid 1,2; 35 lid 2",
    .van .wetGewasbeschermingsmiddelenEnBiociden
      bepalingen!"2a; 19; 20 lid 1; 21; 22; 28 lid 2; 37 lid 3; 38 lid 3; 39; 43; 74; 79 t/m 81; 87 lid 6; \
      118",
    .van .wetImplementatieNagoyaProtocol bepalingen!"2 lid 1; 6 lid 4",
    .van .wetLuchtvaart
      bepalingen!"6.51 lid 1; 6.54 lid 4; 6.55 lid 1; 6.58 lid 2; * (krachtens titel 6.5, voor zover \
      aangeduid als strafbare feiten)",
    .van .wetMilieubeheer
      bepalingen!"2.5; 8.40 lid 1; 9.2.1.2; 9.2.1.5; 9.2.2.1; 9.2.2.1a; 9.2.2.6; 9.2.2.6a; 9.3.1; 9.3.3 lid 1; \
      9.3a.3 lid 1; 9.5.8 lid 6; 9.7.2.3; 9.7.2.5; 9.7.4.2 t/m 9.7.4.5; 9.7.4.10; 9.7.4.12; \
      9.7.4.13; 9.8.2.3; 9.8.2.5; 10.1; 10.2 lid 1; 10.37 lid 1; 10.39 lid 1; 10.45 lid 1 \
      onder b; 10.47 lid 1; 10.54 lid 1; 10.56 lid 1,2; 10.57; 10.60 lid 1,2,3,4; 16.5; 16.13; \
      16.13 (in verbinding met 16.39h); 16.13a; 16.14; 16.19; 16.20c lid 2; 16.21; 16.21 (in \
      verbinding met 16.39h); 16.34; 17.4 lid 1; 17.12 lid 1; 17.13 lid 1; 17.5b; 17.5c lid 2; \
      17.5d (in verbinding met 17.5b en 17.5c lid 2); 18.5 lid 1; 18.5a lid 1; 18.6 lid 1; \
      17.19 lid 5; 18.18",
    .van .wetPubliekeGezondheid bepalingen!"47a lid 1 onder b",
    .van .wetVeiligheidsregios
      bepalingen!"48 lid 1,6 (voor zover aangeduid als strafbare feiten); 50 lid 2,3 (voor zover aangeduid \
      als strafbare feiten)",
    .van .wetVervoerGevaarlijkeStoffen
      bepalingen!"4; 5; 10; 19; 26 lid 1; 27 lid 6; 28; 29 lid 4",
    .van .wetVoorkomingVerontreinigingDoorSchepen
      bepalingen!"5 lid 1; 6d lid 4; 12 lid 1; 12 lid 2 onder a,b; 12 lid 4,6,7,8; 12a lid 2; 12b lid 1,2; \
      12c lid 1; 12e lid 1; 13; 13a lid 1,2,3,4; 23 lid 1,2,4; 35 lid 3; 36a lid 1",
    .van .wetWindenergieOpZee bepalingen!"4; 7; 9; 12; 15"]

/-- Art. 1a onder 2°. -/
@[artikel "1a"]
def art1a_onder2 : List Vermelding := [
    .van .erfgoedwet bepalingen!"5.1 lid 1; 5.10 lid 1",
    .van .kernenergiewet
      bepalingen!"14; 22 lid 1; 26 lid 2; 28; 33 lid 1; 37 lid 1; 39; 67 lid 1,4; 68; 76 lid 3",
    .van .omgevingswet
      bepalingen!"2.45 lid 1,3; 4.3 lid 1 onder a,d,e,j,m,o; 4.3 lid 1 onder l (behalve in samenhang met \
      4.32 lid 2 onder c en lid 3 onder a); 4.3 lid 2 onder c; 5.1 lid 1 onder a (in andere \
      gevallen dan onder 1°); 5.1 lid 1 onder c,e; 5.1 lid 2 onder a,d,e; 5.5 lid 2; 5.6; 5.52 \
      lid 2 onder a (in verbinding met 5.1 lid 1 onder a of c, 5.1 lid 2 onder a, d of e, of \
      5.5 lid 2); 10.10b lid 1; 23.1 lid 1",
    .van .wegenverkeerswet1994
      bepalingen!"20g; * (de krachtens 29 en 31 genoemde artikelen van een EU-verordening of -richtlijn \
      over de goedkeuring van motorvoertuigen); 20ga; 29a; 30; 30a; 33",
    .van .wetBeschermingAntarctica
      bepalingen!"3 lid 1; 3a lid 1,4; 5; 6 lid 1,2; 7a lid 1,2; 8; 24a; 25 lid 1,2; 25b lid 1; 25c lid 2; \
      25f lid 1; 29; 30",
    .van .wetMilieubeheer
      bepalingen!"8.42a lid 1; 8.43; 9.2.1.3; 9.2.1.4; 9.2.2.2; 9.2.3.2; 9.2.3.4; 9.2.3.5 lid 2; 9.3.3 lid \
      2,3; 9.3a.3 lid 2,3; 9.4.4 t/m 9.4.7; 9.4.9; 9.5.1; 9.5.2; 9.5.4; 9.5.6; 10.29 lid 1; \
      10.38; 10.40 lid 1,2; 10.40a lid 2; 10.41 lid 1,2; 10.42 lid 1; 10.43 lid 1; 10.44 lid \
      1,3; 10.45 lid 1 onder a; 10.46 lid 1; 10.48 lid 3; 10.55; 10.60 lid 5 onder a,c; 10.60 \
      lid 5 onder b (in verbinding met onder a); 11a.2 lid 1,3,4; 11a.3 onder b; 15.32 lid \
      1,2; 17.12 lid 2; 17.13 lid 2,6; 17.5a lid 1; 17.5d (in verbinding met 17.5a lid 1)",
    .van .wetVoorkomingVerontreinigingDoorSchepen
      bepalingen!"6 lid 4 onder b; 6a lid 1; 10 lid 1; 11 lid 1,2; 12a lid 1; 12d lid 1; 12e lid 2",
    .van .woningwet bepalingen!"14a; 119 lid 2; 119a lid 2; 120 lid 2"]

/-- Art. 1a onder 3°. -/
@[artikel "1a"]
def art1a_onder3 : List Vermelding := [
    .van .kernenergiewet
      bepalingen!"4 lid 1; 36 lid 1; 73 (voor zover aangeduid als strafbare feiten)",
    .van .meststoffenwet
      bepalingen!"4; 5; 5a; 6; 9 lid 2,3; 11 lid 2,3; 13 lid 4; 15; 16; 34; 35; 36; 37; 38 lid 3; 40",
    .van .omgevingswet
      bepalingen!"2.38; 2.40 lid 1; 4.1 lid 1 (in andere gevallen dan onder 1°); 4.3 lid 1 onder g,p; 4.3 \
      lid 1 onder k (behalve in samenhang met 4.31 lid 2 onder a); 4.3 lid 4; 5.1 lid 1 onder \
      f,g; 5.3 (in andere gevallen dan onder 1°); 5.4 (in andere gevallen dan onder 1°); 5.5 \
      lid 3; 5.5 lid 4 onder b; 5.5 lid 5 onder b; 5.37 lid 2; 8.5; 10.2; 10.3; 10.6 t/m \
      10.10; 10.10c t/m 10.10h; 10.13 t/m 10.15; 10.16 lid 1,2; 10.17; 10.18; 10.19 lid 1,2; \
      10.19a; 10.20; 10.21 lid 1; 10.24; 10.25; 10.27 lid 1,2; 20.3; 20.6",
    .van .visserijwet1963
      bepalingen!"2a; 3; 3a (voor zover de EU-verordening de overtreding niet als ernstige inbreuk \
      aanmerkt); 4; 7 (vissen met meer dan twee hengels of de peur); 9; 16; 21 (vissen met de \
      hengel of de peur); * (voorschriften verbonden aan een toestemming of huurovereenkomst \
      op grond van 7 en 21)",
    .van .wetBeschermingAntarctica bepalingen!"19 lid 2; 33",
    .van .wetDieren
      bepalingen!"2.18a; 3.3 t/m 3.7 (al dan niet in samenhang met 6.2 lid 1, 6.4 lid 1 of 7.5 lid 3)",
    .van .wetGewasbeschermingsmiddelenEnBiociden
      bepalingen!"20 lid 2,3; 28 lid 1 onder e; 29; 45; 71; 72; 73; 75; 76; 77; 78 lid 2; 115",
    .van .wetLuchtvaart bepalingen!"6.60 lid 1; 6.61 lid 2; 6.61a; 6.62 lid 2",
    .van .wetMilieubeheer
      bepalingen!"10.23 (voor zover aangeduid als strafbare feiten); 10.60 lid 6 onder a; 10.60 lid 6 \
      onder b (in verbinding met onder a); 10.60 lid 7 onder a,c; 10.60 lid 7 onder b (in \
      verbinding met onder a); 15.53",
    .van .wijzigingswetAfvalstoffen1993
      bepalingen!"7 (voor zover het gemeentelijke verordeningen betreft, vastgesteld krachtens artikel 2 \
      van de Afvalstoffenwet)",
    .van .wetVervoerGevaarlijkeStoffen bepalingen!"47; 48 lid 2",
    .van .wetVoorkomingVerontreinigingDoorSchepen bepalingen!"12 lid 2 onder c"]

end Wetgeving.WetEconomischeDelicten
