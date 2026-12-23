# Gemeentewet

BWBR0005416, toestand van 2024-01-31, [brontekst](https://wetten.overheid.nl/BWBR0005416/2024-02-09).

## Uitgewerkt

- Alle Lean-bestanden gebruiken BWB-toestand 2024-01-31_1 (`BWBR0005416_2024-01-31_1.xml`), geldend op 9 februari 2024.
- `H01/Gemeentebestuur.lean`: art. 6 (raad, college, burgemeester; `Orgaan`).
- `H03/College.lean`: art. 34 (samenstelling en voorzitter van het college).
- `H08/AlgemeneBepalingen.lean`: art. 108 (autonomie en medebewind), 121 (aanvullende verordeningen), 125 (orgaan voor bestuursdwang) en 145 (doorwerking van art. 1–4 van de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md), begrensd door art. 4 Atw).
- `H09/Raad.lean`: art. 147, 149, 149a, 151b, 151c, 151d, 154, 154a, 154b en 156. Gekoppeld aan:
  - art. 151b lid 1 en 2: art. 50–52 [Wet wapens en munitie](../WetWapensEnMunitie/README.md) (`bevelGeldigOp`) en art. 13 [Politiewet 2012](../Politiewet2012/README.md);
  - art. 151c lid 3 en 9: art. 13 Politiewet 2012 (`magGebruikenOp`) en art. 8 [Wet politiegegevens](../WetPolitiegegevens/README.md);
  - art. 151d lid 3: art. 2, 5, 6, 8, 9 en 13 [Wet tijdelijk huisverbod](../WetTijdelijkHuisverbod/README.md) (`Art151d_Verbod`);
  - art. 154 lid 2: art. 181 en 182 [Wegenverkeerswet 1994](../Wegenverkeerswet1994/README.md);
  - art. 154a lid 10: [Awb](../AlgemeneWetBestuursrecht/README.md) 8:81–8:84.
- `H11/Burgemeester.lean`: art. 174a lid 5 met Awb 5:25, 5:27 en 5:28 (`verhaalbareKosten`, `magBetreden`, `magVerzegelen`).
- `H09/Bekendmaking2020.lean`: art. 139 en 142 zoals die op 28 april 2020 golden (BWB-toestand 2020-01-01_0).
- `H10/College.lean`: art. 160 lid 1 (a–g) en 168. `art160_verordeningUitvoerder` combineert art. 160 lid 1 onder b met art. 174 lid 3
- `H11/Burgemeester.lean`: art. 175 (noodbevel), ook nodig voor art. 154a lid 2 onder a.
- `H11/Burgemeester.lean`: art. 177 (machtiging van een ambtenaar van politie), voor de [machtiging gebiedsontzegging](../../Gemeente/Nissewaard/GebiedsontzeggingNissewaard/README.md).
- `H15/Belastingen.lean`: art. 231 lid 1 en 2 onder b en c en 236 lid 2 (beslistermijn tot het einde van het kalenderjaar, alleen voor de heffingsambtenaar), voor de [zaak over aanmaningskosten in Renkum](../../../Rechtspraak/GerechtshofArnhemLeeuwarden/AanmaningskostenRenkumHof2025/README.md).

## Interpretatiekeuzes

- Art. 151c lid 9: de vier weken gelden voor de beelden; andere gegevens van het toezicht volgen art. 8 lid 6 Wet politiegegevens.
- Interpretatiekeuze art. 174a lid 3: de sluitingsduur loopt van `van` tot (niet tot en met) `tot`. Toets dit aan de vorm van sluitingsbesluiten in de praktijk.

## Niet uitgewerkt

- Art. 154b (bestuurlijke boete overlast) is uitgewerkt met het [Besluit bestuurlijke boete overlast](../BesluitBestuurlijkeBoeteOverlast/README.md); geen regeling in dit project gebruikt het nog. Lid 5 (afstemming in het driehoeksoverleg) is niet uitgewerkt.
- Art. 154a lid 6, 8, 9, 11 en 13, art. 174a lid 5 voor het dwangbevel zelf, en art. 151c lid 4 en 10.
