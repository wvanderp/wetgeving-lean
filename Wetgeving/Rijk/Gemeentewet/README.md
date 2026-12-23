# Gemeentewet

BWBR0005416, toestand van 2024-01-31, [brontekst](https://wetten.overheid.nl/BWBR0005416/2024-02-09).

## Uitgewerkt

- Alle Lean-bestanden gebruiken BWB-toestand 2024-01-31_1 (`BWBR0005416_2024-01-31_1.xml`), geldend op 9 februari 2024.
- `H01/Gemeentebestuur.lean`: art. 6 (raad, college, burgemeester; `Orgaan`).
- `H03/College.lean`: art. 34 (samenstelling en voorzitter van het college).
- `H08/AlgemeneBepalingen.lean`: art. 108 (autonomie en medebewind), 121 (aanvullende verordeningen), 125 (orgaan voor bestuursdwang) en 145 (doorwerking van art. 1–4 van de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md), begrensd door art. 4 Atw).
- `H09/Raad.lean`: art. 147, 149, 149a, 151b, 151c, 151d, 154, 154a, 154b en 156.
- `H09/Bekendmaking2020.lean`: art. 139 en 142 zoals die op 28 april 2020 golden (BWB-toestand 2020-01-01_0).
- `H10/College.lean`: art. 160 lid 1 (a–g) en 168. `art160_verordeningUitvoerder` combineert art. 160 lid 1 onder b met art. 174 lid 3
- `H11/Burgemeester.lean`: art. 175 (noodbevel), ook nodig voor art. 154a lid 2 onder a.
- `H11/Burgemeester.lean`: art. 177 (machtiging van een ambtenaar van politie), voor de [machtiging gebiedsontzegging](../../Gemeente/Nissewaard/GebiedsontzeggingNissewaard/README.md).

## Interpretatiekeuzes

- Interpretatiekeuze art. 174a lid 3: de sluitingsduur loopt van `van` tot (niet tot en met) `tot`. Toets dit aan de vorm van sluitingsbesluiten in de praktijk.

## Niet uitgewerkt

- Art. 154b (bestuurlijke boete overlast) is uitgewerkt; geen regeling in dit project gebruikt het nog. Het Besluit bestuurlijke boete overlast in de openbare ruimte (lid 1 en 6) is niet uitgewerkt.
- Art. 151b lid 1 verwijst naar art. 50–52 van de [Wet wapens en munitie](../WetWapensEnMunitie/README.md); art. 151b lid 2, 151c lid 3 en 154b lid 5 naar art. 13 van de [Politiewet 2012](../Politiewet2012/README.md); art. 151c lid 9 naar de Wet politiegegevens; art. 151d lid 3 naar de Wet tijdelijk huisverbod; art. 154a lid 10 naar Awb 8:81–8:84; art. 154 lid 2 naar art. 181 en 182 van de [Wegenverkeerswet 1994](../Wegenverkeerswet1994/README.md).
- Art. 174a lid 5 verwijst naar Awb 5:25–5:28 (kosten van bestuursdwang). Niet uitgewerkt. Art. 174a lid 1 onder c verwijst naar art. 2 van de [Wet wapens en munitie](../WetWapensEnMunitie/README.md).
