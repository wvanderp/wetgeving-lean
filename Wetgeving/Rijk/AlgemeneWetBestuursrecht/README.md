# Algemene wet bestuursrecht

BWBR0005537, [brontekst](https://wetten.overheid.nl/BWBR0005537/2024-02-09).

## Uitgewerkt

- [Brondocument](https://wetten.overheid.nl/BWBR0005537/2024-02-09). De [officiële consolidatie vanaf 1 januari 2024](https://puc.overheid.nl/mp-bundels/doc/PUC_33354_10/20240101/) gold op 9 februari 2024.
- [H01](H01/) en [H04](H04/) (namespace `Wetgeving.Awb`) bevatten de begrippen uit art. 1:1 en 1:3, de relevante regels voor buitenbehandelingstelling, beslistermijn, termijnmededeling en opschorting uit art. 4:5 en 4:13–4:15, en de regels voor beschikkingen van rechtswege uit art. 4:20a–4:20f.
- Voor art. 4:20b telt rechtsgeldige bekendmaking van een reëel besluit binnen de beslistermijn. Verlening van rechtswege, inwerkingtreding en de termijn voor bekendmaking hebben eigen datums. Zie ook [ABRvS 201908580/1/R2](https://www.raadvanstate.nl/uitspraken/%40121753/201908580-1-r2/).
- [H01/Begrippen.lean](H01/Begrippen.lean): ook art. 1:3 lid 4 (`art1_3_beleidsregel`) en 1:6 onder a.
- [H03/Bekendmaking.lean](H03/Bekendmaking.lean): art. 3:40–3:42, met de [Bekendmakingswet](../Bekendmakingswet/README.md). `art3_40_werktOp lichaam adressering bekendmaking tijdstip dag` is het koppelpunt voor elk aanwijzings- of gebiedsbesluit.
- [H04/Dwangsom.lean](H04/Dwangsom.lean): art. 4:17, 4:18 en 4:20. Geef `AlgemeneTermijnenwet.verschuif` mee als `corrigeerEinddag` om de termijnen op de echte kalender te rekenen.
- [H05/Toezicht.lean](H05/Toezicht.lean): art. 5:11–5:20. `art5_11_toezichthouder` (lid 1 is `.bijWettelijkVoorschrift`, lid 2 `.krachtensWettelijkVoorschrift werkt`), `art5_15_magBetreden`, `art5_16a_voldaan` (met de [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md)).
- [H05/Herstelsancties.lean](H05/Herstelsancties.lean): art. 5:1, 5:2, 5:21, 5:24, 5:25, 5:27, 5:30–5:32b. `last_voldoet` is het koppelpunt; art. 5:27 lid 2 gebruikt de [Algemene wet op het binnentreden](../AlgemeneWetOpHetBinnentreden/README.md).
