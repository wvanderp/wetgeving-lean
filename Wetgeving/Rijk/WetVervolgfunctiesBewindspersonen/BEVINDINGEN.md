# Bevindingen: Wet regels integriteit en vervolgfuncties bewindspersonen

Gevonden bij het uitwerken van de toestand van 20 februari 2026. Tussen haakjes staat waar het in Lean is vastgelegd.

## Wat niet lijkt te kloppen

- **De bestuurders van Bonaire, Sint Eustatius en Saba zijn vergeten.** Voor een burgemeester en een wethouder is geen advies nodig, voor een gezaghebber en een eilandgedeputeerde wel. Een lid van de eilandsraad
  is weer vrijgesteld, via art. 4 van de Grondwet (`eiland_bestuurVergeten`). De Wet adviescollege rechtspositie politieke ambtsdragers noemt hen wel naast elkaar (`nietVrijgesteld_iff`).
- **In een waterschap is het dagelijks bestuur vrijgesteld en het algemeen bestuur niet** (`waterschap_alleenDagelijksBestuur`). Een waterschap is geen algemeen vertegenwoordigend orgaan, en art. 2 lid 2 onder l noemt
  alleen de voorzitter en het dagelijks bestuur.
- **Een oud-minister die op hetzelfde ministerie terugkomt.** Art. 2 lid 2 zondert ambten uit van het advies; art. 3 lid 1 heeft zo'n uitzondering niet (`art3_ookVoorNieuweMinister`). Dat art. 2 die uitzondering nodig
  vindt, wijst erop dat een ambt een dienstverband kan zijn. Dan is naar de letter een ontheffing nodig om binnen twee jaar opnieuw minister op het oude ministerie te worden. Waarschijnlijk is dat niet bedoeld.
- **Art. 98 Sr is niet de geheimhoudingsplicht van bewindspersonen.** Het stelt het verstrekken van staatsgeheimen strafbaar, door wie dan ook. Het gewone ambtsgeheim valt onder art. 272 Sr, dat art. 2 lid 3 onder b
  niet noemt (`gewoonAmbtsgeheim_buitenB`).
- **Een lobbyadvies kan nooit openbaar worden.** Een advies over een ontheffing wordt openbaar na het aanvaarden van "het desbetreffende dienstverband" (art. 4 lid 5 met art. 2 lid 11). Voor een ontheffing om met ambtenaren te
  praten hoeft er geen nieuw dienstverband te zijn, en dan begint de termijn niet (`lobbyadvies_nooitOpenbaar`).

## Wat opvalt

- **Het advies bindt niet, en op overtreding staat geen straf.** Wie een negatief advies krijgt, mag de baan toch nemen (`advies_bindtNiet`). Ook aan de verboden van art. 3 en 4 verbindt de wet geen sanctie.
- **Zegt iemand de baan af, dan blijft het negatieve advies geheim** (`art2_lid11_afgezien`).
- **Een oud ministerie kan bijna vier jaar verboden blijven.** Beide termijnen van twee jaar, voor en na het ontslag, tellen achter elkaar (`art3_bijnaVierJaar`).
- **Geen termijn en geen hoorrecht bij een ontheffing.** Art. 3 lid 4 en 4 lid 5 nemen alleen lid 11 tot en met 14 van art. 2 over (`ontheffingsadvies_zonderTermijnOfHoren`). Voor het besluit zelf geldt art. 4:13 Awb
  (`ontheffing_achtWeken`).
- **Onbetaald werk valt erbuiten** (`onbetaald_geenAdvies`).
- **De naam verdwijnt eerder van de website dan het advies** (`naam_korterDanAdvies`).
- **Staatssecretarissen zijn gebonden aan een gedragscode waarover zij niet meebeslissen** (`art1a_gebondenZonderStem`).
