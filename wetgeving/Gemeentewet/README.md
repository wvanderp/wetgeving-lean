# Gemeentewet

APV 1:1 (‘college’) en 1:2 (termijnberekening).

[Brondocument](https://wetten.overheid.nl/BWBR0005416/2024-02-09)

Alle Lean-bestanden gebruiken BWB-toestand 2024-01-31_1 (`BWBR0005416_2024-01-31_1.xml`), geldend op 9 februari 2024.

- [x] `H01/Gemeentebestuur.lean`: art. 6 (raad, college, burgemeester; `Orgaan`).
- [x] `H03/College.lean`: art. 34 (samenstelling en voorzitter van het college). APV 1:1 ‘college’.
- [x] `H08/AlgemeneBepalingen.lean`: art. 108 (autonomie en medebewind), 121 (aanvullende verordeningen), 125 (orgaan voor bestuursdwang) en 145 (doorwerking van art. 1–4 van de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md), begrensd door art. 4 Atw). APV 1:2 gebruikt art. 145 in `Apv.H1.art1_2_atw`.
- [x] `H09/Raad.lean`: art. 147, 149, 149a, 151b, 151c, 151d, 154, 154a, 154b en 156. Gekoppeld: APV 6:1 → art. 154 (`Apv.H6.art6_1_binnen_art154`), 6:3 → art. 149a (`Apv.H6.art6_3_binnen_art149a`), 2:75 → art. 154a (`Apv.H2.art2_75_kanOphouden`), 2:76 → art. 151b (`Apv.H2.art2_76_volgt_151b`), 2:77 → art. 151c (`Apv.H2.art2_77_kanPlaatsen`), 2:79 → art. 151d (`Apv.H2.art2_79_kanLastOpleggen`).
- [x] `H09/Bekendmaking2020.lean`: art. 139 en 142 zoals die op 28 april 2020 golden (BWB-toestand 2020-01-01_0). Koppelpunt voor APV 6:6: `art142_2020_inwerkingtreding`. De uitkomst is gelijk aan die van de [Bekendmakingswet](../Bekendmakingswet/README.md) (`art142_2020_gelijkAanBekendmakingswet`). Gekoppeld in `ApvNissewaard/H6/Slotbepalingen.lean` (`Apv.H6.art6_6_inwerkingtreding`).
- [x] `H10/College.lean`: art. 160 lid 1 (a–g) en 168. `art160_verordeningUitvoerder` combineert art. 160 lid 1 onder b met art. 174 lid 3; APV 2:10 lid 7 en 3:2 volgen die verdeling buiten openbare samenkomsten en vermakelijkheden (`art2_10_lid7_volgt_art160`, `art3_2_volgt_art160`).
- [x] `H11/Burgemeester.lean`: art. 175 (noodbevel), ook nodig voor art. 154a lid 2 onder a.
- [x] `H11/Burgemeester.lean`: art. 177 (machtiging van een ambtenaar van politie), voor de [machtiging bij APV 2:78](../GebiedsontzeggingNissewaard/README.md).
- [x] Bevinding: art. 160 lid 1 heeft op de peildatum geen onderdeel h (`art160_lid1_geenOnderdeelH`). APV 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a verwijzen er toch naar; bedoeld is onderdeel g (jaarmarkten en marktdagen), zoals APV 2:24 lid 1 c.
- [ ] Bevinding: APV 2:77 lid 2 geeft de burgemeester de camerabevoegdheid voor "andere voor een ieder toegankelijke plaatsen" in het algemeen. Art. 151c lid 1 en 7 vragen "bij verordening aan te wijzen plaatsen". Een plaats die niet bij verordening is aangewezen, valt in het model onder `Art151c_Plaats.andere` (`art151c_gebouwNietAangewezen`). Of 2:77 lid 2 als aanwijzing van de hele categorie geldt, is niet uitgemaakt; beide lezingen staan in `Apv.H2.Art2_77_Lezing`.
- [ ] Bevinding: APV 2:10 lid 7 en 3:2 beperken de burgemeester tot publieke gebouwen en erven. Bij een openbare samenkomst of vermakelijkheid buiten zo'n gebouw wijzen zij het college aan, terwijl art. 174 lid 3 de uitvoering bij de burgemeester legt (voorbeeld in `Apv.H3`).
- [ ] Art. 154b (bestuurlijke boete overlast) is uitgewerkt, maar de APV Nissewaard kent geen boeteverordening; koppel pas als die er is. Het Besluit bestuurlijke boete overlast in de openbare ruimte (lid 1 en 6) is niet uitgewerkt.
- [ ] Art. 151b lid 1 verwijst naar art. 50–52 van de [Wet wapens en munitie](../WetWapensEnMunitie/README.md); art. 151b lid 2, 151c lid 3 en 154b lid 5 naar art. 13 van de [Politiewet 2012](../Politiewet2012/README.md); art. 151c lid 9 naar de [Wet politiegegevens](../WetPolitiegegevens/README.md); art. 151d lid 3 naar de Wet tijdelijk huisverbod; art. 154a lid 10 naar Awb 8:81–8:84; art. 154 lid 2 naar art. 181 en 182 van de [Wegenverkeerswet 1994](../Wegenverkeerswet1994/README.md).
- [x] Hoofdstuk XI (`H11/Burgemeester.lean`): art. 172 (openbare orde), 174 (toezicht op samenkomsten, vermakelijkheden en publieke gebouwen met erven) en 174a (sluiting van woningen en niet-publieke lokalen). Bron: BWB-toestand 2024-01-31_1, geldend op 9 februari 2024. APV 2:10 lid 7, 2:33 en 3:2 kwalificeren het gebouw of erf nu met `art174_lid1_publiekGebouwOfErf` en bewijzen dat zij art. 174 lid 3 volgen; APV 2:41 lid 1 gebruikt `Art174a_Besluit`.
- [x] Art. 174a lid 5 verwijst naar Awb 5:25–5:28 (kosten van bestuursdwang). Geen APV-norm hangt van dat kostenverhaal af; niet uitgewerkt. Art. 174a lid 1 onder c verwijst naar art. 2 van de [Wet wapens en munitie](../WetWapensEnMunitie/README.md).
- [ ] Interpretatiekeuze art. 174a lid 3: de sluitingsduur loopt van `van` tot (niet tot en met) `tot`. Toets dit aan de vorm van sluitingsbesluiten in de praktijk.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0005416/2024-02-09)

- [x] APV 2:10 lid 7 en 2:33 → art. 174; 2:41 lid 1 → art. 174a.
- [x] APV 2:75 → art. 154a; 2:76 → art. 151b; 2:77 → art. 151c (plaatsen en bewaartermijn); 2:79 → art. 151d.
- [x] APV 2:24 lid 1 c → art. 160 lid 1 g (`art160_lid1_g_marktbesluitOrgaan`): `Apv.H2.art2_24_lid1c_markt` gebruikt de markten van het college uit hoofdstuk 5.
- [ ] Toelichting 2:1, 2:3, 2:6, 2:9, 2:15, 2:25, 2:29–2:33, 2:41, 2:44, 2:46, 2:48, 2:57, 2:60 en 2:71 → verordenende bevoegdheid, toezicht en handhaving, waaronder art. 149, 156, 172 en 174.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:2 ‘bevoegd bestuursorgaan’ → art. 174, leden 1 en 3 (voor publiek openstaand gebouw en bijbehorend erf).
- [x] Toelichting 3:2 → art. 160 lid 1 b (`art3_2_volgt_art160`) en 168 lid 1 (`art168_lid1_machtigingMogelijk`).

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [ ] APV Toelichting 4:7 → art. 149 en 121 (`art149_raadMagVerordenen`, `art121_verordeningToegestaan`); de rechtspraak over aan de verkeerswetgeving aanvullende regels is niet uitgewerkt. Termijnen van 4:2 lid 4 en 4:3 leden 1–2 en 6 → `art145_atwVanToepassing`; nog niet gekoppeld in `Apv.H4`.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Gemeentewet](https://wetten.overheid.nl/BWBR0005416/2024-02-09).

- [x] 5:14 lid 2 b, 5:17 lid 2 a en 5:22 lid 2 a noemen art. 160 lid 1 h; volg de materiële bevoegdheid in g (jaarmarkten en gewone marktdagen), vergelijk APV 2:24 lid 1 c en leg marktbesluiten per locatie vast. 5:13 lid 3 c en 5:24 lid 2 → art. 145. Toelichting water en 5:25 → art. 149 en 156 (verordenende bevoegdheid, delegatie). Gekoppeld in `Apv.H5.Collegemarkt`.

## Hoofdstuk 6

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, behalve voor de genoemde historische bronnen.
Zie de hierboven vermelde doelbron.

- [x] 6:1 → art. 154 (`art6_1_binnen_art154`); 6:2–6:3 → art. 149a (`art6_3_binnen_art149a`); 125 en 154b zijn uitgewerkt.
- [ ] 6:5 lid 6 via APV 2:77 → art. 151c (cameratoezicht); 6:6 → art. 139 en 142 op 28 april 2020 (`H09/Bekendmaking2020.lean`). Art. 143 (mededeling aan het parket) raakt de inwerkingtreding niet.
