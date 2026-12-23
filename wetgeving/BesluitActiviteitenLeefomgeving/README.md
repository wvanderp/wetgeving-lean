# Besluit activiteiten leefomgeving

[Brondocument](https://wetten.overheid.nl/BWBR0041330/2024-02-09)

Formalisering: BWB-toestand `BWBR0041330_2024-01-01_1` (geldend van 1 januari tot 7 mei 2024), gebouwd op de begrippen van de [Omgevingswet](../Omgevingswet/README.md).

- [x] `H03/MilieubelastendeActiviteiten.lean`: aanwijzingen die een APV-situatie raken (art. 3.39, 3.40b, 3.40d, 3.90, 3.152, 3.200, 3.208, 3.211, 3.215, 3.225, 3.265, 3.276 en afdeling 3.9), samen in `MbaFeiten` en `art2_1_aangewezen`. `omvatOpslagVasteMest` en `omvatOpslagKuilvoer` bepalen of een aangewezen activiteit een opslag omvat (bruidsschat art. 22.240 en 22.246, APV 4:13).
- [x] `H02/Zorgplicht.lean`: art. 2.2 (oogmerken) en 2.11 (specifieke zorgplicht). Koppelpunten `art2_11_voorziet` en `afd3_9_voorziet`.
- [x] `H06/Rijkswateren.lean` (`art6_1_regelsGesteld`) en `H08/Rijkswegen.lean` (`art8_1_regelsGesteld`): regels voor beperkingengebiedactiviteiten bij waterstaatswerken en wegen in beheer bij het Rijk.
- [x] `H11/Houtopstanden.lean`: afdeling 11.3 (meldplicht en herplantplicht).

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

- [x] APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 → "regels gesteld bij of krachtens de Omgevingswet": `art8_1_regelsGesteld` (weg) of `art6_1_regelsGesteld` (waterstaatswerk; niet bij 2:64). Zij gelden alleen voor wegen en wateren van het Rijk.
- Bevinding: op gemeentelijke wegen stelt het Bal nooit regels (`art8_1_gemeenteweg_niet`). De uitzondering voor wegen in de APV werkt daar alleen via de provinciale of waterschapsverordening.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Bal op 9 februari 2024](https://wetten.overheid.nl/BWBR0041330/2024-02-09)

- [x] APV 4:6 lid 3, 4:6a lid 2, 4:6b lid 2 → `art2_11_voorziet mba .geluidhinder`; 4:13 lid 3 → `art2_11_voorziet mba .afvalbeheer`. Interpretatie: is een activiteit aangewezen in hoofdstuk 3, dan voorziet de specifieke zorgplicht van art. 2.11 in de hinder. Huisdieren en kleine aantallen landbouwhuisdieren vallen er niet onder (`art3_200_huisdier_niet`).
- [x] APV 4:11 → afdeling 11.3 geldt *naast* de gemeentelijke vergunning; geen koppeling in de norm, wel `art11_126_meldplicht`. Voor losse bomen (minder dan 10 are) geldt alleen de APV (`art11_111_kleine_oppervlakte`).
- Niet uitgewerkt: de overige paragrafen van hoofdstuk 3 (industrie, energie, mijnbouw, defensie), de inhoudelijke regels van hoofdstuk 4 en 5 en de Omgevingsregeling (begrenzing van de beperkingengebieden). Ligging binnen een beperkingengebied is invoer.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Zie de hierboven vermelde doelbron.

- [x] 5:32 lid 3 → `afd3_9_voorziet`; gekoppeld in `Apv.H5.art5_32_lid3_afdeling3_9`, alleen voor motorsport. In de ruime lezing van "de Omgevingswet" is de afzonderlijke vermelding overbodig (`afd3_9_voorziet_dan_bal`). Alleen een *geëxploiteerd* terrein telt (`art3_304_incidenteel_niet`).
- [x] 5:20 lid 1, 5:24 lid 4, 5:25 lid 3 en 5:30 lid 2 → `art6_1_regelsGesteld` en (5:20) `art8_1_regelsGesteld`. Bevinding: op rijkswateren valt elke activiteit onder art. 6.6 en 6.57 onder c, ook zwemmen en afmeren (`art6_1_zwemmen`); deze APV-artikelen gelden daar dus niet. Gekoppeld in `Apv.H5` (`Water.lean`).
- [x] 5:34 verwijst niet naar het Bal. Voor de samenloop is art. 3.40d uitgewerkt (`art3_40d_aangewezen`): bedrijfsafval in de openlucht verbranden is een aangewezen activiteit, nog niet ingezameld huishoudelijk afval niet.
- Alleen in de toelichting: 5:5 en 5:34 → vergelijk het historische regime met de peildatum, onder meer § 3.8.4 en de toepasselijke regels voor afvalverbranding.
