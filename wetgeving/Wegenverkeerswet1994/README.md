# Wegenverkeerswet 1994

APV 1:1, ‘weg’ en ‘bromfiets’.

[Brondocument](https://wetten.overheid.nl/BWBR0006622/2024-02-09)

Bron: BWB-toestand `2024-01-01_0` (geldend van 1 januari tot 19 juni 2024), uit de BWB-repository.

- [x] Art. 1 lid 1 onder b (`H01/Begrippen.lean`, `art1_lid1_b_weg` op een `Wegvak`): APV 1:1 ‘weg’ gebruikt het via `Plaats.wegvak`.
- [x] Art. 1 lid 1 onder c, e en ea: motorrijtuig, bromfiets (subonderdelen a–d en de kentekenbewijsregel) en fiets met trapondersteuning. APV 1:1 ‘bromfiets’ gebruikt `art1_lid1_e_bromfiets`. Bewezen: een bromfiets zonder kentekenbewijs als bromfiets is een motorrijtuig; een e-bike is geen motorrijtuig; een gehandicaptenvoertuig is alleen bromfiets via het kentekenbewijs.
- [x] Onder e noemt het gehandicaptenvoertuig zonder het te definiëren. De definitie staat in art. 1 [RVV 1990](../RVV1990/README.md) en verwijst terug naar de bromfiets. `RVV1990.art1_gehandicaptenvoertuig_vastPunt` bewijst dat de twee definities samen consistent zijn.
- [ ] Interpretatiekeuze onder e, subonderdelen b en c, 2°: "andere dan onder 1° genoemde motoren" gelezen als verbrandingsmotoren zonder elektrische ontsteking (zoals in Verordening (EU) 168/2013, categorieën L2e en L6e). Toets dit aan de parlementaire geschiedenis.
- [ ] Onder e, subonderdeel d maakt elk elektrisch motorrijtuig tot 25 km/h zonder EU-typegoedkeuringsplicht tot bromfiets, ook een elektrische kruiwagen (APV-bevinding H1 nr. 20). Werk hoofdstuk IIA (art. 20b–20h, aanwijzing van zulke bromfietsen) uit.
- [x] Art. 2: de belangen van de verkeersregels (`Art2_Belang`), voor de vraag waar de APV mag aanvullen (toelichting 4:6b en 4:7).
- [ ] Art. 1 lid 1 onder d (aanhangwagen) en leden 2–3 (bezitter, kentekenhouder als eigenaar) zijn niet uitgewerkt; de APV gebruikt ze niet rechtstreeks.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0006622/2024-02-09)

- [x] Art. 5 (`H02/Verkeersgedrag.lean`, `art5_verboden` op een `Art5_Gedraging`). APV 2:19 lid 3 is gekoppeld (`art2_19_lid3_uitzondering`). Bewezen: bij een scherp voorwerp dat gevaar op een weg kan veroorzaken gaat art. 5 voor en geldt 2:19 niet (`art2_19_lid3_art5_gaatVoor`). 2:19 houdt dus alleen betekenis waar geen gevaar kan ontstaan of waar het pad geen weg is.
- [x] **Koppelpunt** voor APV 2:11 lid 3 en 2:19 lid 3 (gekoppeld: `Apv.H2.art2_11_lid3_uitgezonderd`, `Apv.H2.art2_19_lid3_uitzondering`) en 2:47 lid 2 (`wvw5`): `art5_verboden` op een `Art5_Gedraging`. Omdat art. 5 een gevaarzettingsdelict is, wijkt de APV al als gevaar of hinder op de weg mogelijk is (`art5_mogelijkGevaar_volstaat`), en nooit buiten de weg (`art5_alleenOpDeWeg`).
- [x] Art. 10 (wedstrijden op de weg, `art10_lid1_verboden`, met de deelnemers van lid 3) voor de toelichting bij 2:24. Art. 1 en 2 voor de toelichting bij 2:9 en 2:12.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [ ] APV 4:6b en 4:13 lid 1 b → via APV 1:1 art. 1 lid 1 e (‘bromfiets’). 4:7 en 4:13 lid 1, en toelichting 4:15 → art. 1 lid 1 b (‘weg’). Toelichting 4:6b en 4:7 → ruimte voor aanvulling door de APV, mede art. 2 en 2a.

## Hoofdstuk 5

Verwijzende bron: [CVDR639813 versie 8](https://lokaleregelgeving.overheid.nl/CVDR639813/8). Peildatum 9 februari 2024, met de hieronder
genoemde historische uitzonderingen. Doelbron: [Wegenverkeerswet 1994](https://wetten.overheid.nl/BWBR0006622/2024-02-09).

- [x] 5:2–5:12 en 5:32–5:33 → via APV 1:1 art. 1 lid 1 b en e (weg, bromfiets waar gebruikt). Deze artikelen gebruiken `H1.art1_1_weg` en `H1.art1_1_bromfiets`, die nu op art. 1 steunen.
- [x] 5:15 lid 3 a → art. 5 (`art5_15_overtreding`: valt de gedraging onder art. 5, dan is het ventverbod niet overtreden).
- [x] 5:33 → art. 18 lid 1 (`art18_lid1_bevoegd`): op gemeentelijke wegen neemt het college de verkeersbesluiten.
- [x] Toelichting 5:4 → art. 72 en 73 (keuringsplicht) staan bij het [Besluit voertuigen](../BesluitVoertuigen/README.md) (`art4_keuringsplicht`). De technische eisen krachtens art. 71 zijn niet uitgewerkt; de APV-norm verwijst er niet naar.
