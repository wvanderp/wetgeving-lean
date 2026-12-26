# Wegenverkeerswet 1994

BWBR0006622, toestand van 2026-09-01, [brontekst](https://wetten.overheid.nl/BWBR0006622/2026-09-01).

## Uitgewerkt

- Art. 1 lid 1 onder b (`H01/Begrippen.lean`, `art1_lid1_b_weg` op een `Wegvak`).
- Art. 1 lid 1 onder c, e en ea: motorrijtuig, bromfiets (subonderdelen a–d en de kentekenbewijsregel) en fiets met trapondersteuning.
- Onder e noemt het gehandicaptenvoertuig zonder het te definiëren. De definitie staat in art. 1 [RVV 1990](../RVV1990/README.md) en verwijst terug naar de bromfiets. `RVV1990.art1_gehandicaptenvoertuig_vastPunt` bewijst dat de twee definities samen consistent zijn.
- Art. 2: de belangen van de verkeersregels (`Art2_Belang`), voor de vraag waar een gemeente mag aanvullen.
- Art. 5 (`H02/Verkeersgedrag.lean`, `art5_verboden` op een `Art5_Gedraging`).
- Art. 8 lid 1 tot en met 4 en 6 (`H02/Alcohol.lean`): rijden en fietsen na het drinken.
- Art. 10 (wedstrijden op de weg, `art10_lid1_verboden`, met de deelnemers van lid 3) voor de toelichting bij 2:24. Art. 1 en 2 voor de toelichting bij 2:9 en 2:12.
- Art. 4aua–4aui (`H01ba/Erkenningen.lean`): bedrijven die van de RDW mogen keuren, auto's op naam zetten of kentekenplaten maken. Zij hebben sinds 2026 een basiserkenning en een erkenning per soort handeling. Welke soorten er zijn, staat in het Besluit erkenningen wegverkeer.
- Art. 169a lid 2, 174d en 177 lid 3 (`H10/BoeteErkenningen.lean`): last, boete en straf voor wie doet alsof hij erkend is.
- Art. 186c (`H13/Overgangsrecht.lean`): erkenningen van vóór 2026.
- Art. 181 en 182 (`H11/Aansprakelijkheid.lean`, `art181_182_strafbaar`): straf voor de eigenaar of houder als de bestuurder onbekend is. Lid 5 geldt sinds 1 september 2026. Gebruikt door art. 154 lid 2 [Gemeentewet](../Gemeentewet/README.md).

## Wat er sinds 2024 veranderde

De begrippen weg, motorrijtuig, bromfiets en fiets met trapondersteuning zijn gelijk gebleven. Voor de APV, het RVV 1990 en de andere regelingen die ze gebruiken, verandert er dus niets. Art. 20b, waarmee de minister bijzondere bromfietsen aanwees, is op 1 januari 2026 vervallen; of een voertuig een bromfiets is, hangt daar niet van af. Rijden na een eerdere aanwijzing is niet onderzocht.

Overgangsrecht staat alleen in art. 186c. Geen uitspraak in `Rechtspraak/` rekent met een oude regel van deze wet.

## Interpretatiekeuzes

- Interpretatiekeuze onder e, subonderdelen b en c, 2°: "andere dan onder 1° genoemde motoren" gelezen als verbrandingsmotoren zonder elektrische ontsteking (zoals in Verordening (EU) 168/2013, categorieën L2e en L6e). Toets dit aan de parlementaire geschiedenis.

- Art. 4aui, 4auc lid 1 en 174d lid 6 laten twee lezingen toe. De keuze staat bij de regel; zie ook [BEVINDINGEN.md](BEVINDINGEN.md).

## Niet uitgewerkt

- Art. 1a (lichte elektrische voertuigen) geldt nog niet en heeft geen ingangsdatum.
- De overige artikelen die sinds 2024 zijn gewijzigd en geen regel hebben: 4b, 4av, 37, 42, 45a, 48–50, 61, 70b, 70i, 70j, 78, 86, 99, 106, 158a, 163, 174c en 176, en art. 177 lid 1 en 2.
- Art. 4aud lid 3–5 en 4auf: goedkeuring van apparatuur, persoonsgegevens en kosten.
- Art. 8 lid 5: drugs, en drugs samen met alcohol.
- Art. 1 lid 1 onder d (aanhangwagen) en leden 2–3 (bezitter, kentekenhouder als eigenaar) zijn niet uitgewerkt.
