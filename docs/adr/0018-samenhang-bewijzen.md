# 0018. Een artikel is pas af als het met andere regels meedoet

- **Status:** geldt
- **Datum:** 25 december 2026
- **Wie:** voorstel van een agent na een review, akkoord van de beheerder

## Context

De beheerder vroeg op 24 december 2026 of het project Lean echt benut, of alleen losse beweringen opschrijft. De review vond:

- ongeveer 35% van de definities werd nergens gebruikt;
- op 79 plekken kon een koppeling met een andere wet al worden gemaakt;
- een stelling met "grondwet" in haar naam gebruikte de Grondwet uit de repo niet, maar een overgetypte versie van de eisen.

Een fout in zo'n losse regel valt niet op, want niets hangt ervan af.

## Besluit

- Een nieuwe regel wordt gebruikt door een andere regel, of een benoemde stelling zegt er iets over.
- Verbanden tussen regelingen staan in `Samenhang/`. Een stelling over twee wetten noemt de definities van allebei.
- Lukt een bewijs niet omdat de teksten botsen, dan is dat een bevinding. De stelling wordt niet afgezwakt.

## Gevolgen

- Een verkeerd overgenomen termijn of voorwaarde kan een bewijs laten mislukken.
- Tegenstrijdigheden tussen wetten komen aan het licht.
- Een artikel uitwerken duurt langer. Oude regels voldoen nog lang niet allemaal; [0019](0019-kwaliteit-gaat-niet-achteruit.md) regelt
  hoe dat beter wordt.

Het eerste voorbeeld is [Gemeentewet en Grondwet](../../Wetgeving/Rijk/Gemeentewet/Samenhang/Grondwet.lean). De precieze eisen staan in
[AGENTS.md](../../AGENTS.md#wanneer-is-het-af).
