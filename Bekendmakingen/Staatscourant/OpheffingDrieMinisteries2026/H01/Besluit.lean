import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit opheffing Ministeries van Asiel en Migratie, van Volkshuisvesting en Ruimtelijke Ordening en van Klimaat en Groene Groei

Bron: Stcrt. 2026, 8177. <https://zoek.officielebekendmakingen.nl/stcrt-2026-8177.html>
-/

namespace Bekendmakingen.OpheffingDrieMinisteries2026

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "die het Ministerie van Asiel en Migratie betreffen". -/
@[artikel "1"]
def art1_alles : List Verandering :=
  [.alles [.asielMigratie] .justitieVeiligheid,
   .alles [.volkshuisvestingRuimtelijkeOrdening] .binnenlandseZakenKoninkrijksrelaties,
   .alles [.klimaatGroeneGroei] .economischeZakenKlimaat]

/-- Art. 2: "het Ministerie van Volkshuisvesting en Ruimtelijke Ordening en het Ministerie van Klimaat en Groene Groei worden opgeheven". -/
@[artikel "2"]
def art2_opheffing : List Verandering :=
  [.opheffing .asielMigratie,
   .opheffing .volkshuisvestingRuimtelijkeOrdening,
   .opheffing .klimaatGroeneGroei]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OpheffingDrieMinisteries2026"
  vindplaats := "Stcrt. 2026, 8177"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2026-8177.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2026, 2, 23⟩
  bekendgemaakt := ⟨2026, 2, 24⟩
  ingang := .terugTot ⟨2026, 2, 23⟩ 2
  veranderingen := art1_alles ++ art2_opheffing

end Bekendmakingen.OpheffingDrieMinisteries2026
