import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# De gelijkgestelde dagen en de Algemene termijnenwet
-/

namespace Wetgeving.GelijkstellingFeestdagen2025

open AlgemeneTermijnenwet (isFeestdag teltMee einddag)

set_option maxRecDepth 8000 in
/-- **Elke aangewezen vrijdag volgt op een feestdag** (Nieuwjaarsdag, Hemelvaartsdag of Koningsdag). Door het besluit telt zij niet mee voor een
termijn; zonder het besluit was het een gewone dag. -/
theorem art1_naFeestdag :
    ∀ d ∈ art1_gelijkgesteldeDagen, isFeestdag (d.nr - 1) = true ∧ isFeestdag d.nr = false ∧ teltMee d.nr = false := by decide

set_option maxRecDepth 8000 in
/-- **Wie tot Hemelvaartsdag 2026 de tijd had, kreeg er vier dagen bij.** Een termijn van twee weken vanaf 30 april 2026 eindigt op donderdag
14 mei. Vrijdag 15 mei telt niet mee, dus het wordt maandag 18 mei. -/
theorem hemelvaart2026 :
    einddag (Datum.nr ⟨2026, 4, 30⟩) (.weken 2) = some (Datum.nr ⟨2026, 5, 18⟩) := by decide

end Wetgeving.GelijkstellingFeestdagen2025
