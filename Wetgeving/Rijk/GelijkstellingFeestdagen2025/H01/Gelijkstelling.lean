import Basis.Kalender
import Basis.Verwijzing

/-!
# Besluit gelijkstelling feestdagen van 1 juli 2025

Besluit van 1 juli 2025, nr. 2025001422, Stcrt. 2025, 24713 (21 juli 2025), op grond van art. 3 lid 3 van de Algemene termijnenwet. Het
volgt op het besluit van 8 maart 2022, dat tot en met 2025 dagen aanwees. https://zoek.officielebekendmakingen.nl/stcrt-2025-24713.html
-/

namespace Wetgeving.GelijkstellingFeestdagen2025

/-- Art. 1: de dagen die met een algemeen erkende feestdag worden gelijkgesteld. -/
@[artikel "1"]
def art1_gelijkgesteldeDagen : List Datum :=
  [⟨2026, 1, 2⟩, ⟨2026, 5, 15⟩, ⟨2027, 5, 7⟩, ⟨2028, 4, 28⟩, ⟨2028, 5, 26⟩]

/-- Alle aangewezen dagen zijn vrijdagen. -/
theorem art1_alleenVrijdagen :
    art1_gelijkgesteldeDagen.all (fun d => d.geldig && Kalender.weekdag d.nr == .vrijdag) = true := by decide

end Wetgeving.GelijkstellingFeestdagen2025
