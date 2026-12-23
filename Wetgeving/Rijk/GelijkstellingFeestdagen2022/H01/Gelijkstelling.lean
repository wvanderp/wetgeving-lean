import Basis.Verwijzing
import Basis.Kalender

/-!
# Besluit gelijkstelling feestdagen van 8 maart 2022

Besluit van 8 maart 2022, nr. 2022000289, Stcrt. 2022, 7812, op grond van art. 3 lid 3 van de
Algemene termijnenwet. https://zoek.officielebekendmakingen.nl/stcrt-2022-7812.html
-/

namespace Wetgeving.GelijkstellingFeestdagen2022

/-- Art. 1: de dagen die met een algemeen erkende feestdag worden gelijkgesteld. -/
@[artikel "1"]
def art1_gelijkgesteldeDagen : List Datum :=
  [⟨2023, 4, 28⟩, ⟨2023, 5, 19⟩, ⟨2024, 5, 10⟩, ⟨2024, 12, 27⟩, ⟨2025, 5, 30⟩]

/-- Art. 1, op dagnummer. -/
@[artikel "1"]
def art1_isGelijkgesteld (d : Dag) : Bool :=
  (art1_gelijkgesteldeDagen.map Datum.nr).contains d

/-- Alle aangewezen dagen zijn vrijdagen: een dag tussen een feestdag en het weekend. -/
theorem art1_alleenVrijdagen :
    art1_gelijkgesteldeDagen.all (fun d => d.geldig && Kalender.weekdag d.nr == .vrijdag) = true := by
  decide

end Wetgeving.GelijkstellingFeestdagen2022
