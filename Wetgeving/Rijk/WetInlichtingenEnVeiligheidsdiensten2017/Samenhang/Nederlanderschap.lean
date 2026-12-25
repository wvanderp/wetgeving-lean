import Wetgeving.Rijk.RijkswetNederlanderschap.H05.Verlies
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies

/-! # De commissie van toezicht en intrekking van het Nederlanderschap (art. 97 lid 3 onder d) -/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 97 lid 3 onder d: welk college ziet toe op een intrekking wegens aansluiting bij een terroristische organisatie
(art. 14 lid 4 Rijkswet op het Nederlanderschap)? `none`: er is geen bevoegdheid tot intrekken. -/
@[artikel "97" 3]
def toezichtOpIntrekking (geboren : Datum) (op : Dag) (buitenKoninkrijk aangesloten opLijst nationaleVeiligheid : Bool)
    : Option College :=
  if RijkswetNederlanderschap.art14_lid4_intrekking geboren op buitenKoninkrijk aangesloten opLijst nationaleVeiligheid then
    some Controletaak.intrekkingNederlanderschap.college else none

/-- **Toezicht zonder tanden.** Voor een meerderjarige uitreiziger kijkt de afdeling toezicht mee, maar haar oordeel bindt de
minister niet. Van een zeventienjarige of iemand binnen het Koninkrijk kan het Nederlanderschap zo niet worden ingetrokken.
-/
theorem intrekking_toezicht :
    toezichtOpIntrekking ⟨2000, 1, 1⟩ (Datum.nr ⟨2024, 2, 9⟩) true true true true = some .afdelingToezicht ∧
      Controletaak.intrekkingNederlanderschap.bindend = false ∧
      toezichtOpIntrekking ⟨2006, 2, 10⟩ (Datum.nr ⟨2024, 2, 9⟩) true true true true = none ∧
      toezichtOpIntrekking ⟨2000, 1, 1⟩ (Datum.nr ⟨2024, 2, 9⟩) false true true true = none := by decide +kernel

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
