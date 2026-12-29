import Wetgeving.Rijk.Grondwet.H01.Gelijkheid
import Wetgeving.Rijk.RijkswetNederlanderschap.H02.VanRechtswege

/-!
# De Rijkswet op het Nederlanderschap als uitvoering van art. 2 lid 1 Grondwet

"De wet regelt wie Nederlander is." De Grondwet zegt dus zelf niet wie dat is.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-- **Hier geboren worden maakt niemand Nederlander.** De Grondwet laat die keuze aan de wet, en die kijkt naar de ouders. Pas de derde generatie in het Koninkrijk is het door geboorte, en alleen wie vanaf
1 april 2003 is geboren. -/
theorem art3_geboorteplaatsNietGenoeg (g : Dag) (p : Plaats) : Grondwet.art2_lid1_nederlanderschap.nageleefd none = false ∧ Grondwet.art2_lid1_nederlanderschap.nageleefd (some .wet) = true ∧
    art3_nederlander g p [] [] = false ∧ art3_nederlander (Datum.nr ⟨2003, 4, 1⟩) .europeesNederland [] [⟨.europeesNederland, .europeesNederland⟩] = true ∧
    art3_nederlander (Datum.nr ⟨2003, 3, 31⟩) .europeesNederland [] [⟨.europeesNederland, .europeesNederland⟩] = false := by
  refine ⟨rfl, rfl, by simp [art3_nederlander, art3_lid1_nederlander, art3_lid3_nederlander], by decide +kernel, by decide +kernel⟩

end Wetgeving.RijkswetNederlanderschap
