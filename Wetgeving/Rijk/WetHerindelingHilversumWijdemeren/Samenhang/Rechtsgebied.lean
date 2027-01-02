import Wetgeving.Rijk.WetHerindelingHilversumWijdemeren.P1.Herindeling
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen

namespace Wetgeving.WetHerindelingHilversumWijdemeren

/-- Art. 2 en 5 (Stb. 2026, 208): Wijdemeren valt tot de herindeling onder Midden-Nederland.
Daarna ligt het aan Hilversum toegevoegde grondgebied nog steeds in hetzelfde rechtsgebied. -/
@[artikel "5"]
theorem zelfdeRechtbank :
    let w : WetOpDeRechterlijkeIndeling.Gemeente := ⟨"Wijdemeren", .noordHolland⟩
    let h : WetOpDeRechterlijkeIndeling.Gemeente := ⟨"Hilversum", .noordHolland⟩
    toegevoegdAan = [.hilversum] ∧
    w.arrondissementOp (herindeling.nr - 1) = some .middenNederland ∧
    w.arrondissementOp herindeling.nr = none ∧
    h.arrondissementOp herindeling.nr = some .middenNederland ∧
    (w.arrondissementOp (herindeling.nr - 1)).map (·.ressort) = h.ressort := by decide +kernel

end Wetgeving.WetHerindelingHilversumWijdemeren
