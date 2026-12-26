import Basis.Verwijzing

/-!
# Provinciewet, Titel II hoofdstuk I: algemene bepaling (art. 6)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 6: "In elke provincie zijn er provinciale staten, gedeputeerde staten en een commissaris van de Koning." -/
@[artikel "6"]
inductive Orgaan where
  | staten
  | gedeputeerdeStaten
  | commissaris
  deriving DecidableEq, Repr

/-- Art. 6: de drie organen van het provinciebestuur, in de volgorde van de wet. -/
@[artikel "6"]
def art6_organen : List Orgaan := [.staten, .gedeputeerdeStaten, .commissaris]

/-- Art. 6 noemt elk orgaan precies één keer. -/
theorem art6_volledig (o : Orgaan) : art6_organen.count o = 1 := by cases o <;> decide

end Wetgeving.Provinciewet
