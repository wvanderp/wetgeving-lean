import Wetgeving.Rijk.Waterschapswet.H17b.Zuiveringsheffing

/-!
# Waterschapswet, titel VI: de verslagen aan het parlement (art. 165)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Het overgangsrecht voor bedrijven (art. 166) staat in `H17b/Zuiveringsheffing.lean`, dat voor zittende bestuurders (art. 173) in `H05/DagelijksBestuur.lean`. Art. 180 geeft alleen de citeertitel. Art. 167–171 en 174–179 zijn vervallen.
-/

namespace Wetgeving.Waterschapswet

/-- Waarover de Minister van Infrastructuur en Waterstaat een verslag aan de Staten-Generaal stuurt (art. 165). -/
@[artikel "165" 1, artikel "165" 2]
inductive Evaluatie where
  /-- Lid 1: de peiling voor een wateraanvoerproject (art. 122 lid 5). -/
  | wateraanvoerpeiling
  /-- Lid 2: belastinggeld voor hernieuwbare energie (art. 117 lid 3 en 122d lid 5 onder d). -/
  | hernieuwbareEnergie
  deriving DecidableEq, Repr

/-- Art. 165: de laatste dag: vijf en tien jaar na de inwerkingtreding op 1 januari 2026. -/
@[artikel "165" 1, artikel "165" 2]
def Evaluatie.uiterlijk : Evaluatie → Dag
  | .wateraanvoerpeiling => Kalender.jarenLater overgang2026.nr 5
  | .hernieuwbareEnergie => Kalender.jarenLater overgang2026.nr 10

/-- **Het verslag over de zonneparken komt als ook het overgangsrecht voor bedrijven afloopt**: begin 2036. -/
theorem evaluatie_termijnen : Evaluatie.wateraanvoerpeiling.uiterlijk = Datum.nr ⟨2031, 1, 1⟩ ∧ Evaluatie.hernieuwbareEnergie.uiterlijk = Datum.nr ⟨2036, 1, 1⟩ ∧ (Overgangsbedrijf.mk true 5 none none).oudRecht Evaluatie.hernieuwbareEnergie.uiterlijk = false ∧
    (Overgangsbedrijf.mk true 5 none none).oudRecht (Evaluatie.hernieuwbareEnergie.uiterlijk - 1) = true := by decide +kernel

end Wetgeving.Waterschapswet
