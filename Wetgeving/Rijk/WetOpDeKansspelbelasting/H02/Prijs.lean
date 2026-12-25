import Wetgeving.Rijk.WetOpDeKansspelbelasting.H01.Belastingplicht

/-!
# Wet op de kansspelbelasting, art. 3 en 4: waarover, en wat vrij is

Bron: zie `H01/Belastingplicht`. Bedragen zijn in eurocent.
-/

namespace Wetgeving.WetOpDeKansspelbelasting

/-- Wat de winnaar krijgt en wat hij heeft ingelegd. Bij onderdeel i tellen alle prijzen en inzetten van een kalendermaand. -/
structure Winst where
  /-- Art. 3 lid 3: een prijs in natura telt voor de waarde in het economische verkeer. -/
  prijs : Nat
  inleg : Nat
  deriving DecidableEq, Repr

/-- Art. 3 lid 1 onder b en c: de grondslag bij de winnaar. Onder g en h is dat de hele prijs, onder i alleen de winst van de maand. -/
@[artikel "3" 1]
def art3_lid1_grondslag (o : Onderdeel) (w : Winst) : Nat := match o with
  | .g | .h => w.prijs
  | .i => w.prijs - w.inleg
  | _ => 0

/-- Art. 4 lid 1: vrij is een prijs van niet meer dan € 449, en een prijs die niet boven de inleg uitgaat. Alleen onder g en h. -/
@[artikel "4" 1]
def art4_lid1_vrijgesteld (o : Onderdeel) (w : Winst) : Bool :=
  (o == .g || o == .h) && (decide (w.prijs ≤ 44900) || decide (w.prijs ≤ w.inleg))

/-- Art. 4 lid 2: prijzen van dezelfde schuldenaar op grond van dezelfde trekking gelden samen als één prijs. -/
@[artikel "4" 2]
def art4_lid2_samen (l : List Winst) : Winst := ⟨(l.map (·.prijs)).sum, (l.map (·.inleg)).sum⟩

/-- **Een prijs splitsen over twee loten helpt niet.** Twee keer € 300 in één trekking is samen € 600 en dus belast. -/
theorem art4_lid2_splitsen :
    art4_lid1_vrijgesteld .g ⟨30000, 1500⟩ = true ∧
      art4_lid1_vrijgesteld .g (art4_lid2_samen [⟨30000, 1500⟩, ⟨30000, 1500⟩]) = false := by decide

end Wetgeving.WetOpDeKansspelbelasting
