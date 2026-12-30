import Basis.Verwijzing

/-!
# Wet op de huurtoeslag, art. 13 lid 1 en 14 lid 1 en 2: de huurgrens en het norminkomen

Bron: BWBR0008659, toestand 1 januari 2026.
<https://wetten.overheid.nl/BWBR0008659/2026-01-01>

Bedragen in centen, zoals zij in 2026 gelden; zij veranderen elk jaar op 1 januari (art. 27).
-/

namespace Wetgeving.WetOpDeHuurtoeslag

/-- Art. 13 lid 1: de maximale huur per maand. `onderdeelA`: iemand in huis is 21 jaar of ouder, er is een kind, of de huurder, partner of medebewoner heeft een handicap. -/
@[artikel "13" 1]
def art13_lid1_huurgrens (onderdeelA : Bool) : Nat := if onderdeelA then 93293 else 49820

/-- De huishoudens van art. 14 lid 1. -/
@[artikel "14" 1]
inductive Huishouden where
  | eenpersoons | meerpersoons | eenpersoonsouderen | meerpersoonsouderen
  deriving DecidableEq, Repr

/-- Art. 14 lid 1: het norminkomen per jaar. -/
@[artikel "14" 1]
def Huishouden.lid1 : Huishouden → Nat
  | .eenpersoons => 2940000
  | .meerpersoons => 3992500
  | .eenpersoonsouderen => 2808978
  | .meerpersoonsouderen => 3718399

/-- Art. 14 lid 2: bij ouderen komt er een bedrag bij. -/
@[artikel "14" 2]
def Huishouden.norminkomen (h : Huishouden) : Nat := h.lid1 + match h with
  | .eenpersoonsouderen => 66500
  | .meerpersoonsouderen => 146200
  | _ => 0

/-- **Ook met de verhoging blijft het norminkomen van ouderen onder dat van anderen**, al scheelt het voor een alleenstaande nog geen € 650. -/
theorem art14_ouderen : Huishouden.eenpersoonsouderen.norminkomen = 2875478 ∧ Huishouden.meerpersoonsouderen.norminkomen = 3864599 ∧ Huishouden.eenpersoons.norminkomen - Huishouden.eenpersoonsouderen.norminkomen < 65000 ∧
    Huishouden.meerpersoonsouderen.norminkomen < Huishouden.meerpersoons.norminkomen := by decide

end Wetgeving.WetOpDeHuurtoeslag
