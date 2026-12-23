import Basis.Verwijzing
import Basis.Kalender

/-!
# Algemene wet inzake rijksbelastingen: bewaarplicht

Bron: BWBR0002320, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 52 leden 1, 2 en 4.

APV 3:17 lid 2 onder c eist dat de bedrijfsadministratie "met inachtneming van de wettelijke termijnen"
wordt bewaard. Art. 52 lid 4 geeft voor de fiscale administratie een termijn van zeven jaar.
-/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

/-- Art. 52 lid 2: administratieplichtigen. -/
@[artikel "52" 2]
inductive Administratieplichtige where
  | lichaam
  /-- b: natuurlijk persoon met een bedrijf, zelfstandig beroep of winst uit onderneming. -/
  | ondernemer
  | inhoudingsplichtige
  /-- d: resultaat uit overige werkzaamheden, art. 3.91, 3.92 en 3.92b Wet IB 2001. -/
  | overigeWerkzaamheid
  | geen
  deriving DecidableEq, Repr

@[artikel "52" 2]
def art52_lid2_administratieplichtig : Administratieplichtige → Bool
  | .geen => false
  | _ => true

/-- Art. 52 lid 4: zeven jaar. -/
@[artikel "52" 4]
def art52_lid4_jaren : Nat := 7

/-- Art. 52 lid 4: is een gegevensdrager op dag `nu` lang genoeg bewaard, als hij op `vernietigd` is
weggedaan? De wet noemt het begin van de termijn niet; `vanaf` is daarom invoer. -/
@[artikel "52" 4]
def art52_lid4_nageleefd (wie : Administratieplichtige) (andersBepaald : Bool) (vanaf nu : Dag)
    (vernietigd : Option Dag) : Bool :=
  !art52_lid2_administratieplichtig wie || andersBepaald ||
    vernietigd.all (fun d => decide (nu < d) || decide (Kalender.jarenLater vanaf art52_lid4_jaren ≤ d))

set_option maxRecDepth 8000 in
/-- Administratie die vanaf 1 januari 2017 bewaard moet worden, mag op 1 januari 2024 weg, maar niet op
31 december 2023. -/
example :
    art52_lid4_nageleefd .ondernemer false (Datum.nr ⟨2017, 1, 1⟩) (Datum.nr ⟨2024, 2, 9⟩)
      (some (Datum.nr ⟨2024, 1, 1⟩)) = true ∧
    art52_lid4_nageleefd .ondernemer false (Datum.nr ⟨2017, 1, 1⟩) (Datum.nr ⟨2024, 2, 9⟩)
      (some (Datum.nr ⟨2023, 12, 31⟩)) = false := by decide

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
