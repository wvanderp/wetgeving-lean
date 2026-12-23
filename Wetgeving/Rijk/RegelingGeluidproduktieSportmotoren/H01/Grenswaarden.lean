import Basis.Verwijzing
/-!
# Regeling geluidproduktie sportmotoren (art. 1)

Bron: BWBR0007977, toestand 1 mei 1996 (`BWBR0007977_1996-05-01_0.xml` uit de BWB-repository),
geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0007977/2024-02-09>

De minister stelt hier het geluiddrukniveau vast waarnaar art. 4 lid 1 van het Besluit
geluidproduktie sportmotoren verwijst.
-/

namespace Wetgeving.RegelingGeluidproduktieSportmotoren

/-- Art. 1 lid 1, eerste kolom: waarvoor de sportmotor bedoeld is. -/
@[artikel "1" 1]
inductive Wedstrijdsoort where
  /-- Behendigheidswedstrijden (trial). -/
  | trial
  | cross
  | wegraceSportproduktiemotor
  | wegraceAndereCategorie
  deriving DecidableEq, Repr

/-- Art. 1 lid 1, tweede kolom: toelaatbaar geluiddrukniveau in dB(A). -/
@[artikel "1" 1]
def art1_lid1_grenswaarde : Wedstrijdsoort → Nat
  | .trial => 94
  | .cross => 98
  | .wegraceSportproduktiemotor => 102
  | .wegraceAndereCategorie => 105

/-- Art. 1: het gemeten niveau (volgens de bijlage, lid 2) overschrijdt de grenswaarde. -/
@[artikel "1"]
def art1_overschrijdt (s : Wedstrijdsoort) (gemeten : Nat) : Bool :=
  decide (art1_lid1_grenswaarde s < gemeten)

/-- Bijlage, 4.1: het voorgeschreven toerental (per minuut) bij de meting, naar cilinderinhoud
in cm³. -/
def bijlage4_1_toerental (cilinderinhoud : Nat) : Nat :=
  if cilinderinhoud ≤ 125 then 7000
  else if cilinderinhoud ≤ 250 then 5000
  else if cilinderinhoud ≤ 500 then 4500
  else 4000

/-- Precies op de grenswaarde is toegestaan. -/
example : art1_overschrijdt .cross 98 = false ∧ art1_overschrijdt .cross 99 = true := by decide

end Wetgeving.RegelingGeluidproduktieSportmotoren
