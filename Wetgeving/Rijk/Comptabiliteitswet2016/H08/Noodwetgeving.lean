import Basis.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Begrotingsfonds

/-!
# Comptabiliteitswet 2016, hoofdstuk 8: afwijken in buitengewone omstandigheden (art. 8.1)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Het koninklijk besluit dat de minister van Financiën bevoegd maakt om van de wet af te wijken, en wat erop volgt. -/
@[artikel "8.1" 1, artikel "8.1" 2, artikel "8.1" 3, artikel "8.1" 4, artikel "8.1" 5]
structure Noodbevoegdheid where
  /-- Lid 1: buitengewone omstandigheden maken het noodzakelijk (oordeel). -/
  noodzakelijk : Bool
  /-- Lid 1: op voordracht van de minister-president. -/
  voordrachtMP : Bool
  /-- Lid 5: het besluit werkt meteen na de bekendmaking. -/
  bekendgemaakt : Option Dag
  /-- Lid 3: de Staten-Generaal verwierpen het voorstel over de voortduring. -/
  verworpen : Bool := false
  /-- Lid 3 en 4: het besluit tot buitenwerkingstelling is bekendgemaakt. -/
  buitenWerkingVanaf : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 8.1 lid 1, 3, 4 en 5: geldt de bevoegdheid op deze dag? Verwerping beëindigt haar niet vanzelf: er is een nieuw koninklijk besluit nodig. -/
@[artikel "8.1" 1, artikel "8.1" 3, artikel "8.1" 4, artikel "8.1" 5]
def Noodbevoegdheid.geldt (n : Noodbevoegdheid) (dag : Dag) : Bool :=
  n.noodzakelijk && n.voordrachtMP && n.bekendgemaakt.any (fun b => decide (b ≤ dag)) && !n.buitenWerkingVanaf.any (fun e => decide (e ≤ dag))

/-- Art. 8.1 lid 3 en 4: moet de regering de bevoegdheid intrekken? -/
@[artikel "8.1" 3, artikel "8.1" 4]
def Noodbevoegdheid.moetIntrekken (n : Noodbevoegdheid) (omstandighedenLatenToe : Bool) : Bool := n.verworpen || omstandighedenLatenToe

/-- **Zegt het parlement nee, dan geldt de noodbevoegdheid nog tot de regering haar zelf intrekt.** Dat moet "onverwijld", maar van rechtswege eindigt zij niet. -/
theorem nood_naVerwerping (d dag : Nat) (h : d ≤ dag) (l : Bool) : (Noodbevoegdheid.mk true true (some d) true none).geldt dag = true ∧ (Noodbevoegdheid.mk true true (some d) true none).moetIntrekken l = true ∧ (Noodbevoegdheid.mk true true (some d) true (some dag)).geldt dag = false ∧ (Noodbevoegdheid.mk true true none false none).geldt dag = false ∧
    (Noodbevoegdheid.mk true false (some d) false none).geldt dag = false ∧ (Noodbevoegdheid.mk false true (some d) false none).geldt dag = false ∧ (Noodbevoegdheid.mk true true (some d) false none).moetIntrekken l = l := by
  have h' : decide (d ≤ dag) = true := decide_eq_true h
  refine ⟨?_, rfl, ?_, rfl, rfl, rfl, rfl⟩
  · simp only [Noodbevoegdheid.geldt, Option.any, h']; rfl
  · simp [Noodbevoegdheid.geldt]

/-- Van welke wet de minister van Financiën dan kan afwijken. -/
@[artikel "8.1" 1]
inductive Afwijkwet where
  | dezeWet
  /-- De wet die een begrotingsfonds instelt (art. 2.11 lid 2). -/
  | instellingswet (fonds : Begrotingsfonds)
  | andereWet
  deriving DecidableEq, Repr

/-- Art. 8.1 lid 1: kan hij daarvan afwijken? -/
@[artikel "8.1" 1]
def Afwijkwet.mag : Afwijkwet → Bool
  | .dezeWet => true
  | .instellingswet f => f.voldoet
  | .andereWet => false

/-- **In nood kan Financiën geld uit het deltafonds halen, maar geen belasting verhogen**: het fonds staat in een wet die art. 2.11 noemt, een belastingwet niet. -/
theorem nood_fondsen : (Afwijkwet.instellingswet ⟨true, true, true, true, true, true⟩).mag = true ∧ (Afwijkwet.instellingswet ⟨true, true, false, true, true, true⟩).mag = false ∧ Afwijkwet.andereWet.mag = false ∧ Afwijkwet.dezeWet.mag = true := by decide

/-- Hoe de bevoegdheid in werking kan komen: rechtstreeks (art. 8.1), of doordat een noodtoestand is afgekondigd. Dan kan art. 8.1 lid 1 via lijst A of B van de Coördinatiewet uitzonderingstoestanden in werking worden gesteld. -/
@[artikel "8.1" 1]
inductive Noodroute where
  | rechtstreeks | beperkteNoodtoestand | algemeneNoodtoestand
  deriving DecidableEq, Repr

/-- Art. 8.1 lid 1 ("Onverminderd"): is er eerst een noodtoestand nodig? -/
@[artikel "8.1" 1]
def Noodroute.vraagtNoodtoestand (r : Noodroute) : Bool := r != .rechtstreeks

vereist CoordinatiewetUitzonderingstoestanden art "7" lid 1 voor Noodroute.vraagtNoodtoestand omdat "lijst A noemt art. 8.1 lid 1"
vereist CoordinatiewetUitzonderingstoestanden art "8" lid 1 voor Noodroute.vraagtNoodtoestand omdat "lijst B noemt art. 8.1 lid 1"

/-- Van de begrotingsregels kan dus worden afgeweken zonder dat er een noodtoestand is. -/
theorem nood_zonderNoodtoestand (r : Noodroute) : r.vraagtNoodtoestand = false ↔ r = .rechtstreeks := by cases r <;> decide

/-- Art. 8.1 lid 2 en 6: wat er direct na het besluit moet gebeuren: een wetsvoorstel aan de Tweede Kamer en plaatsing in het Staatsblad. -/
@[artikel "8.1" 2, artikel "8.1" 6]
def nazorgInOrde (wetsvoorstelOnverwijld inStaatsblad : Bool) : Bool := wetsvoorstelOnverwijld && inStaatsblad

/-- Beide zijn verplicht, maar het besluit werkt ook zonder: de werking hangt alleen aan de bekendmaking. -/
theorem nood_nazorg (w s : Bool) (d : Nat) : (nazorgInOrde w s = true ↔ w = true ∧ s = true) ∧ (Noodbevoegdheid.mk true true (some d) false none).geldt d = true := by
  refine ⟨by cases w <;> cases s <;> decide, ?_⟩
  simp [Noodbevoegdheid.geldt]

end Wetgeving.Comptabiliteitswet2016
