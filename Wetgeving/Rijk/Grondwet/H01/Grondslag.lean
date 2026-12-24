import Basis.Verwijzing

/-!
# Grondwet: wie mag regelen of beperken?

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De Grondwet geeft per onderwerp aan of de formele wetgever het zelf moet doen, of het mag overlaten (delegeren).
Zij gebruikt daarvoor vaste woorden. `Samenhang/Delegatie.lean` geeft het overzicht van alle bepalingen.
-/

namespace Wetgeving.Grondwet

/-! ## Grondslag van een beperking

De Grondwet onderscheidt "bij de wet" (alleen de formele wetgever) van "bij of krachtens de wet"
(ook een lager orgaan, na delegatie). "De wet kan regels stellen" (art. 6 lid 2, art. 9 lid 2)
laat delegatie toe; zo stelt de gemeenteraad krachtens de Wom regels over manifestaties. -/

/-- Waarop een beperking van een grondrecht berust. -/
inductive Grondslag where
  /-- Een formele wet (regering en Staten-Generaal samen). -/
  | wet
  /-- Een regeling of besluit van een ander orgaan op grond van een wet (delegatie, attributie). -/
  | krachtensWet
  /-- Geen wettelijke grondslag. -/
  | geen
  deriving DecidableEq, Repr

/-- "bij de wet": alleen de formele wetgever. -/
def bijDeWet : Grondslag → Bool
  | .wet => true
  | _ => false

/-- "bij of krachtens de wet": de formele wetgever of een orgaan waaraan de wet dat overlaat. -/
def bijOfKrachtensDeWet : Grondslag → Bool
  | .geen => false
  | _ => true

/-- Wat "bij de wet" mag, mag ook "bij of krachtens de wet". -/
theorem bijDeWet_bijOfKrachtens (g : Grondslag) (h : bijDeWet g = true) :
    bijOfKrachtensDeWet g = true := by
  cases g <;> simp_all [bijDeWet, bijOfKrachtensDeWet]

/-! ## De woorden waarmee de Grondwet delegatie toelaat of uitsluit -/

/-- De formule waarmee een grondwetsbepaling de wetgever aanspreekt. -/
inductive Wetsterm where
  /-- "bij de wet", "de wet bepaalt", "de wet wijst aan", "bij de wet gestelde beperkingen". -/
  | wetZelf
  /-- "de wet regelt", "de wet stelt regels", "bij de wet geregeld", "volgens bij de wet te stellen regels". -/
  | regelen
  /-- "bij of krachtens de wet", "krachtens de wet", "uit kracht van een wet". -/
  | bijOfKrachtens
  deriving DecidableEq, Repr

/-- Mag de wetgever het onderwerp ten dele aan een lager orgaan overlaten?

Interpretatiekeuze: sinds 1983 geldt als vaste terminologie dat ook "regelen", "regels" en "regeling" delegatie
toelaten, en niet alleen "krachtens". Zo is `art6_lid2_regelToegestaan` ook gelezen. De andere lezing staat in
`toegestaanLetterlijk`: alleen het woord "krachtens" opent delegatie. Art. 23 heeft de tekst van vóór 1983 grotendeels
behouden; daar is omstreden hoeveel de wetgever mag overlaten. -/
def Wetsterm.delegatie : Wetsterm → Bool
  | .wetZelf => false
  | .regelen | .bijOfKrachtens => true

/-- Voldoet een regeling met grondslag `g` aan de formule? -/
def Wetsterm.toegestaan (t : Wetsterm) (g : Grondslag) : Bool :=
  if t.delegatie then bijOfKrachtensDeWet g else bijDeWet g

/-- De andere lezing: alleen "krachtens" laat delegatie toe. -/
def Wetsterm.toegestaanLetterlijk : Wetsterm → Grondslag → Bool
  | .bijOfKrachtens, g => bijOfKrachtensDeWet g
  | _, g => bijDeWet g

/-- De twee lezingen verschillen in precies één geval: een lagere regeling waar de Grondwet "regelen" of "regels" zegt. -/
theorem Wetsterm.lezingen (t : Wetsterm) (g : Grondslag) :
    t.toegestaan g ≠ t.toegestaanLetterlijk g ↔ t = .regelen ∧ g = .krachtensWet := by
  cases t <;> cases g <;> decide

/-- Welke formule er ook staat: de formele wetgever mag het altijd zelf doen, en zonder wettelijke grondslag mag het nooit. -/
theorem Wetsterm.grenzen (t : Wetsterm) : t.toegestaan .wet = true ∧ t.toegestaan .geen = false := by
  cases t <;> decide

/-- Een bepaling die de wetgever iets opdraagt ("de wet regelt") of toestaat ("de wet kan"). -/
structure Opdracht where
  term : Wetsterm
  /-- `true`: de wetgever moet. `false`: hij mag. -/
  verplicht : Bool := true
  deriving DecidableEq, Repr

/-- Voldoet de wetgever aan de opdracht? `regeling` is wat er is; `none` staat voor geen regeling. -/
def Opdracht.nageleefd (o : Opdracht) (regeling : Option Grondslag) : Bool :=
  match regeling with
  | none => !o.verplicht
  | some g => o.term.toegestaan g

end Wetgeving.Grondwet
