import Wetgeving.Rijk.Gemeentewet.H07.SecretarisGriffier
import Wetgeving.Rijk.Provinciewet.H05.Commissies

/-!
# Provinciewet, hoofdstuk VII: de secretaris en de griffier (art. 97–104e)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De verboden handelingen (art. 98) staan in `H02/Samenstelling.lean`. Art. 102 en 104c zijn vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Art. 97, 103 lid 2 en 104d lid 2: secretaris en griffier zijn er allebei en zijn niet dezelfde persoon; dat geldt ook voor hun vervangers. -/
@[artikel "97" 1, artikel "97" 2, artikel "103" 2, artikel "104d" 2]
def art97_voldaan {P : Type} [DecidableEq P] (secretaris griffier : Option P) : Bool :=
  match secretaris, griffier with
  | some s, some g => s != g
  | _, _ => false

/-- Eén persoon kan niet beide functies hebben, en geen van beide mag openstaan. -/
theorem art97_tweePersonen {P : Type} [DecidableEq P] (p q : P) : art97_voldaan (some p) (some p) = false ∧ art97_voldaan (some p) none = false ∧ art97_voldaan none (some p) = false ∧
    (art97_voldaan (some p) (some q) = true ↔ p ≠ q) := by simp [art97_voldaan]

/-- Art. 99, 103 lid 1, 104 lid 1 en 104d lid 1: wie de functionaris aanwijst en zijn vervanging regelt. -/
@[artikel "99", artikel "103" 1, artikel "104" 1, artikel "104d" 1]
def aanwijzer : Gemeentewet.Ondersteuner → Orgaan
  | .secretaris => .gedeputeerdeStaten
  | .griffier => .staten

/-- Art. 99 en 104 lid 1: de aanwijzing eindigt van rechtswege op de dag waarop de functie geen deel meer is van zijn werk. -/
@[artikel "99", artikel "104" 1]
def aanwijzingGeldt (aangewezen : Dag) (functieGeenDeelVanWerkVanaf : Option Dag) (dag : Dag) : Bool :=
  decide (aangewezen ≤ dag) && !functieGeenDeelVanWerkVanaf.any (fun einde => decide (einde ≤ dag))

/-- Art. 100 lid 1 en 104a lid 1: wie de functionaris bijstaat: de secretaris gedeputeerde staten en de commissaris, de griffier provinciale staten. -/
@[artikel "100" 1, artikel "104a" 1]
def staatBij : Gemeentewet.Ondersteuner → Orgaan → Bool
  | .secretaris, .gedeputeerdeStaten | .secretaris, .commissaris | .griffier, .staten => true
  | _, _ => false

/-- Elk orgaan heeft precies één ondersteuner. -/
theorem staatBij_precies (o : Orgaan) : staatBij .secretaris o = !staatBij .griffier o := by cases o <;> decide

/-- Art. 100 lid 1 en 104a lid 1: een commissie wordt bijgestaan door de functionaris van wie haar instelde. -/
@[artikel "100" 1, artikel "104a" 1]
def staatCommissieBij (f : Gemeentewet.Ondersteuner) (c : Commissie) : Bool := staatBij f c.insteller.orgaan

/-- Een statencommissie heeft de griffier, nooit de secretaris. -/
theorem staatCommissieBij_staten (i : Insteller) : staatCommissieBij .griffier .statencommissie = true ∧ staatCommissieBij .secretaris .statencommissie = false ∧
    staatCommissieBij .secretaris (.bestuurscommissie i) = (i == .gedeputeerdeStaten) := by cases i <;> decide

/-- Art. 100 lid 2 en 104a lid 2: wie de instructie vaststelt: het orgaan dat aanwijst. -/
@[artikel "100" 2, artikel "104a" 2]
def instructieDoor : Gemeentewet.Ondersteuner → Orgaan
  | .secretaris => .gedeputeerdeStaten
  | .griffier => .staten

/-- Art. 101 en 104b: bij welke vergadering de functionaris aanwezig is. -/
@[artikel "101", artikel "104b"]
def aanwezigBij : Gemeentewet.Ondersteuner → Orgaan
  | .secretaris => .gedeputeerdeStaten
  | .griffier => .staten

/-- Wie aanwijst, geeft ook de instructie en heeft de functionaris bij zijn vergadering, en wordt door hem bijgestaan. -/
theorem ondersteuner_eenOrgaan (f : Gemeentewet.Ondersteuner) : instructieDoor f = aanwijzer f ∧ aanwezigBij f = aanwijzer f ∧ staatBij f (aanwijzer f) = true := by cases f <;> decide

/-- Art. 104 lid 2 en 104e: wie over de arbeidsovereenkomst besluit: provinciale staten voor griffier en griffie, anders gedeputeerde staten (art. 158 lid 1 onder d). -/
@[artikel "104" 2, artikel "104e" 1, artikel "104e" 2]
def werkgeversbesluit : Gemeentewet.Personeel → Orgaan
  | .griffier => .staten
  | .griffiemedewerker => .staten
  | .overig => .gedeputeerdeStaten

/-- Gedeputeerde staten gaan nooit over de griffie, ook niet als een griffiemedewerker voor de rekenkamer gaat werken. -/
theorem werkgeversbesluit_griffie (p : Gemeentewet.Personeel) : werkgeversbesluit p = .gedeputeerdeStaten ↔ p = .overig := by cases p <;> decide

end Wetgeving.Provinciewet
