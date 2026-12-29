import Basis.Verwijzing

/-!
# Veteranenwet, art. 1: wie is veteraan?

Bron: BWBR0031401, toestand 2020-01-01.
<https://wetten.overheid.nl/BWBR0031401/2020-01-01>
-/

namespace Wetgeving.Veteranenwet

/-- In welke hoedanigheid iemand diende (art. 1 onder c). -/
@[artikel "1"]
inductive Hoedanigheid where
  /-- Militair, gewezen militair of gewezen dienstplichtige van de Nederlandse krijgsmacht. -/
  | krijgsmacht
  /-- Hetzelfde van het Koninklijk Nederlandsch Indisch Leger. -/
  | knil
  /-- Vaarplichtig koopvaardijpersoneel. -/
  | koopvaardij
  | burger
  deriving DecidableEq, Repr

/-- Wat iemand deed (art. 1 onder c). -/
@[artikel "1"]
inductive Inzet where
  | oorlogsomstandigheden
  /-- Een missie voor de internationale rechtsorde; `aangewezen`: bij regeling van de minister van Defensie. -/
  | missie (aangewezen : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 1 onder c: veteraan. -/
@[artikel "1"]
def veteraan (h : Hoedanigheid) (i : Inzet) : Bool := h != .burger && match i with
  | .oorlogsomstandigheden => true
  | .missie aangewezen => aangewezen
  | .geen => false

/-- **Een oud-dienstplichtige die nooit is uitgezonden, is geen veteraan**, en een missie telt alleen als de minister haar heeft aangewezen. Wie nog in dienst is, kan al veteraan zijn. -/
theorem veteraan_nietZonderInzet (h : Hoedanigheid) : veteraan h .geen = false ∧ veteraan h (.missie false) = false ∧ (veteraan h (.missie true) = true ↔ h ≠ .burger) ∧
    veteraan .koopvaardij .oorlogsomstandigheden = true := by cases h <;> decide

/-- Hoe iemand met een veteraan is verbonden (art. 1 onder e). -/
@[artikel "1"]
inductive Band where
  | echtgenoot | geregistreerdPartner | levensgezel
  /-- Bloed- of aanverwant in deze graad. -/
  | verwant (graad : Nat)
  | geen
  deriving DecidableEq, Repr

/-- Art. 1 onder e: een relatie van de veteraan; verwanten "in de eerste of tweede graad". -/
@[artikel "1"]
def Band.isRelatie : Band → Bool
  | .echtgenoot | .geregistreerdPartner | .levensgezel => true
  | .verwant g => g == 1 || g == 2
  | .geen => false

/-- Een kleinkind is een relatie, een neef niet. -/
theorem relatie_graad (g : Nat) : (Band.verwant g).isRelatie = true ↔ g = 1 ∨ g = 2 := by simp [Band.isRelatie]

end Wetgeving.Veteranenwet
