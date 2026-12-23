import Wetgeving.Rijk.WetEconomischeDelicten.H04.VoorlopigeMaatregelen

/-!
# Wet op de economische delicten, titel V: handelen in strijd met straffen en maatregelen

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 33–35. De delicten van art. 33 en 34
vallen onder art. 1 onder 5° en zijn dus altijd misdrijven.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Wat aan iemand is opgelegd. -/
@[artikel "33"]
inductive Oplegging where
  | bijkomendeStraf (s : Art7_BijkomendeStraf)
  | maatregel (m : Art8_Maatregel)
  /-- Een regeling volgens art. 10. -/
  | regeling
  | voorlopigeMaatregel (m : VoorlopigeMaatregel)
  deriving DecidableEq, Repr

/-- Art. 33: van de bijkomende straffen tellen alleen die van art. 7 onder a, c en f. -/
@[artikel "33"]
def art33_beschermd : Oplegging → Bool
  | .bijkomendeStraf (.ontzettingVanRecht _) | .bijkomendeStraf .stillegging
  | .bijkomendeStraf .ontzeggingVanVoordelen => true
  | .bijkomendeStraf _ => false
  | _ => true

/-- Art. 33: opzettelijk handelen in strijd met de oplegging, of haar ontduiken. -/
@[artikel "33"]
def art33_delict (o : Oplegging) (inStrijdOfOntduiking opzettelijk : Bool) : Bool :=
  art33_beschermd o && inStrijdOfOntduiking && opzettelijk

/-- Art. 34: opzettelijk vermogen onttrekken aan verhaal of tenuitvoerlegging van een straf of maatregel uit
deze wet, ook door middel van een ander. -/
@[artikel "34"]
def art34_delict (onttrokkenAanVerhaal opgelegdKrachtensDezeWet opzettelijk : Bool)
    (_doorMiddelVanAnder : Bool := false) : Bool :=
  onttrokkenAanVerhaal && opgelegdKrachtensDezeWet && opzettelijk

/-- Een verbeurdverklaring valt niet onder art. 33. Wie de voorwerpen wegmaakt, valt onder art. 34. -/
theorem art33_verbeurdverklaringNiet (s o : Bool) :
    art33_delict (.bijkomendeStraf .verbeurdverklaring) s o = false ∧ art34_delict true true true = true := by
  exact ⟨rfl, rfl⟩

/-- Art. 33 en 34 geven de straf van een "ander misdrijf": twee jaar of een boete van de vierde categorie, en
bij gewoonte vier jaar. -/
theorem art33_34_straf (o k : Bool) :
    art6_lid1 Art1_Categorie.onder5 o false k = ⟨.gevangenisstraf, 24, .vierde⟩ ∧
    art6_lid1 Art1_Categorie.onder5 o true k = ⟨.gevangenisstraf, 48, .vijfde⟩ := by
  cases o <;> cases k <;> decide

/-! ## Art. 35: nietigheid -/

/-- Art. 35 lid 3: de band van de wederpartij met degene aan wie de straf of maatregel is opgelegd. -/
@[artikel "35" 3]
inductive Art35_Relatie where
  | echtgenootOfPartner
  | bloedOfAanverwant (graad : Nat)
  | inDienst
  | geen
  deriving DecidableEq, Repr

/-- Art. 35 lid 3: wie wordt vermoed ernstige redenen te hebben gehad om de oplegging te vermoeden. -/
@[artikel "35" 3]
def Art35_Relatie.vermoeden : Art35_Relatie → Bool
  | .echtgenootOfPartner | .inDienst => true
  | .bloedOfAanverwant g => decide (g ≤ 3)
  | .geen => false

/-- De wederpartij bij een rechtshandeling die in strijd is met art. 33 of 34. -/
structure Wederpartij where
  relatie : Art35_Relatie := .geen
  /-- Kende de oplegging. -/
  wist : Bool := false
  /-- Bewezen: had ernstige reden de oplegging te vermoeden. -/
  ernstigeRedenBewezen : Bool := false
  /-- Lid 3: tegenbewijs geleverd. -/
  tegenbewijs : Bool := false
  deriving DecidableEq, Repr

/-- Art. 35 leden 1–3: is de rechtshandeling nietig, en kan dat tegen deze wederpartij worden ingeroepen? -/
@[artikel "35"]
def art35_nietigTegenover (inStrijdMetArt33Of34 : Bool) (w : Wederpartij) : Bool :=
  inStrijdMetArt33Of34 && (w.wist || w.ernstigeRedenBewezen || (w.relatie.vermoeden && !w.tegenbewijs))

/-- Een onwetende derde is beschermd; een neef (vierde graad) ook, een broer (tweede graad) niet zonder
tegenbewijs. -/
example : art35_nietigTegenover true {} = false ∧
    art35_nietigTegenover true { relatie := .bloedOfAanverwant 4 } = false ∧
    art35_nietigTegenover true { relatie := .bloedOfAanverwant 2 } = true ∧
    art35_nietigTegenover true { relatie := .bloedOfAanverwant 2, tegenbewijs := true } = false := by decide

end Wetgeving.WetEconomischeDelicten
