import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard.H01.Ontheffing

/-!
# Verordening Winkeltijden Nissewaard 2021, art. 6–8: toezicht, overgangsrecht en slot
-/

namespace Wetgeving.WinkeltijdenNissewaard

/-! ## Art. 6: toezicht -/

/-- Art. 6: met het toezicht op de naleving van het bepaalde bij of krachtens de verordening
zijn belast de door burgemeester en wethouders aangewezen toezichthouders. Het
aanwijzingsbesluit is invoer. -/
@[artikel "6"]
def art6_toezichthouder {Persoon : Type} (aangewezenDoorCollege : Persoon → Bool) (p : Persoon) :
    Bool :=
  aangewezenDoorCollege p

/-- Art. 6: het orgaan dat toezichthouders aanwijst. -/
@[artikel "6"]
def art6_aanwijzendOrgaan : Gemeentewet.Orgaan := art1_college

/-! ## Art. 7: overgangsrecht -/

/-- De verordening waarop een ontheffing of aanvraag berust. -/
inductive Grondslag where
  /-- De Verordening winkeltijden Nissewaard (2015), van 2 januari 2015. -/
  | verordening2015
  /-- Deze verordening. -/
  | verordening2021
  deriving DecidableEq, Repr

/-- Art. 7 lid 1: een ontheffing krachtens de verordening van 2015 "geldt als ontheffing,
verleend krachtens deze verordening". Dus voor art. 5 en art. 6 telt elke ontheffing als een
ontheffing op grond van 2021. -/
@[artikel "7" 1]
def art7_lid1_geldtAls : Grondslag → Grondslag
  | _ => .verordening2021

/-- Art. 7 lid 2: het college kan een oude ontheffing ambtshalve vervangen door een nieuwe, en
daarbij de beperkingen en voorschriften wijzigen. Alleen een ontheffing van 2015 komt daarvoor
in aanmerking. -/
@[artikel "7" 2]
def art7_lid2_vervangbaar (g : Grondslag) : Bool := g == .verordening2015

/-- Art. 7 lid 3: een aanvraag die onder de oude verordening is ingediend en waarop bij
inwerkingtreding nog niet is beschikt, wordt afgehandeld volgens deze verordening. `beschikt`
is de dag van de beschikking, `none` als die er nog niet is. -/
@[artikel "7" 3]
def art7_lid3_toepasselijk (inwerkingtreding ingediend : Dag) (beschikt : Option Dag) :
    Grondslag :=
  if inwerkingtreding ≤ ingediend then .verordening2021
  else match beschikt with
    | some d => if d < inwerkingtreding then .verordening2015 else .verordening2021
    | none => .verordening2021

/-- Art. 7 lid 3: alleen een aanvraag waarop vóór de inwerkingtreding is beschikt, valt nog
onder de oude verordening. -/
theorem art7_lid3_oud_alleenBijBeschikking (iwt ingediend : Dag) (beschikt : Option Dag)
    (h : art7_lid3_toepasselijk iwt ingediend beschikt = .verordening2015) :
    ∃ d, beschikt = some d ∧ d < iwt := by
  unfold art7_lid3_toepasselijk at h
  split at h
  · cases h
  · split at h
    · rename_i d
      split at h
      · exact ⟨d, rfl, by assumption⟩
      · cases h
    · cases h

/-! ## Art. 8: inwerkingtreding, intrekking en citeertitel -/

/-- Art. 8 lid 1: in werking op de dag na bekendmaking. -/
@[artikel "8" 1]
def art8_lid1_inwerkingtreding (bekendmaking : Dag) : Dag := bekendmaking + 1

/-- Art. 8 lid 1: de verordening van 2 januari 2015 is ingetrokken vanaf de inwerkingtreding. -/
@[artikel "8" 1]
def art8_lid1_verordening2015Geldt (bekendmaking dag : Dag) : Bool :=
  decide (dag < art8_lid1_inwerkingtreding bekendmaking)

/-- Art. 8 lid 1: op elke dag geldt precies één van beide verordeningen. -/
@[artikel "8" 1]
def art8_geldend (bekendmaking dag : Dag) : Grondslag :=
  if art8_lid1_verordening2015Geldt bekendmaking dag then .verordening2015 else .verordening2021

/-- Art. 8 lid 2: de citeertitel. De officiële titel schrijft "Winkeltijden" met een hoofdletter. -/
@[artikel "8" 2]
def art8_lid2_citeertitel : String := "Verordening winkeltijden Nissewaard 2021"

/-- Volgens de CVDR in werking op 24 april 2021, dus bekendgemaakt op 23 april 2021. Met
dagnummers vanaf 1 januari 2000 (zoals de APV-kalender) is 23 april 2021 dag 7783. -/
example : art8_lid1_inwerkingtreding 7783 = 7784 := rfl

end Wetgeving.WinkeltijdenNissewaard
