import Wetgeving.Rijk.RijkswetNederlanderschap.H01.Begrippen

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 6: vaststelling van het Nederlanderschap

Bron: zie `H01/Begrippen.lean`.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-- De rechters die de wet noemt. -/
@[artikel "17", artikel "22a"]
inductive Rechter where
  | rechtbankDenHaag
  | gerechtEersteAanleg
  | gemeenschappelijkHof
  | afdelingBestuursrechtspraak
  | hogeRaad
  deriving DecidableEq, Repr

/-- Woont iemand in Aruba, Curaçao, Sint Maarten of een openbaar lichaam? -/
def Plaats.caribisch : Plaats → Bool
  | .aruba | .curacao | .sintMaarten | .openbaarLichaam => true
  | _ => false

/-- Art. 17 lid 1: bij wie het verzoek tot vaststelling hoort. Wie buiten het Koninkrijk woont, gaat naar Den Haag. -/
@[artikel "17" 1]
def art17_lid1_rechter (woonplaats : Plaats) : Rechter :=
  if woonplaats.caribisch then .gemeenschappelijkHof else .rechtbankDenHaag

/-- Art. 17 lid 1: er is een onmiddellijk belang en geen zaak bij een rechter of in administratief beroep aanhangig. -/
@[artikel "17" 1]
def art17_lid1_ontvankelijk (onmiddellijkBelang zaakAanhangig : Bool) : Bool := onmiddellijkBelang && !zaakAanhangig

/-- Art. 18 lid 3: tegen de beschikking staat alleen cassatie open. -/
@[artikel "18" 3]
def art18_lid3_rechtsmiddel : Rechter := .hogeRaad

/-- Art. 19: een onherroepelijke beschikking bindt elk uitvoerend orgaan; anders geldt diens eigen oordeel. -/
@[artikel "19"]
def art19_nederlander (onherroepelijkeBeschikking : Option Bool) (eigenOordeel : Bool) : Bool :=
  onherroepelijkeBeschikking.getD eigenOordeel

/-- Wat een instantie bij twijfel over het Nederlanderschap doet. -/
@[artikel "20"]
inductive Adviesregel where
  | magVragen
  /-- De zaak aanhouden en advies vragen. -/
  | moetVragen
  deriving DecidableEq, Repr

/-- Art. 20 lid 1 en 2: de rechter mag de Minister om advies vragen, een instantie in administratief beroep moet dat. -/
@[artikel "20" 1, artikel "20" 2]
def art20_advies (administratiefBeroep : Bool) : Adviesregel := if administratiefBeroep then .moetVragen else .magVragen

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Wie in de Cariben woont, vraagt het daar; de rest van de wereld in Den Haag.** Daarna is er voor iedereen maar één stap: cassatie. -/
theorem art17_waar (p : Plaats) : (art17_lid1_rechter p = .gemeenschappelijkHof ↔ p = .aruba ∨ p = .curacao ∨ p = .sintMaarten ∨ p = .openbaarLichaam) ∧
    (art17_lid1_rechter p = .rechtbankDenHaag ↔ p = .europeesNederland ∨ p = .europeseUnie ∨ p = .elders) ∧ art18_lid3_rechtsmiddel = .hogeRaad := by cases p <;> decide

/-- Zonder eigen belang, of zolang er al een zaak loopt, is er geen verzoek mogelijk. -/
theorem art17_elkeEis (b z : Bool) : art17_lid1_ontvankelijk b z = true ↔ b = true ∧ z = false := by cases b <;> cases z <;> decide

/-- **Na de uitspraak doet de mening van de ambtenaar er niet meer toe.** Zonder uitspraak geldt zijn eigen oordeel. -/
theorem art19_bindt (u e : Bool) : art19_nederlander (some u) e = u ∧ art19_nederlander none e = e := ⟨rfl, rfl⟩

/-- Alleen in administratief beroep is advies van de minister verplicht; een rechter kiest zelf. -/
theorem art20_verplicht (a : Bool) : art20_advies a = .moetVragen ↔ a = true := by cases a <;> decide

end Wetgeving.RijkswetNederlanderschap
