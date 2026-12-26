import Basis.Tijd
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Wet gemeenschappelijke regelingen: wat in de regeling moet staan (art. 9, 10, 11a, 13 lid 3, 16–19 en 30 lid 2)

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

De eisen staan verspreid over de wet, en hangen af van de vorm en van wie de regeling trof. Hier staan zij bij elkaar, zodat een regeling eraan kan worden getoetst.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- Een onderwerp waarover een regeling iets kan moeten bepalen. -/
@[artikel "9" 1, artikel "9" 2, artikel "10" 1, artikel "10" 2, artikel "10" 3, artikel "10" 5, artikel "10" 7, artikel "11a", artikel "13" 3, artikel "16" 1, artikel "16" 2, artikel "16" 3,
  artikel "16" 4, artikel "17" 1, artikel "17" 3, artikel "30" 2, artikel "43" 2, artikel "50b" 2, artikel "54" 2, artikel "63" 2, artikel "76" 2, artikel "86" 2, artikel "130" 2]
inductive Onderdeel where
  /-- Art. 9 lid 1. -/
  | wijziging | opheffing | toetreding | voorwaardenUittreding | gevolgenUittreding
  /-- Art. 9 lid 2: vereffening van het vermogen na ontbinding. -/
  | vereffening
  /-- Art. 10 lid 1: waarvoor de regeling is getroffen. -/
  | belang
  /-- Art. 10 lid 2: de overgedragen bevoegdheden. -/
  | overdracht
  /-- Art. 10 lid 3: inrichting en samenstelling van het bestuur. -/
  | samenstelling
  /-- Art. 10 lid 3: de plaats van vestiging. -/
  | vestiging
  /-- Art. 10 lid 5: over welke besluiten de raden een zienswijze geven, en hoe. -/
  | zienswijzen
  /-- Art. 10 lid 7: hoe ingezetenen en belanghebbenden meedoen. -/
  | participatie
  /-- Art. 11a. -/
  | evaluatie
  /-- Art. 13 lid 3: hoeveel leden elke raad aanwijst. -/
  | aantalLeden
  /-- Art. 16 lid 1. -/
  | verantwoordingLid
  /-- Art. 16 lid 2. -/
  | inlichtingenLid
  /-- Art. 16 lid 3: inlichtingen en verantwoording aan een raad zonder eigen lid. -/
  | raadZonderLid
  /-- Art. 16 lid 4: ontslag van een lid dat het vertrouwen kwijt is. -/
  | ontslagLid
  /-- Art. 17 lid 1: inlichtingen van het bestuur op vragen van raadsleden. -/
  | gevraagdeInlichtingen
  /-- Art. 17 lid 3: hoe het bestuur de raden uit zichzelf inlicht. -/
  | actieveInlichtingen
  /-- Art. 30 lid 2: de verhouding tussen de overgedragen bevoegdheden en die van de deelnemers. -/
  | verhouding
  deriving DecidableEq, Repr

/-- Alle onderdelen, in de volgorde van de wet. -/
def Onderdeel.alle : List Onderdeel :=
  [.wijziging, .opheffing, .toetreding, .voorwaardenUittreding, .gevolgenUittreding, .vereffening, .belang, .overdracht, .samenstelling, .vestiging, .zienswijzen, .participatie, .evaluatie,
    .aantalLeden, .verantwoordingLid, .inlichtingenLid, .raadZonderLid, .ontslagLid, .gevraagdeInlichtingen, .actieveInlichtingen, .verhouding]

/-- Artikel en lid van hoofdstuk I. -/
def Onderdeel.vindplaats : Onderdeel → String × Nat
  | .wijziging | .opheffing | .toetreding | .voorwaardenUittreding | .gevolgenUittreding => ("9", 1)
  | .vereffening => ("9", 2)
  | .belang => ("10", 1)
  | .overdracht => ("10", 2)
  | .samenstelling | .vestiging => ("10", 3)
  | .zienswijzen => ("10", 5)
  | .participatie => ("10", 7)
  | .evaluatie => ("11a", 1)
  | .aantalLeden => ("13", 3)
  | .verantwoordingLid => ("16", 1)
  | .inlichtingenLid => ("16", 2)
  | .raadZonderLid => ("16", 3)
  | .ontslagLid => ("16", 4)
  | .gevraagdeInlichtingen => ("17", 1)
  | .actieveInlichtingen => ("17", 3)
  | .verhouding => ("30", 2)

/-- Waar de eisen van afhangen. -/
structure Inhoudsfeiten where
  vorm : Vorm
  getroffen : Getroffen
  /-- Er worden bevoegdheden overgedragen (art. 30 lid 1). -/
  draagtOver : Bool := true
  /-- Een deelnemende raad of college wijst geen lid aan (art. 13 lid 5 onder a). -/
  nietElkeGemeenteLid : Bool := false
  deriving DecidableEq, Repr

/-- Wat de regeling moet bevatten. Art. 9 lid 1, 10 lid 1 en 11a gelden voor elke regeling. Art. 16 geldt bij colleges en burgemeesters via art. 18 en 19: het ontslag en de raad zonder lid vallen
weg als alleen burgemeesters de regeling troffen (art. 19 lid 2), en zij wijzen ook geen aantallen leden aan (art. 13 lid 7). Art. 10 lid 3 noemt bij de samenstelling de bedrijfsvoeringsorganisatie
niet, bij de vestigingsplaats wel. -/
@[artikel "9" 1, artikel "9" 2, artikel "10" 1, artikel "10" 2, artikel "10" 3, artikel "10" 5, artikel "10" 7, artikel "11a", artikel "13" 3, artikel "16" 1, artikel "16" 2, artikel "16" 3,
  artikel "16" 4, artikel "17" 1, artikel "17" 3, artikel "18", artikel "19" 1, artikel "19" 2, artikel "19" 3, artikel "30" 2, artikel "43" 2, artikel "50b" 2, artikel "54" 2, artikel "63" 2,
  artikel "76" 2, artikel "86" 2, artikel "130" 2]
def Onderdeel.verplicht (f : Inhoudsfeiten) : Onderdeel → Bool
  | .wijziging | .opheffing | .toetreding | .voorwaardenUittreding | .gevolgenUittreding | .belang | .evaluatie => true
  | .vereffening => f.vorm.rechtspersoon
  | .overdracht | .vestiging | .zienswijzen | .participatie | .verantwoordingLid | .inlichtingenLid | .gevraagdeInlichtingen | .actieveInlichtingen => f.vorm.eigenBestuur
  | .samenstelling => f.vorm == .openbaarLichaam || f.vorm == .gemeenschappelijkOrgaan
  | .aantalLeden | .ontslagLid => f.vorm.eigenBestuur && f.getroffen != .alleenBurgemeesters
  | .raadZonderLid => f.vorm.eigenBestuur && f.getroffen != .alleenBurgemeesters && f.nietElkeGemeenteLid
  | .verhouding => f.draagtOver

/-- Wat er nog ontbreekt in een regeling die deze onderdelen regelt. -/
@[artikel "9" 1, artikel "10" 1, artikel "11a"]
def ontbreekt (f : Inhoudsfeiten) (geregeld : List Onderdeel) : List Onderdeel := Onderdeel.alle.filter fun o => o.verplicht f && !geregeld.contains o

/-- Een regeling is compleet als elk verplicht onderdeel erin staat. -/
theorem ontbreekt_niets (f : Inhoudsfeiten) (l : List Onderdeel) : ontbreekt f l = [] ↔ ∀ o, o.verplicht f = true → o ∈ l := by
  have ha : ∀ o : Onderdeel, o ∈ Onderdeel.alle := by intro o; cases o <;> decide
  simp only [ontbreekt, List.filter_eq_nil_iff, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, not_and, Decidable.not_not]
  exact ⟨fun h o => h o (ha o), fun h o _ => h o⟩

/-- **Ook een regeling zonder eigen bestuur moet zeven dingen regelen**, waaronder hoe je eruit komt en hoe zij wordt geëvalueerd. -/
theorem inhoud_kern (g : Getroffen) (n : Bool) : ontbreekt ⟨.geen, g, false, n⟩ [] = [.wijziging, .opheffing, .toetreding, .voorwaardenUittreding, .gevolgenUittreding, .belang, .evaluatie] ∧
    ontbreekt ⟨.centrum, g, false, n⟩ [] = ontbreekt ⟨.geen, g, false, n⟩ [] := by cases g <;> cases n <;> decide

/-- **Een openbaar lichaam waarin elke raad een lid heeft, moet alles regelen behalve de raad zonder lid.** Doet een raad zonder lid mee, dan ook dat. -/
theorem inhoud_openbaarLichaam : ontbreekt ⟨.openbaarLichaam, .medeRaden, true, false⟩ (Onderdeel.alle.erase .raadZonderLid) = [] ∧
    ontbreekt ⟨.openbaarLichaam, .medeRaden, true, true⟩ (Onderdeel.alle.erase .raadZonderLid) = [.raadZonderLid] ∧
    ∀ o ∈ Onderdeel.alle, o ≠ .raadZonderLid → ontbreekt ⟨.openbaarLichaam, .medeRaden, true, false⟩ (Onderdeel.alle.erase o) = [o] := by decide

/-- Wat bij de andere vormen vervalt: een gemeenschappelijk orgaan heeft geen vermogen om te vereffenen, en van de bedrijfsvoeringsorganisatie vraagt de wet geen bepaling over haar bestuur. -/
theorem inhoud_andereVormen : Onderdeel.alle.filter (fun o => o.verplicht ⟨.openbaarLichaam, .alleenColleges, true, true⟩ && !o.verplicht ⟨.gemeenschappelijkOrgaan, .alleenColleges, true, true⟩) = [.vereffening] ∧
    Onderdeel.alle.filter (fun o => o.verplicht ⟨.openbaarLichaam, .alleenColleges, true, true⟩ && !o.verplicht ⟨.bedrijfsvoeringsorganisatie, .alleenColleges, true, true⟩) = [.samenstelling] := by decide

/-- **Als alleen burgemeesters de regeling troffen, kan niemand een lid ontslaan.** Zij leggen wel verantwoording af aan hun raad (art. 19 lid 2). -/
theorem inhoud_burgemeesters : Onderdeel.alle.filter (fun o => o.verplicht ⟨.openbaarLichaam, .alleenColleges, true, true⟩ && !o.verplicht ⟨.openbaarLichaam, .alleenBurgemeesters, true, true⟩) =
    [.aantalLeden, .raadZonderLid, .ontslagLid] ∧ Onderdeel.verantwoordingLid.verplicht ⟨.openbaarLichaam, .alleenBurgemeesters, true, false⟩ = true := by decide

/-- Zonder overdracht hoeft ook de verhouding tot de bevoegdheden van de deelnemers niet te worden geregeld. -/
theorem inhoud_verhouding (v : Vorm) (g : Getroffen) (d n : Bool) : Onderdeel.verhouding.verplicht ⟨v, g, d, n⟩ = d := rfl

/-- De vindplaatsen staan in de volgorde van de wet: na art. 9 komt art. 10, en zo verder. -/
theorem vindplaatsen : (Onderdeel.alle.map (·.vindplaats)).eraseDups = [("9", 1), ("9", 2), ("10", 1), ("10", 2), ("10", 3), ("10", 5), ("10", 7), ("11a", 1), ("13", 3), ("16", 1), ("16", 2), ("16", 3),
    ("16", 4), ("17", 1), ("17", 3), ("30", 2)] := by decide

/-! ## Na de ontbinding (art. 9 lid 3) -/

/-- Art. 9 lid 3: bestaat het lichaam op dag `d` nog? Na ontbinding alleen voor zover dat voor de vereffening nodig is. `vereffendOp`: de dag waarop het vermogen is vereffend. -/
@[artikel "9" 3]
def bestaatNog (v : Vorm) (ontbondenOp vereffendOp : Option Dag) (d : Dag) : Bool :=
  !ontbondenOp.any (fun o => decide (o ≤ d)) || (v.rechtspersoon && !vereffendOp.any fun o => decide (o ≤ d))

/-- **Een ontbonden openbaar lichaam blijft bestaan tot zijn schulden zijn betaald**; een gemeenschappelijk orgaan is meteen weg. -/
theorem bestaatNog_vereffening (o d : Nat) (h : o ≤ d) : bestaatNog .openbaarLichaam (some o) none d = true ∧ bestaatNog .bedrijfsvoeringsorganisatie (some o) none d = true ∧
    bestaatNog .openbaarLichaam (some o) (some d) d = false ∧ bestaatNog .gemeenschappelijkOrgaan (some o) none d = false ∧ bestaatNog .gemeenschappelijkOrgaan none none d = true ∧
    bestaatNog .gemeenschappelijkOrgaan (some (d + 1)) none d = true := by simp [bestaatNog, Vorm.rechtspersoon, h]

end Wetgeving.WetGemeenschappelijkeRegelingen
