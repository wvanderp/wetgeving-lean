import Wetgeving.Rijk.Bekendmakingswet.H01.Beschikbaarheid
import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Goedkeuring
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Vernietiging

/-!
# Gemeentewet, hoofdstuk V: de commissies (art. 82–85)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-- De drie soorten commissies, met het orgaan dat ze instelt. -/
@[artikel "82" 1, artikel "83" 1, artikel "84" 1]
inductive Commissie where
  /-- Art. 82: bereidt besluiten van de raad voor en overlegt met college of burgemeester. Alleen de raad stelt haar in. -/
  | raadscommissie
  /-- Art. 83: oefent overgedragen bevoegdheden uit. -/
  | bestuurscommissie (door : Orgaan)
  /-- Art. 84. -/
  | andere (door : Orgaan)
  deriving DecidableEq, Repr

/-- Art. 82 lid 1, 83 lid 1 en 84 lid 1: het orgaan dat de commissie instelde. -/
@[artikel "82" 1, artikel "83" 1, artikel "84" 1]
def Commissie.insteller : Commissie → Orgaan
  | .raadscommissie => .raad
  | .bestuurscommissie o | .andere o => o

/-- Wie iemand is, voor het lidmaatschap van een commissie. -/
inductive Commissielid where
  | burgemeester | wethouder | raadslid | burger
  deriving DecidableEq, Repr

/-- Art. 82 lid 2, 83 lid 2 en 84 lid 2: mag deze persoon lid zijn? De burgemeester en wethouders niet van een commissie van de raad,
raadsleden niet van een commissie van college of burgemeester. -/
@[artikel "82" 2, artikel "83" 2, artikel "84" 2]
def Commissie.magLidZijn (c : Commissie) : Commissielid → Bool
  | .burgemeester | .wethouder => c.insteller != .raad
  | .raadslid => c.insteller == .raad
  | .burger => true

/-- Raadsleden en bestuurders zitten dus nooit samen in een commissie. -/
theorem Commissie.dualisme (c : Commissie) (l : Commissielid) (h : l = .burgemeester ∨ l = .wethouder) :
    c.magLidZijn .raadslid = !c.magLidZijn l := by
  rcases h with rfl | rfl <;> simp [magLidZijn, bne]

/-- Een raadscommissie (art. 82 lid 3 en 4). -/
@[artikel "82" 3, artikel "82" 4]
structure Raadscommissie where
  /-- Per lid: is het raadslid? De eerste is de voorzitter. -/
  leden : List Commissielid
  /-- Lid 3: de groeperingen in de raad zijn evenwichtig vertegenwoordigd. Dat geldt alleen voor de leden die raadslid zijn. -/
  evenwichtig : Bool
  deriving DecidableEq, Repr

@[inherit_doc Raadscommissie, artikel "82" 2, artikel "82" 3, artikel "82" 4]
def Raadscommissie.inOrde (r : Raadscommissie) : Bool :=
  r.leden.head? == some .raadslid && r.leden.all Commissie.raadscommissie.magLidZijn && r.evenwichtig

/-- Burgers mogen in een raadscommissie zitten, maar haar niet voorzitten. -/
example : ({ leden := [.raadslid, .burger], evenwichtig := true } : Raadscommissie).inOrde = true ∧
    ({ leden := [.burger, .raadslid], evenwichtig := true } : Raadscommissie).inOrde = false := by decide

/-- Art. 82 lid 1 en 83 lid 1: inzage in geheime stukken van de commissie kan alleen worden geweigerd voor zover zij in strijd is met
het openbaar belang. -/
@[artikel "82" 1, artikel "83" 1]
def commissieInzageGeweigerd (strijdMetOpenbaarBelang : Bool) : Bool := strijdMetOpenbaarBelang

/-- De regels over raadsvergaderingen die ook voor commissies kunnen gelden. -/
@[artikel "82" 5, artikel "83" 4, artikel "84" 3]
inductive Vergaderregel where
  /-- Art. 19 lid 1. -/
  | schriftelijkeOproeping
  /-- Art. 19 lid 2. -/
  | openbareKennisgeving
  /-- Art. 21. -/
  | toegangCollege
  /-- Art. 22. -/
  | onschendbaarheid
  /-- Art. 23 lid 1–3. -/
  | openbaarTenzijBesloten
  /-- Art. 23 lid 4 en 5: geheimhouding en apart verslag. -/
  | geheimhoudingBesloten
  /-- Art. 23 lid 6. -/
  | besluitenlijst
  /-- Art. 24. -/
  | nooitBesloten
  deriving DecidableEq, Repr

/-- Art. 82 lid 5, 83 lid 4 en 5 en 84 lid 3: geldt de regel van rechtswege? Bij een commissie van college of burgemeester regelt dat
orgaan zelf de openbaarheid. -/
@[artikel "82" 5, artikel "83" 4, artikel "83" 5, artikel "84" 3]
def Commissie.regelGeldt (c : Commissie) (r : Vergaderregel) : Bool :=
  match c with
  | .raadscommissie => r != .nooitBesloten
  | .bestuurscommissie .raad =>
      r ∈ [.openbareKennisgeving, .onschendbaarheid, .openbaarTenzijBesloten, .geheimhoudingBesloten]
  | .andere .raad => r == .geheimhoudingBesloten
  | _ => false

/-- Voor commissies gelden de regels van art. 24 niet: over de begroting mag een raadscommissie dus wel besloten vergaderen. -/
theorem Commissie.art24_nooit (c : Commissie) : c.regelGeldt .nooitBesloten = false := by
  rcases c with _ | o | o <;> first | rfl | (cases o <;> decide)

/-- Een raadslid is in een "andere" commissie van de raad niet onschendbaar, in de overige commissies van de raad wel. -/
theorem Commissie.onschendbaarheid : (Commissie.andere .raad).regelGeldt .onschendbaarheid = false ∧
    Commissie.raadscommissie.regelGeldt .onschendbaarheid = true ∧
    (Commissie.bestuurscommissie .raad).regelGeldt .onschendbaarheid = true := by decide

/-- Art. 83 lid 3 en 84 lid 4: moet het instellingsbesluit worden bekendgemaakt als een verordening? Voor een raadscommissie staat dat er
niet. -/
@[artikel "83" 3, artikel "84" 4]
def Commissie.bekendmakingInstelling : Commissie → Bool
  | .raadscommissie => false
  | _ => true

/-- Art. 83 lid 3 en 84 lid 4 met art. 19 Bekendmakingswet: is het instellingsbesluit raadpleegbaar zoals het moet? -/
@[artikel "83" 3, artikel "84" 4]
def Commissie.instellingRaadpleegbaar (c : Commissie) (b : Bekendmakingswet.Beschikbaarstelling) : Bool := !c.bekendmakingInstelling || b.voldoet

/-- **Welke raadscommissies er zijn, hoeft de gemeente niet in de landelijke regelingenbank te zetten; welke bestuurscommissies wel.** Die laatste kunnen
besluiten nemen. -/
theorem Commissie.raadpleegbaar (o : Orgaan) (b : Bekendmakingswet.Beschikbaarstelling) : Commissie.raadscommissie.instellingRaadpleegbaar b = true ∧
    (Commissie.bestuurscommissie o).instellingRaadpleegbaar b = b.voldoet ∧ (Commissie.andere o).instellingRaadpleegbaar b = b.voldoet := by
  simp [instellingRaadpleegbaar, bekendmakingInstelling]

/-! ## Art. 85: toezicht op bestuurscommissies -/

/-- Een ingreep in een beslissing van een bestuurscommissie (art. 85 lid 2). -/
@[artikel "85" 2]
inductive Commissietoezicht where
  | vernietigen | schorsen
  deriving DecidableEq, Repr

/-- Art. 85 lid 2: wie dat mag bij een commissie van `insteller`. Alleen de raad kan het schorsen overdragen, en alleen aan het college. -/
@[artikel "85" 2]
def art85_lid2_bevoegd (insteller door : Orgaan) (raadDroegSchorsingOver : Bool) (t : Commissietoezicht) : Bool :=
  door == insteller || (t == .schorsen && insteller == .raad && door == .college && raadDroegSchorsingOver)

/-- Art. 85 lid 2: vernietiging op deze grond en dag. De regels van de Awb gelden ook voor beslissingen die geen besluit zijn. -/
@[artikel "85" 2]
def art85_lid2_vernietigbaar (opRechtsgevolgGericht : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) : Bool :=
  opRechtsgevolgGericht && b.kan g dag

/-- Art. 85 lid 3: goedkeuring onthouden kan alleen wegens strijd met het recht of het algemeen belang. Dat laatste is een wettelijke
grond in de zin van art. 10:27 Awb. -/
@[artikel "85" 3]
def art85_lid3_onthouding (strijdMetRecht algemeenBelang : Bool) : Bool :=
  Awb.Onthouding.toegestaan { strijdMetRecht, wettelijkeGrond := algemeenBelang }

/-- Art. 85 lid 1 en 3: over een bestuurscommissie moet de verantwoording worden geregeld; ander toezicht alleen als aard en omvang van
de bevoegdheden dat vragen. -/
@[artikel "85" 1, artikel "85" 3]
def art85_volledigGeregeld (verantwoording overigToezicht aardEnOmvangVragenToezicht : Bool) : Bool :=
  verantwoording && (!aardEnOmvangVragenToezicht || overigToezicht)

end Wetgeving.Gemeentewet
