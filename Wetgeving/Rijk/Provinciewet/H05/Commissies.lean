import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.Provinciewet.H02.Vergadering

/-!
# Provinciewet, hoofdstuk V: de commissies (art. 80–83)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Anders dan de burgemeester kan de commissaris van de Koning geen commissie instellen.
-/

namespace Wetgeving.Provinciewet

/-- Wie een bestuurscommissie of andere commissie kan instellen (art. 81 lid 1 en 82 lid 1). -/
@[artikel "81" 1, artikel "82" 1]
inductive Insteller where
  | staten | gedeputeerdeStaten
  deriving DecidableEq, Repr

/-- De insteller als orgaan van art. 6. -/
@[artikel "81" 1, artikel "82" 1]
def Insteller.orgaan : Insteller → Orgaan
  | .staten => .staten
  | .gedeputeerdeStaten => .gedeputeerdeStaten

/-- **De commissaris stelt geen commissies in**, terwijl de burgemeester dat volgens art. 83 en 84 Gemeentewet wel kan. -/
theorem Insteller.nooitCommissaris (i : Insteller) : i.orgaan ≠ .commissaris ∧ (Gemeentewet.Commissie.bestuurscommissie .burgemeester).insteller = .burgemeester := by cases i <;> decide

/-- De drie soorten commissies. -/
@[artikel "80" 1, artikel "81" 1, artikel "82" 1]
inductive Commissie where
  /-- Art. 80: bereidt besluiten van provinciale staten voor en overlegt met gedeputeerde staten of de commissaris. -/
  | statencommissie
  /-- Art. 81: oefent overgedragen bevoegdheden uit. -/
  | bestuurscommissie (door : Insteller)
  /-- Art. 82. -/
  | andere (door : Insteller)
  deriving DecidableEq, Repr

/-- Art. 80 lid 1, 81 lid 1 en 82 lid 1: wie de commissie instelde. -/
@[artikel "80" 1, artikel "81" 1, artikel "82" 1]
def Commissie.insteller : Commissie → Insteller
  | .statencommissie => .staten
  | .bestuurscommissie i | .andere i => i

/-- Wie iemand is, voor het lidmaatschap van een commissie. -/
inductive Commissielid where
  | commissaris | gedeputeerde | statenlid | burger
  deriving DecidableEq, Repr

/-- Art. 80 lid 2, 81 lid 2 en 82 lid 2: mag deze persoon lid zijn? Commissaris en gedeputeerden niet van een commissie van provinciale staten, statenleden niet van een commissie van gedeputeerde staten. -/
@[artikel "80" 2, artikel "81" 2, artikel "82" 2]
def Commissie.magLidZijn (c : Commissie) (l : Commissielid) : Bool :=
  match c.insteller, l with
  | _, .burger => true
  | .staten, .statenlid => true
  | .staten, _ => false
  | .gedeputeerdeStaten, .statenlid => false
  | .gedeputeerdeStaten, _ => true

/-- **Statenleden en bestuurders zitten nooit samen in een commissie.** Een burger kan overal lid zijn. -/
theorem Commissie.dualisme (c : Commissie) : c.magLidZijn .statenlid = !c.magLidZijn .gedeputeerde ∧ c.magLidZijn .commissaris = c.magLidZijn .gedeputeerde ∧
    c.magLidZijn .statenlid = (c.insteller == .staten) ∧ c.magLidZijn .burger = true := by
  rcases c with _ | i | i <;> first | decide | (cases i <;> decide)

/-- Een statencommissie (art. 80 lid 3 en 4). -/
@[artikel "80" 3, artikel "80" 4]
structure Statencommissie where
  /-- De leden; de eerste is de voorzitter. -/
  leden : List Commissielid
  /-- Lid 3: de statenleden vertegenwoordigen de groeperingen evenwichtig. -/
  evenwichtig : Bool
  deriving DecidableEq, Repr

/-- Art. 80 lid 2–4: een statenlid is voorzitter, niemand is commissaris of gedeputeerde, en de samenstelling is evenwichtig. -/
@[artikel "80" 2, artikel "80" 3, artikel "80" 4]
def Statencommissie.inOrde (s : Statencommissie) : Bool := s.leden.head? == some .statenlid && s.leden.all Commissie.statencommissie.magLidZijn && s.evenwichtig

/-- Een burger kan in een statencommissie zitten, maar haar niet voorzitten. -/
theorem Statencommissie.voorbeelden (e : Bool) : (Statencommissie.mk [.statenlid, .burger] e).inOrde = e ∧ (Statencommissie.mk [.burger, .statenlid] true).inOrde = false ∧
    (Statencommissie.mk [.statenlid, .gedeputeerde] true).inOrde = false ∧ (Statencommissie.mk [] true).inOrde = false := by cases e <;> decide

/-- Art. 80 lid 1 en 81 lid 1: inzage in geheime stukken van een commissie kan alleen worden geweigerd voor zover zij in strijd is met het openbaar belang. -/
@[artikel "80" 1, artikel "81" 1]
def commissieInzageGeweigerd (strijdMetOpenbaarBelang : Bool) : Bool := strijdMetOpenbaarBelang

/-- Art. 80 lid 5, 81 lid 4 en 5 en 82 lid 3: welke vergaderregels van provinciale staten van rechtswege voor de commissie gelden. Bij een commissie van gedeputeerde staten regelen die zelf de openbaarheid. -/
@[artikel "80" 5, artikel "81" 4, artikel "81" 5, artikel "82" 3]
def Commissie.regels : Commissie → List Gemeentewet.Vergaderregel
  /- Art. 19 en 21 tot en met 23. -/
  | .statencommissie => [.schriftelijkeOproeping, .openbareKennisgeving, .toegangCollege, .onschendbaarheid, .openbaarTenzijBesloten, .geheimhoudingBesloten, .besluitenlijst]
  /- Art. 19 lid 2, 22 en 23 lid 1 tot en met 5. -/
  | .bestuurscommissie .staten => [.openbareKennisgeving, .onschendbaarheid, .openbaarTenzijBesloten, .geheimhoudingBesloten]
  /- Art. 23 lid 4 en 5. -/
  | .andere .staten => [.geheimhoudingBesloten]
  | .bestuurscommissie .gedeputeerdeStaten | .andere .gedeputeerdeStaten => []

/-- **In een "andere" commissie is een statenlid niet onschendbaar**, in de overige commissies van provinciale staten wel. Art. 24 geldt voor geen enkele commissie. -/
theorem Commissie.regels_onschendbaar (c : Commissie) : (Gemeentewet.Vergaderregel.onschendbaarheid ∈ c.regels ↔ c = .statencommissie ∨ c = .bestuurscommissie .staten) ∧
    Gemeentewet.Vergaderregel.nooitBesloten ∉ c.regels := by
  rcases c with _ | i | i <;> first | decide | (cases i <;> decide)

/-- Art. 81 lid 3 en 82 lid 4 met art. 19 Bekendmakingswet: is het instellingsbesluit raadpleegbaar zoals het moet? Voor een statencommissie staat die eis er niet. -/
@[artikel "81" 3, artikel "82" 4]
def Commissie.instellingRaadpleegbaar (c : Commissie) (b : Bekendmakingswet.Beschikbaarstelling) : Bool :=
  match c with
  | .statencommissie => true
  | .bestuurscommissie _ | .andere _ => b.voldoet

/-! ## Art. 83: toezicht op bestuurscommissies -/

/-- Art. 83 lid 2: wie een beslissing van een bestuurscommissie kan vernietigen of schorsen: wie haar instelde. Provinciale staten kunnen alleen het schorsen "delegeren aan gedeputeerde staten". -/
@[artikel "83" 2]
def art83_lid2_bevoegd (insteller door : Insteller) (statenDelegeerdenSchorsing : Bool) (t : Gemeentewet.Commissietoezicht) : Bool :=
  door == insteller || (insteller == .staten && t == .schorsen && statenDelegeerdenSchorsing)

/-- Vernietigen kunnen gedeputeerde staten nooit bij een commissie van provinciale staten; schorsen wel als dat is gedelegeerd. Omgekeerd kan er niets. -/
theorem art83_delegatie (d : Bool) : art83_lid2_bevoegd .staten .gedeputeerdeStaten d .vernietigen = false ∧ art83_lid2_bevoegd .staten .gedeputeerdeStaten d .schorsen = d ∧
    (∀ t, art83_lid2_bevoegd .gedeputeerdeStaten .staten d t = false) ∧ ∀ i t, art83_lid2_bevoegd i i d t = true := by
  refine ⟨by cases d <;> decide, by cases d <;> decide, fun t => by cases t <;> cases d <;> decide, fun i t => by cases i <;> simp [art83_lid2_bevoegd]⟩

/-- Art. 83 lid 2: vernietiging op deze grond en dag, volgens de Awb; ook van een niet-schriftelijke beslissing die op rechtsgevolg is gericht. -/
@[artikel "83" 2]
def art83_lid2_vernietigbaar (opRechtsgevolgGericht : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) : Bool := opRechtsgevolgGericht && b.kan g dag

/-- Art. 83 lid 3: goedkeuring onthouden kan alleen wegens strijd met het recht of het algemeen belang. -/
@[artikel "83" 3]
def art83_lid3_onthouding (strijdMetRecht algemeenBelang : Bool) : Bool := Awb.Onthouding.toegestaan { strijdMetRecht, wettelijkeGrond := algemeenBelang }

/-- Art. 83 lid 1 en 3: de verantwoording moet zijn geregeld; ander toezicht als aard en omvang van de bevoegdheden dat vragen. -/
@[artikel "83" 1, artikel "83" 3]
def art83_volledigGeregeld (verantwoording overigToezicht aardEnOmvangVragenToezicht : Bool) : Bool := verantwoording && (overigToezicht || !aardEnOmvangVragenToezicht)

end Wetgeving.Provinciewet
