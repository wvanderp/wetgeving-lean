import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H05.Schakels

/-!
# Wet op de ondernemingsraden, hoofdstuk V (art. 33–35): centrale ondernemingsraad en groepsondernemingsraad

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- Wie de raden heeft ingesteld (art. 33). -/
@[artikel "33" 1, artikel "33" 2, artikel "33" 3]
structure Concern where
  /-- Het aantal ondernemingsraden van deze ondernemer, of van de groep samen. -/
  raden : Nat
  /-- Verschillende ondernemers in een groep (lid 3). -/
  meerOndernemers : Bool := false
  /-- Zij wezen een van hen aan die namens allen optreedt. -/
  vertegenwoordiger : Bool := false
  deriving DecidableEq, Repr

/-- Art. 33: moet er een centrale raad of een groepsraad komen? `bevorderlijk`: voor een goede toepassing van de wet (oordeel). Een centrale raad kan vanaf twee
raden, een groepsraad bij "meer dan twee". -/
@[artikel "33" 1, artikel "33" 2, artikel "33" 3]
def Concern.instellen (c : Concern) (bevorderlijk : Bool) (o : Orgaan) : Bool :=
  bevorderlijk && (!c.meerOndernemers || c.vertegenwoordiger) && match o with
    | .centraleRaad => decide (2 ≤ c.raden)
    | .groepsraad => decide (2 < c.raden)
    | _ => false

/-- **Bij twee raden is er niets te groeperen**: wel een centrale raad, geen groepsraad. Wie een groepsraad moet instellen, kan ook een centrale raad hebben. -/
theorem tweeRaden (c : Concern) (b : Bool) : (c.raden = 2 → c.instellen b .groepsraad = false) ∧ (c.instellen b .groepsraad = true → c.instellen b .centraleRaad = true) := by
  constructor
  · intro h; simp [Concern.instellen, h]
  · simp only [Concern.instellen, Bool.and_eq_true, decide_eq_true_eq]; intro h; exact ⟨h.1, by omega⟩

/-- Waar een lid van de centrale raad vandaan komt (art. 34 lid 1, 2 en 4). -/
@[artikel "34" 1, artikel "34" 2, artikel "34" 4]
inductive Herkomst where
  /-- Lid 1: gekozen door en uit een betrokken ondernemingsraad. -/
  | ondernemingsraad
  /-- Lid 2: gekozen door en uit een groepsraad, als het reglement dat bepaalt. -/
  | groepsraad
  /-- Lid 4: vertegenwoordiger van een onderneming zonder verplichte raad, als het reglement dat bepaalt. -/
  | kleineOnderneming
  deriving DecidableEq, Repr

/-- Art. 34 lid 1, 2, 4 en 7: mag hij zitting hebben? Lid 2 geldt niet voor een groepsraad zelf (lid 7). -/
@[artikel "34" 1, artikel "34" 2, artikel "34" 4, artikel "34" 7]
def Herkomst.toegelaten (inCentraleRaad reglementBepaalt : Bool) : Herkomst → Bool
  | .ondernemingsraad => true
  | .groepsraad => inCentraleRaad && reglementBepaalt
  | .kleineOnderneming => reglementBepaalt

/-- **Een groepsraad kiest zijn leden nooit uit een andere groepsraad.** -/
theorem groepsraad_nietGetrapt (r : Bool) : Herkomst.groepsraad.toegelaten false r = false ∧ Herkomst.groepsraad.toegelaten true r = r := ⟨rfl, by cases r <;> rfl⟩

/-- Een lid van de centrale raad en zijn positie thuis (art. 34 lid 5). -/
@[artikel "34" 5]
structure CentraalLid where
  herkomst : Herkomst
  /-- Nog lid van de raad die hem koos, of bij lid 4 nog werkzaam in de onderneming. -/
  basisBestaatNog : Bool
  /-- Uitgesloten van het werk van die raad (art. 13). -/
  uitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 34 lid 5: hij doet mee in de centrale raad. -/
@[artikel "34" 5]
def CentraalLid.doetMee (l : CentraalLid) : Bool := l.basisBestaatNog && !(l.uitgesloten && l.herkomst != .kleineOnderneming)

/-- **Wie thuis de raad verlaat, verlaat ook de centrale raad**, en wie thuis is uitgesloten, zit ook centraal op de bank. -/
theorem centraal_volgtThuis (h : Herkomst) (u : Bool) : (CentraalLid.mk h false u).doetMee = false ∧ (CentraalLid.mk .ondernemingsraad true true).doetMee = false := by
  constructor <;> simp [CentraalLid.doetMee]

/-- Het reglement van een centrale raad (art. 34 lid 3). -/
@[artikel "34" 3]
structure CentraalReglement where
  aantalPerRaadBepaald : Bool
  /-- Voorzieningen waardoor de groepen personeel zoveel mogelijk zijn vertegenwoordigd. -/
  spreidingGroepen : Bool
  radenGehoord : Bool
  deriving DecidableEq, Repr

@[artikel "34" 3]
def CentraalReglement.inOrde (r : CentraalReglement) : Bool := r.aantalPerRaadBepaald && r.spreidingGroepen && r.radenGehoord

/-- De centrale raad verdeelt de zetels niet zonder de betrokken raden te horen. -/
theorem centraalReglement_horen (a s : Bool) : (CentraalReglement.mk a s false).inOrde = false := by simp [CentraalReglement.inOrde]

/-- Een aangelegenheid in een concern (art. 35). -/
@[artikel "35" 1, artikel "35" 2]
structure Aangelegenheid where
  /-- Het aantal ondernemingen onder de centrale raad, en voor hoeveel daarvan het onderwerp van gemeenschappelijk belang is. -/
  centraal : Nat × Nat
  /-- Hetzelfde voor de groepsraad; `none`: er is geen groepsraad. -/
  groep : Option (Nat × Nat) := none
  /-- Er is een centrale raad. -/
  centraleRaad : Bool := true
  deriving DecidableEq, Repr

/-- Art. 35 lid 1: van gemeenschappelijk belang voor alle of de meerderheid van de ondernemingen. -/
@[artikel "35" 1]
def gemeenschappelijkBelang (x : Nat × Nat) : Bool := decide (x.1 < 2 * x.2)

/-- Wie een aangelegenheid behandelt. -/
@[artikel "35" 2]
inductive Niveau where
  | ondernemingsraad | groepsraad | centraleRaad
  deriving DecidableEq, Repr

/-- Art. 35: wie de aangelegenheid behandelt. De bevoegdheid gaat naar boven zodra het belang gemeenschappelijk is; de centrale raad gaat voor de groepsraad.
Leeskeuze: is iets van belang voor de meerderheid van het concern, dan behandelt de centrale raad het ook. -/
@[artikel "35" 1, artikel "35" 2]
def Aangelegenheid.niveau (a : Aangelegenheid) : Niveau :=
  if a.centraleRaad && gemeenschappelijkBelang a.centraal then .centraleRaad else if a.groep.any gemeenschappelijkBelang then .groepsraad else .ondernemingsraad

/-- **Eén reorganisatie, één raad.** Raakt een besluit drie van de vijf bedrijven, dan verliezen de lokale raden hun stem aan de centrale raad; raakt het er
twee, dan houden zij die. -/
theorem niveau_meerderheid : (Aangelegenheid.mk (5, 3) none true).niveau = .centraleRaad ∧ (Aangelegenheid.mk (5, 2) none true).niveau = .ondernemingsraad ∧
    (Aangelegenheid.mk (4, 2) none true).niveau = .ondernemingsraad := by decide

/-- Een groepsraad behandelt niets wat de centrale raad behandelt. -/
theorem groepsraad_wijkt (a : Aangelegenheid) (h : a.niveau = .groepsraad) : (a.centraleRaad && gemeenschappelijkBelang a.centraal) = false := by
  unfold Aangelegenheid.niveau at h
  cases hc : a.centraleRaad && gemeenschappelijkBelang a.centraal
  · rfl
  · simp [hc] at h

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- In een concern van meer ondernemers komt er pas een centrale raad als een van hen namens allen optreedt, en alleen als hij de toepassing van de wet bevordert. -/
theorem concern_elkeEis (b v : Bool) : (Concern.mk 2 true v).instellen b .centraleRaad = (b && v) ∧ (Concern.mk 3 false v).instellen b .groepsraad = b ∧ (Concern.mk 1 false v).instellen b .centraleRaad = false := by
  cases b <;> cases v <;> decide

/-- Een gewoon lid doet mee, en een vertegenwoordiger van een kleine onderneming ook als er bij hem thuis geen raad is waaruit hij kan worden geweerd. -/
theorem centraalLid_doetMee (h : Herkomst) : (CentraalLid.mk h true false).doetMee = true ∧ (CentraalLid.mk .kleineOnderneming true true).doetMee = true ∧ (CentraalLid.mk .groepsraad true true).doetMee = false := by
  cases h <;> decide

/-- Het reglement van een centrale raad regelt het aantal per raad en de spreiding. -/
theorem centraalReglement_elkeEis (a s h : Bool) : (CentraalReglement.mk a s h).inOrde = true ↔ a = true ∧ s = true ∧ h = true := by cases a <;> cases s <;> cases h <;> decide

/-- Zonder centrale raad behandelt de groepsraad wat de meerderheid van zijn groep raakt. -/
theorem groepsraad_zonderCentraal : (Aangelegenheid.mk (9, 9) (some (3, 2)) false).niveau = .groepsraad ∧ (Aangelegenheid.mk (9, 2) (some (3, 2)) true).niveau = .groepsraad ∧
    (Aangelegenheid.mk (9, 1) (some (3, 1)) true).niveau = .ondernemingsraad := by decide

/-- Vertegenwoordigers van kleine ondernemingen komen alleen in de centrale raad als het reglement dat zegt. -/
theorem kleineOnderneming_reglement (c r : Bool) : Herkomst.kleineOnderneming.toegelaten c r = r ∧ Herkomst.ondernemingsraad.toegelaten c r = true := ⟨rfl, rfl⟩

end Wetgeving.WetOpDeOndernemingsraden
