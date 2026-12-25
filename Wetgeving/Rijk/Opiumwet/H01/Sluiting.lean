import Basis.Verwijzing
import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Basis.Tijd
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester

/-!
# Opiumwet, art. 13b: last onder bestuursdwang bij drugs in een pand

Bron: BWBR0001941, toestand 26 november 2026 (`BWBR0001941_2026-11-26_0.xml`).
<https://wetten.overheid.nl/BWBR0001941/2026-11-26>

De APV gebruikt art. 13b op twee manieren:
* 2:30 lid 2: "situaties waarin artikel 13b van de Opiumwet voorziet": de bevoegdheid bestaat
  (`art13b_voorziet`), ook als de burgemeester haar niet gebruikt;
* 2:28b lid 2 onder e en 2:41 lid 2: een pand dat krachtens art. 13b gesloten is of was. Daarvoor
  is een besluit nodig: `Sluitingsbesluit`.

De wet noemt geen sluiting, alleen een last onder bestuursdwang; sluiten is de gebruikelijke
inhoud van die last. Art. 13b kent geen maximale duur; het besluit bepaalt haar.
-/

namespace Wetgeving.Opiumwet

/-- Art. 13b lid 1, aanhef: waar de middelen of voorwerpen zijn. -/
@[artikel "13b" 1]
inductive Pand where
  | woning
  | lokaal (publiekToegankelijk : Bool)
  /-- Een erf bij een woning. -/
  | erfBijWoning
  | erfBijLokaal (publiekToegankelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 13b lid 1 onder a: wat er met het middel gebeurt. -/
@[artikel "13b" 1]
inductive Gebruik where
  | verkocht
  | afgeleverd
  | verstrekt
  /-- Aanwezig om te worden verkocht, afgeleverd of verstrekt ("daartoe aanwezig"). -/
  | daartoeAanwezig
  /-- Aanwezig voor iets anders, zoals eigen gebruik. -/
  | andersAanwezig
  deriving DecidableEq, Repr

def Gebruik.handel : Gebruik → Bool
  | .andersAanwezig => false
  | _ => true

/-- Art. 13b lid 1 onder b: een voorwerp of stof waarvan de houder weet of ernstige reden heeft om
te vermoeden dat het bestemd is tot een feit. -/
@[artikel "13b" 1]
inductive Voorbereiding where
  /-- Art. 10a lid 1 onder 3°: bestemd tot een feit van art. 10 lid 4 of 5. -/
  | art10a_onder3
  /-- Art. 10c lid 1 onder 3°: bestemd tot een feit met een stof van lijst IA. -/
  | art10c_onder3
  /-- Art. 11a: bestemd tot een feit van art. 11 lid 3 of 5. -/
  | art11a
  deriving DecidableEq, Repr

/-- Feiten bij art. 13b lid 1 en 2. -/
@[artikel "13b"]
structure Art13b_Feiten where
  pand : Pand
  middelen : List (Waar × Gebruik) := []
  voorbereiding : Option Voorbereiding := none
  /-- Lid 2: gebruikt voor de artsenijbereidkunst, geneeskunst, tandheelkunst of
  diergeneeskunde door een apotheker, arts, tandarts of dierenarts. -/
  medischGebruik : Bool := false
  deriving DecidableEq, Repr

/-- Art. 13b lid 1 onder a: een middel van lijst I of II, een aangewezen middel, of een stof uit een stofgroep
van lijst IA die niet onder art. 2a lid 2 valt. -/
@[artikel "13b" 1]
def art13b_lid1_a (f : Art13b_Feiten) : Bool :=
  f.middelen.any fun m => (art2_3_middel m.1 || art2a_middel m.1) && m.2.handel

/-- Art. 13b lid 1 onder b. -/
@[artikel "13b" 1]
def art13b_lid1_b (f : Art13b_Feiten) : Bool := f.voorbereiding.isSome

/-- **Art. 13b leden 1 en 2**: de bevoegdheid bestaat. Koppelpunt voor APV 2:30 lid 2. -/
@[artikel "13b"]
def art13b_voorziet (f : Art13b_Feiten) : Bool :=
  (art13b_lid1_a f || art13b_lid1_b f) && !f.medischGebruik

/-- Art. 13b lid 1: de burgemeester is bevoegd. -/
@[artikel "13b" 1]
def art13b_bevoegd : Gemeentewet.Orgaan := .burgemeester

/-- Een besluit van de burgemeester tot sluiting op grond van art. 13b. Een besluit geldt zolang
het niet is ingetrokken of vernietigd; of de bevoegdheid bestond, is `rechtmatig`. -/
structure Sluitingsbesluit where
  feiten : Art13b_Feiten
  /-- Eerste dag van de sluiting. -/
  vanaf : Dag
  /-- Eerste dag waarop het pand weer open mag; `none` bij onbepaalde tijd. -/
  tot : Option Dag := none
  /-- Ingetrokken, herroepen of vernietigd. -/
  vervallen : Bool := false
  deriving DecidableEq, Repr

def Sluitingsbesluit.rechtmatig (b : Sluitingsbesluit) : Bool := art13b_voorziet b.feiten

/-- Het pand is op die dag krachtens art. 13b gesloten. Koppelpunt voor APV 2:41 lid 2. -/
def Sluitingsbesluit.geslotenOp (b : Sluitingsbesluit) (dag : Dag) : Bool :=
  !b.vervallen && decide (b.vanaf ≤ dag) && b.tot.all fun t => decide (dag < t)

/-- Het pand is in de periode van `begin` tot (niet met) `eind` gesloten geweest. Koppelpunt voor
APV 2:28b lid 2 onder e (binnen drie jaar voor de aanvraag). -/
def Sluitingsbesluit.geslotenGeweest (b : Sluitingsbesluit) (begin eind : Dag) : Bool :=
  !b.vervallen && decide (b.vanaf < eind) && b.tot.all fun t => decide (begin < t ∧ b.vanaf < t)

/-! ## Eigenschappen -/

/-- Drugs die alleen voor eigen gebruik aanwezig zijn, geven geen bevoegdheid. -/
theorem art13b_eigenGebruik (p : Pand) (w : Waar) :
    art13b_voorziet { pand := p, middelen := [(w, .andersAanwezig)] } = false := by
  simp [art13b_voorziet, art13b_lid1_a, art13b_lid1_b, Gebruik.handel]

/-- De verkoop van hennep geeft in elk soort pand de bevoegdheid; ook in een coffeeshop. -/
theorem art13b_hennepverkoop (p : Pand) :
    art13b_voorziet { pand := p, middelen := [({ middel := hennep }, .verkocht)] } = true := by
  simp [art13b_voorziet, art13b_lid1_a, art2_3_middel, art3_middel, hennep_lijstII, Gebruik.handel]

/-- **Ook handel in een stof van lijst IA kan een pand sluiten.** Een geneesmiddel met vergunning of een
geregistreerde precursor niet, als die niet zelf op lijst I of II staat. -/
theorem art13b_stofgroep (p : Pand) (w : Waar) (hs : w.stofgroep.isSome = true)
    (hl : art2_3_middel w = false) :
    art13b_voorziet { pand := p, middelen := [(w, .verkocht)] } = w.vrijMiddel.isNone := by
  simp [art13b_voorziet, art13b_lid1_a, art13b_lid1_b, art2a_middel, hs, hl, Gebruik.handel]

/-- Gesloten op een dag betekent ook: gesloten geweest in elke periode die die dag bevat. -/
theorem geslotenOp_geslotenGeweest (b : Sluitingsbesluit) (begin eind dag : Dag)
    (h : b.geslotenOp dag = true) (h1 : begin ≤ dag) (h2 : dag < eind) :
    b.geslotenGeweest begin eind = true := by
  cases ht : b.tot with
  | none =>
    simp [Sluitingsbesluit.geslotenOp, Sluitingsbesluit.geslotenGeweest, ht] at h ⊢
    exact ⟨h.1, Nat.lt_of_le_of_lt h.2 h2⟩
  | some t =>
    simp [Sluitingsbesluit.geslotenOp, Sluitingsbesluit.geslotenGeweest, ht] at h ⊢
    obtain ⟨⟨hv, h3⟩, h4⟩ := h
    exact ⟨⟨hv, Nat.lt_of_le_of_lt h3 h2⟩, Nat.lt_of_le_of_lt h1 h4, Nat.lt_of_le_of_lt h3 h4⟩

end Wetgeving.Opiumwet
