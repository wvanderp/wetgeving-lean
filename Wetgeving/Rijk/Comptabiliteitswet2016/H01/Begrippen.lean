import Basis.Verwijzing

/-!
# Comptabiliteitswet 2016, hoofdstuk 1: begrippen (art. 1.1)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Art. 1.1, "college": de elf organen met een eigen begroting. -/
@[artikel "1.1"]
inductive College where
  | statenGeneraal | raadVanState | algemeneRekenkamer | nationaleOmbudsman | kanselarijNederlandseOrden | kabinetVanDeKoning
  | kabinetGouverneurAruba | kabinetGouverneurCuracao | kabinetGouverneurSintMaarten | kiesraad
  /-- De commissie van toezicht betreffende de inlichtingen- en veiligheidsdiensten. -/
  | commissieVanToezicht
  deriving DecidableEq, Repr

/-- De ministers die deze wet bij naam noemt, en de rest. -/
@[artikel "1.1"]
inductive Minister where
  | algemeneZaken | binnenlandseZaken | financien | buitenlandseZaken | volkshuisvesting
  /-- Een andere minister die de leiding heeft van een ministerie. -/
  | vakminister
  /-- Een minister zonder eigen ministerie (art. 2.12 lid 1). -/
  | zonderPortefeuille
  deriving DecidableEq, Repr

/-! ## Rechtspersonen met een wettelijke taak -/

/-- Wat voor organisatie het is, voor zover de wet daar verschil in maakt. -/
@[artikel "1.1"]
inductive Organisatiesoort where
  /-- Een andere rechtspersoon, zoals een zelfstandig bestuursorgaan of een stichting. -/
  | rechtspersoon
  | gemeente | provincie | waterschap
  /-- Bonaire, Sint Eustatius of Saba. -/
  | caribischOpenbaarLichaam
  /-- Een openbaar lichaam voor beroep en bedrijf, zoals de Orde van Advocaten. -/
  | beroepEnBedrijf
  /-- Een openbaar lichaam of gemeenschappelijk orgaan van een gemeenschappelijke regeling. -/
  | gemeenschappelijkeRegeling (rijkNeemtDeel : Bool)
  deriving DecidableEq, Repr

/-- Art. 1.1, 6.3 lid 9 en 7.34 lid 10: de overheden buiten het Rijk die dezelfde uitzondering krijgen, drie keer met bijna dezelfde woorden. Doet het Rijk mee aan een gemeenschappelijke regeling, dan geldt zij niet. -/
@[artikel "1.1", artikel "6.3" 9, artikel "7.34" 10]
def Organisatiesoort.andereOverheid : Organisatiesoort → Bool
  | .rechtspersoon => false
  | .gemeenschappelijkeRegeling rijkNeemtDeel => !rijkNeemtDeel
  | _ => true

/-- Een organisatie, met wat art. 1.1 vraagt. -/
@[artikel "1.1"]
structure Organisatie where
  soort : Organisatiesoort
  /-- Zij voert een taak uit die bij of krachtens een wet is geregeld. -/
  wettelijkeTaak : Bool
  /-- Die taak wordt geheel of gedeeltelijk betaald uit een bij of krachtens een wet ingestelde heffing. -/
  uitHeffing : Bool
  deriving DecidableEq, Repr

/-- Art. 1.1: is het een "rechtspersoon met een wettelijke taak"? -/
@[artikel "1.1"]
def Organisatie.metWettelijkeTaak (o : Organisatie) : Bool := o.wettelijkeTaak && o.uitHeffing && !o.soort.andereOverheid

/-- **Een gemeente heeft wettelijke taken en heft belasting, maar is geen "rechtspersoon met een wettelijke taak".** Een instelling die alleen subsidie krijgt, is het ook niet: er moet een heffing zijn. -/
theorem metWettelijkeTaak_grenzen (s : Organisatiesoort) (t h : Bool) : (Organisatie.mk s t h).metWettelijkeTaak = true ↔ t = true ∧ h = true ∧ (s = .rechtspersoon ∨ s = .gemeenschappelijkeRegeling true) := by
  cases s with
  | gemeenschappelijkeRegeling r => cases r <;> cases t <;> cases h <;> decide
  | _ => cases t <;> cases h <;> decide

/-! ## Stelsels: in welk jaar telt een uitgave? -/

/-- De stelsels van art. 1.1. -/
@[artikel "1.1"]
inductive Stelsel where
  | batenLasten | kas | verplichtingenKas | transactie
  deriving DecidableEq, Repr

/-- Art. 1.1, "begrotingsstelsel": het transactiestelsel staat er niet bij. -/
@[artikel "1.1"]
def Stelsel.isBegrotingsstelsel (s : Stelsel) : Bool := s != .transactie

/-- Eén aankoop, met de jaren waarin er iets mee gebeurt. -/
@[artikel "1.1"]
structure Aankoop where
  /-- De verplichting ligt controleerbaar vast. -/
  verplichting : Nat
  /-- De economische transactie, bijvoorbeeld de levering. -/
  transactie : Nat
  betaling : Nat
  /-- Het goed of de dienst wordt verbruikt. -/
  verbruik : Nat
  deriving DecidableEq, Repr

/-- Art. 1.1: het jaar waarin de uitgave telt. In het verplichtingen-kasstelsel is dat het jaar van betaling; daarnaast telt de verplichting apart (`verplichtingsjaar`). -/
@[artikel "1.1"]
def Stelsel.uitgavejaar (s : Stelsel) (a : Aankoop) : Nat :=
  match s with
  | .batenLasten => a.verbruik
  | .kas | .verplichtingenKas => a.betaling
  | .transactie => a.transactie

/-- Art. 1.1, "verplichtingen-kasstelsel": alleen daar telt ook het jaar van de verplichting. -/
@[artikel "1.1"]
def Stelsel.verplichtingsjaar (s : Stelsel) (a : Aankoop) : Option Nat := if s = .verplichtingenKas then some a.verplichting else none

/-- **Dezelfde bestelling telt in vier stelsels in vier verschillende jaren.** Besteld in 2026, geleverd in 2027, betaald in 2028 en verbruikt in 2029. Alleen het verplichtingen-kasstelsel laat al in 2026 zien dat er geld vastligt. -/
theorem stelsels_verschillen : let a : Aankoop := ⟨2026, 2027, 2028, 2029⟩
    [Stelsel.transactie, .kas, .verplichtingenKas, .batenLasten].map (·.uitgavejaar a) = [2027, 2028, 2028, 2029] ∧ [Stelsel.transactie, .kas, .verplichtingenKas, .batenLasten].map (·.verplichtingsjaar a) = [none, none, some 2026, none] ∧
    [Stelsel.transactie, .kas, .verplichtingenKas, .batenLasten].map (·.isBegrotingsstelsel) = [false, true, true, true] := by decide

/-! ## Slotverschil -/

/-- Eén bedrag van een begrotingsartikel, in euro: uitgaven of ontvangsten. -/
@[artikel "1.1"]
structure Raming where
  /-- In de wet tot vaststelling van de begrotingsstaten (art. 2.23). -/
  vastgesteld : Int
  /-- De wijzigingen bij suppletoire begrotingswetten (art. 2.26). -/
  wijzigingen : List Int
  gerealiseerd : Int
  deriving DecidableEq, Repr

/-- Art. 1.1, "slotverschil": de realisatie min de raming mét alle wijzigingen. -/
@[artikel "1.1"]
def Raming.slotverschil (r : Raming) : Int := r.gerealiseerd - (r.vastgesteld + r.wijzigingen.sum)

end Wetgeving.Comptabiliteitswet2016
