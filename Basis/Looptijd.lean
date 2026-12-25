import Basis.Kalender

/-!
# Basis: looptijd van een besluit en kloktijden

Lokale besluiten gelden van een datum tot en met een datum (of tot intrekking). `Looptijd`
legt dat vast, zodat een APV-norm kan vragen of een aanwijzing op een dag geldt.
-/

namespace Wetgeving

/-- De periode waarin een regeling of besluit geldt. -/
structure Looptijd where
  /-- Eerste dag waarop het besluit geldt. -/
  van : Datum
  /-- Laatste dag waarop het geldt; `none` als er geen einddatum is vastgesteld. -/
  totEnMet : Option Datum := none
  deriving DecidableEq, Repr

namespace Looptijd

/-- Geldt het besluit op datum `d`? -/
def geldtOp (l : Looptijd) (d : Datum) : Bool :=
  decide (l.van.nr ≤ d.nr) &&
    match l.totEnMet with
    | none => true
    | some e => decide (d.nr ≤ e.nr)

/-- Een besluit zonder einddatum blijft gelden. -/
theorem geldtOp_blijft (l : Looptijd) (h : l.totEnMet = none) (a b : Datum)
    (hab : a.nr ≤ b.nr) (ha : l.geldtOp a = true) : l.geldtOp b = true := by
  simp only [geldtOp, h, Bool.and_true, decide_eq_true_eq] at ha ⊢
  exact Nat.le_trans ha hab

end Looptijd

/-- De peildatum van dit project: het gaat om het recht dat op deze dag geldt. Welke versie van een regeling is
gelezen, staat in haar `Regeling.lean`; `ACTUEEL.md` zegt bij welke regelingen die versie is ingehaald. -/
def peildatum : Datum := ⟨2026, 12, 25⟩

/-- De dag waarop de voorbeelden spelen: vrijdag 9 februari 2024, de dag waarop APV Nissewaard 2020, versie 8, in
werking trad. Een voorbeeld met leeftijden of weekdagen schuift zo niet mee met de peildatum. -/
def voorbeelddag : Datum := ⟨2024, 2, 9⟩

/-- De dag waarvoor in CVDR en het Gemeenteblad is gezocht naar besluiten die de APV mogelijk maakt. Een
`Vindstatus` zegt iets over deze dag. Verzet haar alleen als het onderzoek opnieuw is gedaan. -/
def onderzoeksdatum : Datum := ⟨2024, 2, 9⟩

/-- Wat het bronnenonderzoek opleverde voor een besluit dat de APV mogelijk maakt maar niet met
naam noemt. "Niet gevonden" is iets anders dan "bestaat niet": in dat geval houdt de APV-norm het
besluit als parameter. -/
inductive Vindstatus where
  /-- Het besluit geldt op de onderzoeksdatum. -/
  | geldend (bron : String)
  /-- Er was een besluit, maar het gold volgens zijn eigen tekst nog tot en met deze dag. -/
  | vervallen (bron : String) (laatsteDag : Datum)
  /-- Het oudste gevonden besluit geldt pas vanaf een dag na de onderzoeksdatum. -/
  | pasLater (bron : String) (eersteDag : Datum)
  /-- Niets gevonden in CVDR en Gemeenteblad. -/
  | nietGevonden
  deriving DecidableEq, Repr

/-- Is er op de onderzoeksdatum een geldend besluit bekend? -/
def Vindstatus.bekend : Vindstatus → Bool
  | .geldend _ => true
  | _ => false

/-- Kloppen de datums van een vindstatus met de onderzoeksdatum? -/
def Vindstatus.klopt : Vindstatus → Bool
  | .geldend _ | .nietGevonden => true
  | .vervallen _ d => decide (d.nr < onderzoeksdatum.nr)
  | .pasLater _ d => decide (onderzoeksdatum.nr < d.nr)

/-- Een bepaling die een uitvoeringsbesluit mogelijk maakt, met wat het onderzoek opleverde. -/
structure Grondslagonderzoek where
  /-- Artikel van de APV, bijvoorbeeld "4:10". -/
  artikel : String
  /-- De leden; leeg als het om het hele artikel gaat. -/
  leden : List Nat
  onderwerp : String
  status : Vindstatus
  deriving DecidableEq, Repr

/-- De grondslagen waarvoor op de onderzoeksdatum een geldend besluit bekend is. -/
def metBesluit (l : List Grondslagonderzoek) : List (String × List Nat) :=
  (l.filter (·.status.bekend)).map fun g => (g.artikel, g.leden)

/-- Kloktijd als minuten na middernacht. -/
def klok (uur minuut : Nat) : Nat := uur * 60 + minuut

/-- Ligt een minuut in het tijdvak `[van, tot)`? Een tijdvak dat over middernacht heen loopt,
splits je over twee kalenderdagen. -/
def inTijdvak (van tot minuut : Nat) : Bool := decide (van ≤ minuut) && decide (minuut < tot)

example : (Looptijd.mk ⟨2024, 1, 1⟩ (some ⟨2024, 12, 31⟩)).geldtOp ⟨2024, 12, 31⟩ = true := by decide

end Wetgeving
