import ApvNissewaard.Basis.Tijd
import wetgeving.AlgemeneTermijnenwet.H01.Termijnen

/-!
# Hoofdstuk 4 — lokale kalender

Hoofdstuk 4 rekent met kalenderjaren (art. 4:2, 4:3: "per kalenderjaar"), met weken
(4:2 lid 4, 4:3 lid 1), met **werkdagen** (4:3 lid 2 en 6) en met een vaste datum
(4:2 lid 1 onder a: Koningsdag, 27 april). `Basis/Tijd.lean` heeft alleen een dagnummer
(`Dag`). Hier staat een kleine, uitvoerbare kalender die we lokaal gebruiken.

Keuzes:
* Een dagnummer (`Nat`, verenigbaar met `Dag` uit Basis; we schrijven `Nat` zodat `omega`
  ermee kan rekenen) telt dagen vanaf **zaterdag 1 januari 2000** (dag 0). Data vóór 2000
  komen in de APV-praktijk niet voor.
* Werkdagen volgen hier de weekenden, feestdagen en gelijkstellingen van art. 3 Algemene
  termijnenwet zoals vastgesteld op de peildatum. Zie `BEVINDINGEN_H4.md`.
* Alles is met `Nat`-rekenkunde geschreven, zodat `decide` concrete gevallen kan toetsen.
-/

namespace Apv.H4

open Apv
open Wetgeving.AlgemeneTermijnenwet

/-- Een kalenderdatum (jaar, maand 1–12, dag 1–31). -/
structure Datum where
  jaar : Nat
  maand : Nat
  dag : Nat
  deriving DecidableEq, Repr

namespace Kalender

/-- Schrikkeljaar volgens de Gregoriaanse kalender. -/
def schrikkel (j : Nat) : Bool :=
  j % 4 == 0 && (j % 100 != 0 || j % 400 == 0)

/-- Aantal dagen in een jaar. -/
def jaarLengte (j : Nat) : Nat := if schrikkel j then 366 else 365

/-- Aantal dagen in een maand. -/
def maandLengte (j m : Nat) : Nat :=
  match m with
  | 2 => if schrikkel j then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Aantal dagen in het jaar vóór de eerste van maand `m`. -/
def dagenVoorMaand (j m : Nat) : Nat :=
  let s := if schrikkel j then 1 else 0
  match m with
  | 1 => 0 | 2 => 31 | 3 => 59 + s | 4 => 90 + s | 5 => 120 + s | 6 => 151 + s
  | 7 => 181 + s | 8 => 212 + s | 9 => 243 + s | 10 => 273 + s | 11 => 304 + s
  | _ => 334 + s

/-- Dagnummer van 1 januari van jaar `j` (vanaf 1-1-2000; jaren vóór 2000 geven 0).
Gesloten formule: 365 dagen per jaar plus het aantal schrikkeljaren in `[2000, j)`. -/
def beginJaar (j : Nat) : Nat :=
  let n := j - 2000
  365 * n + (n + 3) / 4 - (n + 99) / 100 + (n + 399) / 400

end Kalender

namespace Datum

/-- Is de datum een bestaande datum (vanaf 2000)? -/
def geldig (d : Datum) : Bool :=
  2000 ≤ d.jaar && 1 ≤ d.maand && d.maand ≤ 12 && 1 ≤ d.dag &&
    d.dag ≤ Kalender.maandLengte d.jaar d.maand

/-- Het dagnummer van een datum. -/
def nr (d : Datum) : Nat :=
  Kalender.beginJaar d.jaar + Kalender.dagenVoorMaand d.jaar d.maand + (d.dag - 1)

end Datum

namespace Kalender

/-- Het kalenderjaar waarin dagnummer `n` valt. Een schatting op basis van de gemiddelde
jaarlengte (146097 dagen per 400 jaar) is hooguit één jaar te laag of te hoog; we corrigeren. -/
def jaarVan (n : Nat) : Nat :=
  let j := 2000 + n * 400 / 146097
  if beginJaar (j + 1) ≤ n then j + 1
  else if n < beginJaar j then j - 1
  else j

/-- Weekdag van dagnummer `n`. Dag 0 (1-1-2000) was een zaterdag. -/
def weekdag (n : Nat) : Weekdag :=
  match n % 7 with
  | 0 => .zaterdag | 1 => .zondag | 2 => .maandag | 3 => .dinsdag
  | 4 => .woensdag | 5 => .donderdag | _ => .vrijdag

/-- Eerste Paasdag in jaar `j` (anoniem Gregoriaans algoritme, Meeus/Jones/Butcher). -/
def pasen (j : Nat) : Datum :=
  let a := j % 19
  let b := j / 100
  let c := j % 100
  let d := b / 4
  let e := b % 4
  let f := (b + 8) / 25
  let g := (b - f + 1) / 3
  let h := (19 * a + b + 15 - d - g) % 30
  let i := c / 4
  let k := c % 4
  let l := (32 + 2 * e + 2 * i - h - k) % 7
  let m := (a + 11 * h + 22 * l) / 451
  let x := h + l + 114 - 7 * m
  ⟨j, x / 31, x % 31 + 1⟩

/-- Koningsdag in jaar `j`: 27 april, of 26 april als 27 april op een zondag valt
(art. 3 Algemene termijnenwet / de regeling sinds 2014). Let op: de APV zegt alleen
"Koningsdag (27 april)", zie `art4_2_koningsdag_verschuift` in `Festiviteiten.lean`. -/
def koningsdag (j : Nat) : Datum :=
  if weekdag (Datum.nr ⟨j, 4, 27⟩) = .zondag then ⟨j, 4, 26⟩ else ⟨j, 4, 27⟩

/-- De algemeen erkende feestdagen in jaar `j` (art. 3 lid 1 Algemene termijnenwet),
als dagnummers. -/
def feestdagen (j : Nat) : List Nat :=
  let p := (pasen j).nr
  art3_lid1_feestdagen
    { nieuwjaarsdag := Datum.nr ⟨j, 1, 1⟩
      tweedePaasdag := p + 1
      hemelvaartsdag := p + 39
      tweedePinksterdag := p + 50
      verjaardagKoning := (koningsdag j).nr
      vijfMei := Datum.nr ⟨j, 5, 5⟩
      eersteKerstdag := Datum.nr ⟨j, 12, 25⟩
      tweedeKerstdag := Datum.nr ⟨j, 12, 26⟩ }

/-- Art. 3 lid 2 Algemene termijnenwet en de op de APV-peildatum vastgestelde
gelijkstellingen voor 2023–2025 (Stcrt. 2022, 7812). -/
def gelijkgesteldeDagen (j : Nat) : List Nat :=
  let goedeVrijdag := (pasen j).nr - 2
  let bijzondereDagen :=
    if j == 2023 then [Datum.nr ⟨j, 4, 28⟩, Datum.nr ⟨j, 5, 19⟩]
    else if j == 2024 then [Datum.nr ⟨j, 5, 10⟩, Datum.nr ⟨j, 12, 27⟩]
    else if j == 2025 then [Datum.nr ⟨j, 5, 30⟩]
    else []
  art3_gelijkgesteldeDagen goedeVrijdag bijzondereDagen

/-- Is dagnummer `n` een werkdag? Interpretatiekeuze: geen weekend en geen feestdag. -/
def werkdag (n : Nat) : Bool :=
  let j := jaarVan n
  art3_teltMee (weekdag n).isWeekend ((feestdagen j).contains n) ((gelijkgesteldeDagen j).contains n)

/-- Aantal werkdagen **strikt tussen** dag `a` en dag `b` (beide uitgesloten).
Interpretatie van "ten minste N werkdagen vóór de aanvang": de dag van de melding en de dag
van de aanvang tellen niet mee. -/
def werkdagenTussen (a b : Nat) : Nat :=
  ((List.range (b - a - 1)).filter (fun i => werkdag (a + 1 + i))).length

theorem werkdagenTussen_le (a b : Nat) : werkdagenTussen a b ≤ b - a - 1 := by
  unfold werkdagenTussen
  have := List.length_filter_le (fun i => werkdag (a + 1 + i)) (List.range (b - a - 1))
  simpa using this

end Kalender

/-! ## Controles van de kalender -/

-- 1-1-2000 was een zaterdag; 17-12-2026 is een donderdag.
example : Kalender.weekdag (Datum.nr ⟨2000, 1, 1⟩) = .zaterdag := by decide
example : Kalender.weekdag (Datum.nr ⟨2026, 12, 17⟩) = .donderdag := by decide
example : Kalender.werkdag (Datum.nr ⟨2024, 3, 29⟩) = false := by decide
example : Kalender.werkdag (Datum.nr ⟨2024, 5, 10⟩) = false := by decide
-- Pasen 2024: 31 maart; Pasen 2025: 20 april; Pasen 2026: 5 april.
example : Kalender.pasen 2024 = ⟨2024, 3, 31⟩ := by decide
example : Kalender.pasen 2025 = ⟨2025, 4, 20⟩ := by decide
example : Kalender.pasen 2026 = ⟨2026, 4, 5⟩ := by decide
-- Het jaar terugrekenen uit het dagnummer.
example : Kalender.jaarVan (Datum.nr ⟨2024, 12, 31⟩) = 2024 := by decide
example : Kalender.jaarVan (Datum.nr ⟨2025, 1, 1⟩) = 2025 := by decide
example : Kalender.jaarVan (Datum.nr ⟨2100, 3, 1⟩) = 2100 := by decide
-- Koningsdag 2025 viel op zaterdag 26 april (27 april was een zondag).
example : Kalender.koningsdag 2025 = ⟨2025, 4, 26⟩ := by decide
example : Kalender.koningsdag 2026 = ⟨2026, 4, 27⟩ := by decide
-- Tweede Kerstdag 2025 (vrijdag) is geen werkdag; maandag 29-12-2025 wel.
example : Kalender.werkdag (Datum.nr ⟨2025, 12, 26⟩) = false := by decide
example : Kalender.werkdag (Datum.nr ⟨2025, 12, 29⟩) = true := by decide

end Apv.H4
