import Lean

/-!
# Wetboek van Strafrecht: artikelnummers

Veel bepalingen sommen misdrijven op met "de artikelen 92 tot en met 96, 97a, 98 tot en met 98d". Dit bestand
maakt zulke opsommingen leesbaar voor Lean:

    srs!"92 t/m 96, 97a, 98 t/m 98d"

Een reeks volgt de nummering van het wetboek: 92 t/m 96 bevat 95a, maar niet 96a.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Een artikelnummer. `toevoeging` ordent wat achter het getal staat: 0 is niets, een letter telt 30 per plaats
(a = 30, aa = 31, b = 60) en bis, ter, quater … tellen vanaf 1002, met een cijfer erachter: 420bis.1. -/
structure Artikelnr where
  nummer : Nat
  toevoeging : Nat := 0
  deriving DecidableEq, Repr

/-- De volgorde van de nummers. -/
def Artikelnr.le (a b : Artikelnr) : Bool :=
  decide (a.nummer < b.nummer) || (a.nummer == b.nummer && decide (a.toevoeging ≤ b.toevoeging))

/-- Een opsomming: losse artikelen en reeksen, elk als eerste en laatste nummer. -/
structure Opsomming where
  reeksen : List (Artikelnr × Artikelnr)
  deriving DecidableEq, Repr

/-- Staat het artikel in de opsomming? -/
def Opsomming.bevat (o : Opsomming) (a : Artikelnr) : Bool := o.reeksen.any fun (van, tot) => van.le a && a.le tot

namespace Notatie

open Lean

/-- De Latijnse toevoegingen, op volgorde. -/
def latijn : List String := ["bis", "ter", "quater", "quinquies", "sexies", "septies", "octies", "novies"]

/-- Lees een artikelnummer. -/
def lees (s : String) : Except String (Nat × Nat) := do
  let cs := s.trimAscii.toString.toList
  let cijfers := cs.takeWhile Char.isDigit
  let rest := cs.dropWhile Char.isDigit
  if cijfers.isEmpty then throw s!"geen artikelnummer: {s}"
  let n := cijfers.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
  if rest.isEmpty then return (n, 0)
  let kern := String.ofList (rest.takeWhile (· != '.'))
  let sub := (rest.dropWhile (· != '.')).drop 1
  match latijn.findIdx? (· == kern) with
  | some i =>
    let extra := sub.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    return (n, 1000 * (i + 1) + 2 + extra)
  | none =>
    if !rest.all (fun c => 'a' ≤ c && c ≤ 'z') || rest.length > 2 then throw s!"geen artikelnummer: {s}"
    let w (c : Char) := c.toNat - 'a'.toNat + 1
    return (n, 30 * (rest.head?.map w).getD 0 + ((rest.drop 1).head?.map w).getD 0)

/-- `sr!"98c"`: één artikelnummer. -/
syntax:max "sr!" str : term
/-- `srs!"92 t/m 96, 97a"`: een opsomming. -/
syntax:max "srs!" str : term

/-- De term voor een gelezen nummer. -/
def alsTerm (s : String) (bij : Syntax) : MacroM Term := do
  match lees s with
  | .ok (n, t) => `((⟨$(quote n), $(quote t)⟩ : Artikelnr))
  | .error e => Macro.throwErrorAt bij e

macro_rules
  | `(sr! $s:str) => alsTerm s.getString s
  | `(srs! $s:str) => do
    let delen ← (s.getString.splitOn ",").toArray.mapM fun d => do
      match d.splitOn " t/m " with
      | [a] => let x ← alsTerm a s; `(($x, $x))
      | [a, b] => let x ← alsTerm a s; let y ← alsTerm b s; `(($x, $y))
      | _ => Macro.throwErrorAt s s!"geen reeks: {d}"
    `((⟨[$delen,*]⟩ : Opsomming))

end Notatie

example : srs!"92 t/m 96, 97a, 98 t/m 98c".bevat sr!"95a" = true ∧
    srs!"92 t/m 96, 97a, 98 t/m 98c".bevat sr!"97b" = false ∧
    srs!"161bis t/m 161quinquies".bevat sr!"161ter" = true ∧
    srs!"138 t/m 138b".bevat sr!"138ab" = true ∧
    srs!"420bis t/m 420ter".bevat sr!"420bis.1" = true := by decide

/-- De titels van Boek 2 die nog gelden. Titel VI (tweegevecht) is vervallen. -/
inductive TitelBoek2 where
  | I | II | III | IV | V | VII | VIII | IX | X | XI | XII | XIII | XIV | XV | XVI | XVII | XVIII | XIX | XIXA | XX
  | XXI | XXII | XXIII | XXIV | XXV | XXVI | XXVII | XXVIII | XXIX | XXX | XXXA | XXXI
  deriving DecidableEq, Repr

/-- De titels van Boek 3. Titel VI (zeden) is leeg sinds art. 453 op 1 juli 2024 naar art. 430b verhuisde. -/
inductive TitelBoek3 where
  | I | II | III | IV | V | VI | VII | VIII | IX
  deriving DecidableEq, Repr

/-- De artikelen van een titel van Boek 2. -/
def TitelBoek2.artikelen : TitelBoek2 → Opsomming
  | .I => srs!"92 t/m 107a" | .II => srs!"108 t/m 114b" | .III => srs!"115 t/m 120c" | .IV => srs!"121 t/m 130b"
  | .V => srs!"131 t/m 152" | .VII => srs!"157 t/m 176c" | .VIII => srs!"177 t/m 206" | .IX => srs!"207 t/m 207b"
  | .X => srs!"208 t/m 215" | .XI => srs!"216 t/m 224" | .XII => srs!"225 t/m 235" | .XIII => srs!"236 t/m 238"
  | .XIV => srs!"239 t/m 254d" | .XV => srs!"255 t/m 260" | .XVI => srs!"261 t/m 271" | .XVII => srs!"272 t/m 273e"
  | .XVIII => srs!"273f t/m 286a" | .XIX => srs!"287 t/m 295a" | .XIXA => srs!"296" | .XX => srs!"300 t/m 306a"
  | .XXI => srs!"307 t/m 309" | .XXII => srs!"310 t/m 316" | .XXIII => srs!"317 t/m 320" | .XXIV => srs!"321 t/m 325"
  | .XXV => srs!"326 t/m 339" | .XXVI => srs!"340 t/m 349" | .XXVII => srs!"350 t/m 354b"
  | .XXVIII => srs!"355 t/m 380" | .XXIX => srs!"381 t/m 415c" | .XXX => srs!"416 t/m 420"
  | .XXXA => srs!"420bis t/m 420quinquies" | .XXXI => srs!"421"

/-- De artikelen van een titel van Boek 3. -/
def TitelBoek3.artikelen : TitelBoek3 → Opsomming
  | .I => srs!"424 t/m 429a" | .II => srs!"429ter t/m 442a" | .III => srs!"443 t/m 447e" | .IV => srs!"448 t/m 449"
  | .V => srs!"450" | .VI => ⟨[]⟩ | .VII => srs!"458 t/m 461" | .VIII => srs!"462 t/m 468a"
  | .IX => srs!"470 t/m 474"

/-- Boek 2 loopt van art. 92 tot en met 421. -/
def boek2 : Opsomming := srs!"92 t/m 421"

end Wetgeving.WetboekVanStrafrecht
