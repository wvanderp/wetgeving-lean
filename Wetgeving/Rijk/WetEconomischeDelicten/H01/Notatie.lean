import Lean

/-!
# Wet op de economische delicten: artikelnummers en de notatie van art. 1 en 1a

Art. 1 en 1a sommen ruim duizend bepalingen op. Dit bestand geeft ze een korte notatie die Lean bij het
bouwen leest en controleert:

    bepalingen!"4 lid 1; 21; 25 t/m 35; 5.1 lid 2 onder b,c; 73 (voor zover aangeduid als strafbare feiten)"

* `lid` en `onder` beperken de vermelding; zonder `lid` telt het hele artikel.
* `t/m` volgt de nummering: 12 t/m 19 bevat ook 15a, maar niet 19a.
* Tussen haakjes staat een voorwaarde uit de wettekst. Of zij is vervuld, is een feit of een oordeel.
* `*` staat voor een vermelding zonder artikelnummer, zoals "krachtens hoofdstuk 4".
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Een artikelnummer als rij getallen, zodat nummers te ordenen zijn. Elk deel is een getal, dan de
letters (a = 1), dan een 0: 9.3a.3 wordt `[9, 0, 3, 1, 0, 3, 0]`. Schrijf `nr!"9.3a.3"`. -/
structure Nummer where
  sleutel : List Nat
  deriving DecidableEq, Repr

/-- Lexicografisch kleiner of gelijk. -/
def sleutelLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => a < b || (a == b && sleutelLe as bs)

/-- De volgorde van de artikelnummers. -/
def Nummer.le (a b : Nummer) : Bool := sleutelLe a.sleutel b.sleutel

/-- Eén bepaling uit de opsomming. -/
structure Bepaling where
  /-- `none`: een vermelding zonder artikelnummer (`*`). -/
  van : Option Nummer
  /-- Het laatste artikel van een reeks. -/
  tot : Option Nummer := none
  /-- Leeg: het hele artikel. -/
  leden : List Nat := []
  /-- Leeg: alle onderdelen. -/
  onder : List Char := []
  voorwaarde : Option String := none
  deriving DecidableEq, Repr

namespace Notatie

open Lean

/-- Lees een artikelnummer. -/
def leesNummer (s : String) : Except String (List Nat) := do
  let mut uit : List Nat := []
  for deel in s.toLower.toList.splitBy (fun a b => !(a == '.' || a == ':' || b == '.' || b == ':')) do
    if deel == ['.'] || deel == [':'] then continue
    let cijfers := deel.takeWhile Char.isDigit
    let letters := deel.dropWhile Char.isDigit
    if cijfers.isEmpty || !letters.all (fun c => 'a' ≤ c && c ≤ 'z') then
      throw s!"geen artikelnummer: {s}"
    let n := cijfers.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0
    uit := uit ++ [n] ++ letters.map (fun c => c.toNat - 'a'.toNat + 1) ++ [0]
  if uit.isEmpty then throw "leeg artikelnummer"
  return uit

/-- Lees één bepaling. -/
def leesBepaling (s : String) : Except String Bepaling := do
  let (kop, voorwaarde) := match s.splitOn " (" with
    | [k] => (k, none)
    | k :: rest => (k, some (((" (".intercalate rest).dropEnd 1).toString))
    | [] => ("", none)
  if voorwaarde.isSome && !s.endsWith ")" then throw s!"haakje sluiten ontbreekt: {s}"
  let nummer (t : String) := return some (Nummer.mk (← leesNummer t))
  let mut b : Bepaling := { van := none, voorwaarde }
  let mut woorden := (kop.splitOn " ").filter (· != "")
  match woorden with
  | "*" :: rest =>
    if voorwaarde.isNone then throw "een vermelding zonder artikel vraagt een voorwaarde"
    woorden := rest
  | a :: rest => b := { b with van := ← nummer a }; woorden := rest
  | [] => throw "lege bepaling"
  if let "t/m" :: t :: rest := woorden then
    b := { b with tot := ← nummer t }; woorden := rest
  if let "lid" :: l :: rest := woorden then
    let leden ← (l.splitOn ",").mapM fun x => match x.toNat? with
      | some n => pure n
      | none => throw s!"geen lid: {x}"
    b := { b with leden }; woorden := rest
  if let "onder" :: l :: rest := woorden then
    let onder ← (l.splitOn ",").mapM fun x => match x.toList with
      | [c] => pure c
      | _ => throw s!"geen onderdeel: {x}"
    b := { b with onder }; woorden := rest
  unless woorden.isEmpty do throw s!"niet begrepen: {woorden} in {s}"
  return b

def nummerTerm (n : Nummer) : MacroM Term := do
  let xs := n.sleutel.toArray.map (Syntax.mkNatLit ·)
  `((⟨[$xs,*]⟩ : Nummer))

def optieTerm : Option Term → MacroM Term
  | none => `(none)
  | some t => `(some $t)

def bepalingTerm (b : Bepaling) : MacroM Term := do
  let van ← optieTerm (← b.van.mapM nummerTerm)
  let tot ← optieTerm (← b.tot.mapM nummerTerm)
  let leden := b.leden.toArray.map (Syntax.mkNatLit ·)
  let onder := b.onder.toArray.map (Syntax.mkCharLit ·)
  let voorwaarde ← optieTerm (b.voorwaarde.map (Syntax.mkStrLit ·))
  `((⟨$van, $tot, [$leden,*], [$onder,*], $voorwaarde⟩ : Bepaling))

end Notatie

/-- `nr!"9.3a.3"`: een artikelnummer. -/
macro:max "nr!" s:str : term => do
  match Notatie.leesNummer s.getString with
  | .ok n => Notatie.nummerTerm ⟨n⟩
  | .error e => Lean.Macro.throwErrorAt s e

/-- `bepalingen!"4 lid 1; 21; 25 t/m 35"`: een lijst bepalingen, zie de toelichting bovenaan. -/
macro:max "bepalingen!" s:str : term => do
  let mut uit : Array Lean.Term := #[]
  for t in s.getString.splitOn "; " do
    match Notatie.leesBepaling t with
    | .ok b => uit := uit.push (← Notatie.bepalingTerm b)
    | .error e => Lean.Macro.throwErrorAt s e
  `([$uit,*])

/-- Valt artikel `a`, lid `l`, onderdeel `o` onder deze bepaling? Is de vermelding beperkt tot een lid of
onderdeel, dan moet dat bekend zijn. Een vermelding zonder artikelnummer kan elk artikel betreffen; daar
beslist de voorwaarde. -/
def Bepaling.omvat (b : Bepaling) (a : Nummer) (l : Option Nat) (o : Option Char) : Bool :=
  (match b.van, b.tot with
    | none, _ => true
    | some v, none => a == v
    | some v, some t => v.le a && a.le t) &&
  (b.leden.isEmpty || l.any b.leden.contains) && (b.onder.isEmpty || o.any b.onder.contains)

-- De nummering: 10.10 komt na 10.9, 10.10a na 10.10, en 15a ligt tussen 12 en 19.
example : nr!"10.9".le nr!"10.10" = true ∧ nr!"10.10a".le nr!"10.10" = false ∧
    nr!"12".le nr!"15a" = true ∧ nr!"19a".le nr!"19" = false ∧ nr!"24al".le nr!"24b" = true := by decide

example : bepalingen!"4 lid 1; 25 t/m 35; 5.1 lid 2 onder b,c; * (krachtens hoofdstuk 4)" =
    [⟨some ⟨[4, 0]⟩, none, [1], [], none⟩, ⟨some ⟨[25, 0]⟩, some ⟨[35, 0]⟩, [], [], none⟩,
      ⟨some ⟨[5, 0, 1, 0]⟩, none, [2], ['b', 'c'], none⟩,
      ⟨none, none, [], [], some "krachtens hoofdstuk 4"⟩] := by decide

end Wetgeving.WetEconomischeDelicten
