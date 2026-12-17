import Lean

/-!
# Formele afhankelijkheden tussen regelingen

`lake exe afhankelijkheden` laadt de gebouwde modules van de APV en `wetgeving/` en
loopt alle declaraties langs. Gebruikt een declaratie uit regeling A (type of definitie)
een constante uit regeling B ≠ A, dan is dat een formele afhankelijkheid A → B.

* Regeling: `ApvNissewaard.*` is `APV`; `wetgeving.<Map>.*` is `<Map>`; `wetgeving.Basis`
  telt niet als regeling.
* Artikel: het eerste naamdeel van achteren dat de vorm `art<h>_<n>[a-z]` heeft,
  zoals `art4_20b_beschikking` ↦ `4:20b`, of `art<n>[a-z]` bij doorlopende nummering,
  zoals `art151b_…` ↦ `151b`.

De uitvoer is JSON op stdout; `tools/wetgeving.py graaf` voegt die samen met de geplande
verwijzingen uit de README's.
-/

open Lean

def regelingVan (m : Name) : Option String :=
  match m.components.map (·.toString) with
  | "ApvNissewaard" :: _ => some "APV"
  | "wetgeving" :: "Basis" :: _ => none
  | "wetgeving" :: w :: _ => some w
  | _ => none

/-- Cijfers met een achtervoegsel van hooguit twee kleine letters (`20b`, `151d`), mits
daarna `_` of het einde volgt. Geeft het nummer en de rest. -/
def nummer (cs : List Char) : Option (List Char × List Char) := do
  let d := cs.takeWhile Char.isDigit
  guard (!d.isEmpty)
  let r := cs.drop d.length
  let suf := r.takeWhile Char.isLower
  let rest := r.drop suf.length
  if suf.length ≤ 2 && (rest.isEmpty || rest.head? == some '_') then
    return (d ++ suf, rest)
  else
    return (d, r)

/-- `art4_20b_…` ↦ `4:20b` (hoofdstuknummering), `art151b_…` ↦ `151b` (doorlopend). -/
def artikelUitTekens (cs : List Char) : Option String := do
  guard (cs.take 3 == "art".toList || cs.take 3 == "Art".toList)
  let (h, r) ← nummer (cs.drop 3)
  match r with
  | '_' :: r' =>
    match nummer r' with
    | some (n, _) => return String.ofList h ++ ":" ++ String.ofList n
    | none => return String.ofList h
  | _ => return String.ofList h

/-- Zoekt ook binnen samengestelde namen, zoals `instDecidablePredPlaatsArt1_1_openbarePlaats`. -/
def artikelUitDeel (s : String) : Option String :=
  let cs := s.toList
  (List.range cs.length).findSome? fun i =>
    let r := cs.drop i
    if i == 0 || r.head? == some 'A' then artikelUitTekens r else none

def artikelVan (n : Name) : Option String :=
  (n.components.reverse.filterMap fun c => artikelUitDeel c.toString).head?

structure Rand where
  van : String
  vanArt : Option String
  naar : String
  naarArt : Option String
  deriving BEq, Hashable

def optJson : Option String → Json
  | some s => Json.str s
  | none => Json.null

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `ApvNissewaard }, { module := `wetgeving }] {}
  let mods := env.header.moduleNames
  let modVan (c : Name) : Option Name := (env.getModuleIdxFor? c).map fun i => mods[i.toNat]!
  let mut randen : Std.HashMap Rand (Name × Nat) := {}
  for i in [0:mods.size] do
    let some van := regelingVan mods[i]! | continue
    for c in env.header.moduleData[i]!.constNames do
      -- Hulpdeclaraties (`f.eq_1`, `f.match_1`) die hier voor een constante uit een andere
      -- regeling zijn aangemaakt, horen bij die constante.
      if let some m := modVan c.getPrefix then
        if regelingVan m != some van then continue
      let some ci := env.find? c | continue
      let gebruikt := ci.type.foldConsts #[] fun d acc => acc.push d
      let gebruikt := match ci.value? (allowOpaque := true) with
        | some v => v.foldConsts gebruikt fun d acc => acc.push d
        | none => gebruikt
      for d in gebruikt do
        let some m := modVan d | continue
        let some naar := regelingVan m | continue
        if naar == van then continue
        let r : Rand := ⟨van, artikelVan c, naar, artikelVan d⟩
        randen := randen.insert r (match randen[r]? with
          | some (v, k) => (v, k + 1)
          | none => (c, 1))
  let arr := randen.toArray.map fun (r, (voorbeeld, k)) => Json.mkObj
    [("van", r.van), ("vanArtikel", optJson r.vanArt), ("naar", r.naar),
     ("naarArtikel", optJson r.naarArt), ("voorbeeld", toString voorbeeld), ("aantal", k)]
  IO.println (Json.arr arr).compress
  return 0
