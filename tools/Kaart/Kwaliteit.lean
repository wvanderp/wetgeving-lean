import Kaart.Graaf

/-!
De kwaliteit: doen de regels mee, of staan zij los naast elkaar?

`kwaliteit.txt` bewaart per regeling de stand. `controleer` weigert een stand die slechter is, zodat iedere
wijziging de verbanden in stand houdt of verbetert.
-/

namespace Kaart

open Lean Wetgeving System

/-! ## De stand per regeling -/

structure Stand where
  regels : Nat := 0
  los : Nat := 0
  /-- Eisen waarvan de andere bepaling al in Lean staat, maar die nog niet zijn gekoppeld. -/
  ongekoppeld : Nat := 0
  deriving Inhabited, BEq

abbrev Standen := Std.HashMap String Stand

def Kaart.standen (k : Kaart) : Standen := Id.run do
  let mut r : Standen := {}
  for x in k.regels do
    let s := r.getD x.sleutel {}
    r := r.insert x.sleutel { s with regels := s.regels + 1, los := s.los + (if x.los then 1 else 0) }
  for e in k.eisen do
    if e.status == .beschikbaar then
      let s := r.getD e.van {}
      r := r.insert e.van { s with ongekoppeld := s.ongekoppeld + 1 }
  return r

def standBestand : FilePath := "kwaliteit.txt"

def standKop : String := "# Bijgewerkt door `lake exe wetgeving kwaliteit --bijwerk`. Per regeling: regels, losse regels en
# koppelingen die al kunnen maar nog ontbreken. De laatste twee gaan alleen omlaag; van nieuwe regels mag
# hooguit een vijfde los staan. Moet een getal toch omhoog, wijzig het dan met de hand en zeg in de commit waarom.
"

def standTekst (s : Standen) : String :=
  standKop ++ String.join ((s.toArray.qsort (·.1 < ·.1)).toList.map fun (n, x) =>
    s!"{n} {x.regels} {x.los} {x.ongekoppeld}\n")

def leesStanden : IO Standen := do
  unless ← standBestand.pathExists do return {}
  let mut r : Standen := {}
  for l in ← IO.FS.lines standBestand do
    if l.startsWith "#" || l.trimAscii.isEmpty then continue
    match (l.splitOn " ").filter (· != "") with
    | [n, a, b, c] =>
      let some a := a.toNat? | throw <| IO.userError s!"{standBestand}: onleesbaar: {l}"
      let some b := b.toNat? | throw <| IO.userError s!"{standBestand}: onleesbaar: {l}"
      let some c := c.toNat? | throw <| IO.userError s!"{standBestand}: onleesbaar: {l}"
      r := r.insert n ⟨a, b, c⟩
    | _ => throw <| IO.userError s!"{standBestand}: onleesbaar: {l}"
  return r

/-- Wat er slechter is dan de bewaarde stand. Een nieuwe regeling begint op nul. -/
def verslechterd (oud nieuw : Standen) : Array String := Id.run do
  let mut f := #[]
  for (n, x) in nieuw.toArray.qsort (·.1 < ·.1) do
    let o := oud.getD n {}
    let mag := o.los + (x.regels - o.regels) / 5
    if x.los > mag then
      f := f.push s!"{n}: losse regels: {x.los}, hooguit {mag}; zie `lake exe wetgeving verbeter {n}`"
    if x.ongekoppeld > o.ongekoppeld then
      f := f.push s!"{n}: ontbrekende koppelingen met een bepaling die er al is: {x.ongekoppeld}, hooguit {o.ongekoppeld}; zie `lake exe wetgeving verbeter {n}`"
  return f

def controleerStand (k : Kaart) : IO (Array String) := do
  unless ← standBestand.pathExists do return #[s!"{standBestand} ontbreekt"]
  let oud ← leesStanden
  let nieuw := k.standen
  let f := verslechterd oud nieuw
  if f.isEmpty && standTekst oud != standTekst nieuw then
    return #[s!"{standBestand} is verouderd; draai `lake exe wetgeving kwaliteit --bijwerk`"]
  return f

/-! ## Bewijzen zonder extra aannames -/

def isEigen (module : Name) : Bool := [`Basis, `Bronnen, `Wetgeving, `Rechtspraak, `Bekendmakingen].contains module.getRoot

def standaardAxiomas : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Declaraties die rechtstreeks een ander axioma gebruiken: `sorry`, `native_decide` of een eigen `axiom`. De
bibliotheek van Lean zelf vertrouwen we. Een `example` bewaart Lean niet; daarvoor zoekt de CI in de tekst. -/
def Kaart.axiomas (k : Kaart) : Array (Name × Name) := Id.run do
  let env := k.env
  let mut r := #[]
  for h : i in [0:env.header.moduleData.size] do
    unless isEigen env.header.moduleNames[i]! do continue
    for c in env.header.moduleData[i].constNames do
      let some ci := env.find? c | continue
      if ci matches .axiomInfo _ then r := r.push (c, c)
      for d in ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] do
        if (env.find? d) matches some (.axiomInfo _) && !standaardAxiomas.contains d then r := r.push (c, d)
  return r

/-! ## Namen in de documentatie -/

def isNaamteken (c : Char) : Bool := c.isAlphanum || c == '_' || c == '.' || c == '\''

/-- Lijkt op een naam uit Lean van een regel: een onderdeel begint met `art` en een cijfer. -/
def isRegelnaam (s : String) : Bool :=
  !s.isEmpty && s.all isNaamteken && !s.endsWith ".lean" && (s.splitOn ".").any fun d =>
    (d.startsWith "art" || d.startsWith "Art") && ((d.drop 3).toString.toList.head?.map (·.isDigit)).getD false

partial def markdownOnder (dir : FilePath) : IO (Array FilePath) := do
  let mut r := #[]
  for e in ← dir.readDir do
    if e.fileName.startsWith "." then continue
    if ← e.path.isDir then r := r ++ (← markdownOnder e.path)
    else if e.path.extension == some "md" then r := r.push e.path
  return r

/-- Regelnamen tussen backticks in `.md`-bestanden die niet in Lean bestaan. -/
def Kaart.dodeNamen (k : Kaart) : IO (Array String) := do
  -- elke naam met al haar staarten: `A.b.c`, `b.c` en `c`
  let mut namen : Std.HashSet String := {}
  for h : i in [0:k.env.header.moduleData.size] do
    unless isEigen k.env.header.moduleNames[i]! do continue
    for c in k.env.header.moduleData[i].constNames do
      if c.isInternalDetail then continue
      let mut delen := c.toString.splitOn "."
      while !delen.isEmpty do
        namen := namen.insert (".".intercalate delen)
        delen := delen.tail
  let mut f := #[]
  let mut paden := (← ("." : FilePath).readDir).filterMap fun e =>
    if e.path.extension == some "md" then some (e.fileName : FilePath) else none
  for d in ["Wetgeving", "Bronnen", "Rechtspraak", "Bekendmakingen"] do paden := paden ++ (← markdownOnder d)
  for p in paden do
    let stukken := ((← IO.FS.readFile p).splitOn "`").toArray
    for h : j in [0:stukken.size] do
      if j % 2 == 1 && isRegelnaam stukken[j] && !namen.contains stukken[j] then
        f := f.push s!"{p}: `{stukken[j]}` bestaat niet in Lean"
  return f

/-! ## Wat het eerst beter kan -/

/-- Stellingen die in hun naam een andere regeling noemen, terwijl hun uitspraak daar niet over gaat. -/
def Kaart.loosBeroep (k : Kaart) : Array (Stelling × String) := Id.run do
  let sleutels := (k.mappen.filter (·.sleutel.length > 5)).map (·.sleutel)
  let mut r := #[]
  for s in k.stellingen do
    let naam := s.naam.getString!.toLower
    for l in sleutels do
      if l != s.sleutel && (naam.splitOn l.toLower).length > 1 && !s.over.contains l then r := r.push (s, l)
  return r

def procent (a b : Nat) : String := if b == 0 then "0%" else s!"{a * 100 / b}%"

def kwaliteit (k : Kaart) : IO Unit := do
  let rijen := k.standen.toArray.qsort fun a b => a.2.los + a.2.ongekoppeld > b.2.los + b.2.ongekoppeld ||
    (a.2.los + a.2.ongekoppeld == b.2.los + b.2.ongekoppeld && a.1 < b.1)
  for (n, x) in rijen do
    IO.println s!"{n}: {x.los} van {x.regels} regels los ({procent x.los x.regels}), te koppelen: {x.ongekoppeld}"
  let t := rijen.foldl (init := ({} : Stand)) fun t (_, x) =>
    ⟨t.regels + x.regels, t.los + x.los, t.ongekoppeld + x.ongekoppeld⟩
  let meer := (k.stellingen.filter (·.over.size > 1)).size
  IO.println s!"\nSamen {t.los} van {t.regels} regels los ({procent t.los t.regels}), te koppelen: {t.ongekoppeld}."
  IO.println s!"{k.stellingen.size} stellingen, waarvan {meer} over meer dan één regeling."

def toonVerbeter (k : Kaart) (s : String) (maximum : Option Nat) : IO Unit := do
  let kap (as : Array String) : IO Unit := do
    for a in as.extract 0 (maximum.getD as.size) do IO.println s!"  {a}"
    if let some m := maximum then
      if as.size > m then IO.println s!"  … en nog {as.size - m}"
  let es := k.eisen.filter fun e => e.van == s && e.status == .beschikbaar
  unless es.isEmpty do
    IO.println s!"{s}: koppel, of bewijs hoe de twee zich verhouden"
    kap (es.map fun e => s!"{e.v.door} met {e.doelTekst}: {e.v.reden}")
  let ls := k.loosBeroep.filter (·.1.sleutel == s)
  unless ls.isEmpty do
    IO.println s!"{s}: de naam noemt een regeling waar de uitspraak niet over gaat"
    kap (ls.map fun (t, l) => s!"{t.naam}: {l}")
  let rs := (k.regels.filter fun r => r.sleutel == s && r.los).qsort fun a b => a.naam.toString < b.naam.toString
  unless rs.isEmpty do
    IO.println s!"{s}: losse regels, nergens gebruikt en in geen stelling"
    kap (rs.map fun r => s!"{r.naam} (art. {", ".intercalate r.artikelen.toList.eraseDups})")

/-- Zonder regeling: de regelingen waar het meest te winnen is, met de eerste punten van elk. -/
def verbeter (k : Kaart) : Option String → IO Unit
  | some s => do
    toonVerbeter k s none
    let x := k.standen.getD s {}
    if x.los + x.ongekoppeld == 0 then IO.println s!"{s}: alle regels doen mee."
  | none => do
    let beste := (k.standen.toArray.filter fun x => x.2.los + x.2.ongekoppeld > 0).qsort fun a b =>
      a.2.ongekoppeld > b.2.ongekoppeld || (a.2.ongekoppeld == b.2.ongekoppeld &&
        (a.2.los > b.2.los || (a.2.los == b.2.los && a.1 < b.1)))
    for (n, _) in beste.extract 0 5 do
      toonVerbeter k n (some 5)
      IO.println ""
    IO.println "Alles van één regeling: lake exe wetgeving verbeter <regeling>"

def werkStandBij (k : Kaart) : IO UInt32 := do
  let nieuw := k.standen
  -- zonder bestand is er nog niets om mee te vergelijken
  let f ← if ← standBestand.pathExists then pure (verslechterd (← leesStanden) nieuw) else pure #[]
  unless f.isEmpty do
    for r in f do IO.eprintln r
    return 1
  IO.FS.writeFile standBestand (standTekst nieuw)
  IO.println s!"Bijgewerkt: {standBestand}"
  return 0

end Kaart
