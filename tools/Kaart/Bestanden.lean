import Basis.Regeling

/-! De mappen van regelingen, bronnen en uitspraken, en de importlijsten die daaruit volgen. -/

namespace Kaart

open System

/-- Een map met een `Regeling.lean`, `Bron.lean`, `Uitspraak.lean` of `Bekendmaking.lean`. -/
structure Map where
  /-- Mapnaam, tegelijk de sleutel in `vereist`. -/
  sleutel : String
  /-- Pad als modulenaam: `#["Wetgeving", "Rijk", "Alcoholwet"]`. -/
  delen : Array String
  /-- `Regeling`, `Bron`, `Uitspraak` of `Bekendmaking`. -/
  hoofd : String
  /-- Modules in de map, zonder de hoofdmodule. -/
  modules : Array String
  deriving Inhabited

def Map.pad (m : Map) : FilePath := "/".intercalate m.delen.toList
def Map.module (m : Map) : String := ".".intercalate (m.delen.push m.hoofd).toList
def Map.laag (m : Map) : String :=
  match m.hoofd with | "Bron" => "Bronnen" | "Uitspraak" => "Rechtspraak" | "Bekendmaking" => "Bekendmakingen" | _ => m.delen.getD 1 ""

/-- De namen van het hoofdbestand in een map. -/
def hoofden : List String := ["Regeling", "Bron", "Uitspraak", "Bekendmaking"]

/-- Alle `.lean`-modules onder `dir`, met `pre` als modulevoorvoegsel. -/
partial def modulesOnder (dir : FilePath) (pre : String) : IO (Array String) := do
  let mut r := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then r := r ++ (← modulesOnder e.path s!"{pre}.{e.fileName}")
    else if e.path.extension == some "lean" then r := r.push s!"{pre}.{e.path.fileStem.get!}"
  return r.qsort (· < ·)

partial def zoekMappen (dir : FilePath) (delen : Array String) : IO (Array Map) := do
  for hoofd in hoofden do
    if ← (dir / s!"{hoofd}.lean").pathExists then
      let pre := ".".intercalate delen.toList
      let ms := (← modulesOnder dir pre).filter (· != s!"{pre}.{hoofd}")
      return #[⟨delen.back!, delen, hoofd, ms⟩]
  let mut r := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then r := r ++ (← zoekMappen e.path (delen.push e.fileName))
  return r

def alleMappen : IO (Array Map) := do
  let r := (← zoekMappen "Wetgeving" #["Wetgeving"]) ++ (← zoekMappen "Bronnen" #["Bronnen"]) ++
    (← zoekMappen "Rechtspraak" #["Rechtspraak"]) ++ (← zoekMappen "Bekendmakingen" #["Bekendmakingen"])
  return r.qsort (·.module < ·.module)

/-- `.lean`-bestanden die in geen enkele map van een regeling, bron, uitspraak of bekendmaking staan. -/
partial def losseBestanden (dir : FilePath) : IO (Array String) := do
  if ← hoofden.anyM fun h => (dir / s!"{h}.lean").pathExists then return #[]
  let mut r := #[]
  for e in ← dir.readDir do
    if ← e.path.isDir then r := r ++ (← losseBestanden e.path)
    else if e.path.extension == some "lean" then r := r.push e.path.toString
  return r

/-- Vervang de importregels bovenaan door `imports`. -/
def metImports (tekst : String) (imports : Array String) : String :=
  let rest := (tekst.splitOn "\n").dropWhile (·.startsWith "import ")
  "\n".intercalate ((imports.map (s!"import {·}")).toList ++ rest)

/-- De bestanden waarvan de importlijst niet klopt, met de juiste inhoud. -/
def teSynchroniseren (ms : Array Map) : IO (Array (FilePath × String)) := do
  let mut r := #[]
  let mut taken : Array (FilePath × Array String) := ms.map fun m =>
    (m.pad / s!"{m.hoofd}.lean", #["Basis.Regeling"] ++ m.modules)
  taken := taken.push ("Wetgeving.lean", (ms.filter (·.hoofd == "Regeling")).map (·.module))
  for (f, imports) in taken do
    let oud ← IO.FS.readFile f
    let nieuw := metImports oud imports
    if oud != nieuw then r := r.push (f, nieuw)
  return r

/-- De officiële artikelnummers uit `bron/artikelen.txt`: één per regel. `#` begint een toelichting;
`+22.` laat nummers met dat begin toe die niet in de officiële lijst staan en niet meetellen. -/
structure Artikellijst where
  nummers : Array String := #[]
  extra : Array String := #[]
  deriving Inhabited

def Artikellijst.kent (l : Artikellijst) (a : String) : Bool :=
  l.nummers.isEmpty || l.nummers.contains a || l.extra.any (a.startsWith ·)

def Map.artikellijst (m : Map) : IO Artikellijst := do
  let f := m.pad / "bron" / "artikelen.txt"
  unless ← f.pathExists do return {}
  let rs := ((← IO.FS.lines f).map (·.trimAscii.toString)).filter fun r => !r.isEmpty && !r.startsWith "#"
  let (e, n) := rs.partition (·.startsWith "+")
  return { nummers := n, extra := e.map (·.drop 1 |>.toString) }

end Kaart
