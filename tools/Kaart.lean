import Kaart.Verwijzingen

/-!
# `lake exe wetgeving`

Laat zien welke regeling nodig is om een andere uit te werken. Zie `hulp` hieronder of `CONTRIBUTING.md`.
-/

namespace Kaart

open Lean Wetgeving

def hulp : String := "lake exe wetgeving <opdracht>

Vragen aan de kaart (bouw eerst: lake build)
  nodig <regeling> [artikel]          wat deze regeling of dit artikel nodig heeft, en in welke volgorde
  gebruikt-door <regeling> [artikel]  wat van deze regeling of dit artikel afhangt
  volgende                            wat nog ontbreekt, het meest gevraagde eerst
  dekking [regeling]                  hoeveel artikelen een regel in Lean hebben
  kwaliteit                           hoeveel regels los staan en welke koppelingen ontbreken, per regeling
  verbeter [regeling]                 wat je nu kunt koppelen of met een stelling kunt vastleggen
  vermeldingen [regeling]             regels die een andere regeling noemen zonder koppeling of `vereist`
  verwijzingen [regeling]             verwijzingen in de wettekst die niet kloppen, en wat is bedoeld
  zonder-label [regeling]             definities die een artikel noemen, maar geen `@[artikel]` hebben
  ministeries --tekening              de stamboom van de ministeries, als Mermaid in Markdown
  ministeries --json                  ministeries, taken en besluiten als JSON

Onderhoud
  sync [--check]                      werk de importlijsten bij (Regeling.lean, Bron.lean, Wetgeving.lean)
  kwaliteit --bijwerk                 leg de nieuwe stand vast in kwaliteit.txt
  labels                              elk artikel met een `@[artikel]`, per regel `<regeling> <artikel>`
  ministeries --bijwerk               schrijf de stamboom en de JSON opnieuw in Bronnen/Ministeries
  controleer                          controleer de opzet, de bewijzen en de stand van het project
  nieuw <laag>/<Sleutel> \"<naam>\" [id]  maak de map van een regeling, bijvoorbeeld
                                      nieuw Rijk/Paspoortwet \"Paspoortwet\" BWBR0005212"

def fout (s : String) : IO α := throw <| IO.userError s

/-- Artikelnummers op volgorde: `2:9` voor `2:10`, `5` voor `5a`. -/
def artikelsleutel (a : String) : List (Nat × String) :=
  (a.split fun c => c == ':' || c == '.' || c == ' ' || c == '#').toList.map fun s =>
    let s := s.toString
    let c := s.takeWhile (·.isDigit) |>.toString
    (c.toNat?.getD 0, s.drop c.length |>.toString)

partial def kleiner : List (Nat × String) → List (Nat × String) → Bool
  | [], [] => false
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => if a == b then kleiner as bs else a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

def sorteer (as : Array String) : Array String :=
  as.qsort fun a b => kleiner (artikelsleutel a) (artikelsleutel b)

def komma (as : Array String) : String := ", ".intercalate as.toList

/-- Wie iets nodig heeft: `Gemeentewet 151b`, of de declaratie als die geen artikel heeft. -/
def Eis.vanTekst (e : Eis) : String :=
  if e.vanArtikelen.isEmpty then s!"{e.van} ({e.v.door.getString!})" else s!"{e.van} {komma e.vanArtikelen}"

/-- Doelen per regeling: `Alcoholwet 1, 3, 4`. -/
def perRegeling (ps : Array Plek) : Array (String × Array String) :=
  let m : Std.HashMap String (Array String) := ps.foldl (init := {}) fun m p =>
    m.insert p.sleutel ((m.getD p.sleutel #[]) ++ p.artikel.toArray)
  (m.toArray.map fun (s, as) => (s, sorteer as)).qsort (·.1 < ·.1)

def toonGroepen (ps : Array Plek) (inspring : String := "  ") : IO Unit := do
  for (s, as) in perRegeling ps do
    IO.println s!"{inspring}{s}{if as.isEmpty then "" else " " ++ komma as}"

def Kaart.zoek (k : Kaart) (s : String) : IO Map := do
  if let some m := k.mappen.find? (·.sleutel == s) then return m
  let bijna := k.mappen.filter fun m => (m.sleutel.toLower.splitOn s.toLower).length > 1
  fout s!"Onbekende regeling {s}.{if bijna.isEmpty then "" else s!" Bedoel je {komma (bijna.map (·.sleutel))}?"}"

def Kaart.dekkingVan (k : Kaart) (s : String) : Nat × Option Nat :=
  let l := (k.lijsten.getD s {}).nummers
  let a := k.artikelen.getD s {}
  if l.isEmpty then (a.size, none) else ((l.filter a.contains).size, some l.size)

def dekkingTekst : Nat × Option Nat → String
  | (n, some m) => s!"{n} van {m}"
  | (n, none) => toString n

/-- ` — vervallen sinds …`, als `Regeling.lean` dat zegt. -/
def Kaart.vervallenTekst (k : Kaart) (s : String) : String :=
  match (k.gegevens.getD s default).vervallen with
  | some d => s!" — vervallen sinds {d}"
  | none => ""

def Kaart.toonEisen (k : Kaart) (keuze : Eis → Bool) : IO Unit := do
  let es := k.eisen.filter fun e => keuze e && e.status != .gekoppeld
  unless es.isEmpty do
    IO.println "\nNog te koppelen:"
    for e in es do
      let wie := if e.vanArtikelen.isEmpty then e.v.door.toString else komma e.vanArtikelen
      IO.println s!"  {e.doelTekst} ({e.status.toont}), voor {wie}: {e.v.reden}"

/-- Directe doelen van een regeling, met artikelen waar die bekend zijn. -/
def Kaart.direct (_ : Kaart) (s : String) (kanten : Kanten) : Array Plek :=
  kanten.fold (init := {}) (fun (r : Std.HashSet Plek) p qs =>
    if p.sleutel == s then qs.fold (init := r) fun r q => if q.sleutel == s then r else r.insert q else r)
    |>.toArray

def Kaart.controleerArtikel (k : Kaart) (s a : String) : IO Unit := do
  unless (k.lijsten.getD s {}).kent a do fout s!"{s} heeft geen artikel {a}."

def nodig (k : Kaart) (s : String) : Option String → IO Unit
  | none => do
    let m ← k.zoek s
    let naam := (k.gegevens.getD m.sleutel default).naam
    IO.println s!"{naam} ({dekkingTekst (k.dekkingVan s)} artikelen in Lean){k.vervallenTekst s}\n\nRekent rechtstreeks met:"
    toonGroepen (k.direct s k.regelingen ++ k.direct s k.artikelkanten)
    k.toonEisen (·.van == s)
    let ks := k.metEisen
    let alles := bereik ks ⟨s, none⟩
    IO.println s!"\nVolgorde om uit te werken ({alles.size} regelingen):"
    let mut i := 1
    for g in volgorde ks (alles.toArray.filter (·.sleutel != s)) do
      let kring := if g.size > 1 then "  (samen: zij verwijzen naar elkaar)" else ""
      IO.println s!"  {i}. {komma (g.map fun p => s!"{p.sleutel} [{dekkingTekst (k.dekkingVan p.sleutel)}]")}{kring}"
      i := i + 1
  | some a => do
    let _ ← k.zoek s
    k.controleerArtikel s a
    let start : Plek := ⟨s, some a⟩
    unless (k.artikelen.getD s {}).contains a do IO.println s!"{start.toont} staat nog niet in Lean."
    IO.println s!"{start.toont} rekent rechtstreeks met:"
    toonGroepen (k.artikelkanten.getD start {}).toArray
    k.toonEisen fun e => e.van == s && e.vanArtikelen.contains a
    IO.println "\nEn via die artikelen ook met:"
    let d := k.artikelkanten.getD start {}
    toonGroepen ((bereik k.artikelkanten start).toArray.filter fun p => !d.contains p && p != start)

def gebruiktDoor (k : Kaart) (s : String) (a : Option String) : IO Unit := do
  let _ ← k.zoek s
  if let some a := a then k.controleerArtikel s a
  let start : Plek := ⟨s, a⟩
  let terug := omkeren k.artikelkanten
  IO.println s!"{start.toont} wordt rechtstreeks gebruikt door:"
  match a with
  | some _ => toonGroepen (terug.getD start {}).toArray
  | none => toonGroepen (k.direct s (omkeren k.regelingen) ++ k.direct s terug)
  let es := k.eisen.filter fun e => e.status != .gekoppeld && e.v.regeling == s &&
    (a.isNone || e.v.plaats.map (·.artikel) == a)
  unless es.isEmpty do
    IO.println "\nEn is nodig voor:"
    for e in es do IO.println s!"  {e.vanTekst}: {e.v.reden}"
  if a.isNone then
    let alles := bereik (omkeren k.metEisen) start
    IO.println s!"\nIn totaal hangen {(alles.erase start).size} regelingen ervan af."

structure Ontbrekend where
  doel : String
  eisen : Array Eis
  gewicht : Nat

/-- Open en beschikbare eisen per bepaling. Het gewicht: hoeveel regelingen, direct of indirect, op de
vragende regelingen steunen. -/
def Kaart.ontbrekend (k : Kaart) : Array Ontbrekend := Id.run do
  let terug := omkeren k.metEisen
  let mut m : Std.HashMap String (Array Eis) := {}
  for e in k.eisen do
    if e.status != .gekoppeld then m := m.insert e.doelTekst ((m.getD e.doelTekst #[]).push e)
  let r := m.toArray.map fun (d, es) =>
    let b := es.foldl (init := ({} : Std.HashSet String)) fun b e =>
      (bereik terug ⟨e.van, none⟩).fold (init := b.insert e.van) fun b p => b.insert p.sleutel
    { doel := d, eisen := es, gewicht := b.size : Ontbrekend }
  return r.qsort fun a b => a.gewicht > b.gewicht || (a.gewicht == b.gewicht && a.doel < b.doel)

def volgende (k : Kaart) : IO Unit := do
  let os := k.ontbrekend
  if os.isEmpty then IO.println "Er staan geen open `vereist`-regels."
  for o in os do
    IO.println s!"{o.doel} ({o.eisen[0]!.status.toont}); afhankelijke regelingen: {o.gewicht}{k.vervallenTekst o.eisen[0]!.v.regeling}"
    for e in o.eisen do IO.println s!"    voor {e.vanTekst}: {e.v.reden}"

def dekking (k : Kaart) : Option String → IO Unit
  | some s => do
    let _ ← k.zoek s
    let l := (k.lijsten.getD s {}).nummers
    let a := k.artikelen.getD s {}
    IO.println s!"{s}: {dekkingTekst (k.dekkingVan s)} artikelen hebben een regel in Lean."
    IO.println s!"  In Lean: {komma (sorteer a.toArray)}"
    unless l.all a.contains do IO.println s!"  Nog niet: {komma (l.filter fun x => !a.contains x)}"
  | none => do
    let mut n := 0
    let mut t := 0
    for m in k.mappen do
      let d := k.dekkingVan m.sleutel
      if let some x := d.2 then n := n + d.1; t := t + x
      IO.println s!"{m.sleutel}: {dekkingTekst d}{k.vervallenTekst m.sleutel}"
    IO.println s!"\nSamen {n} van {t} artikelen, bij de regelingen met een officiële artikellijst."

/-- Wat Lean zelf aan labels kent; `tools/test_actualiteit.py` legt dit naast wat het script in de tekst leest. -/
def labels (k : Kaart) : IO Unit := do
  for m in k.mappen do
    if m.hoofd == "Regeling" then
      for a in sorteer (k.artikelen.getD m.sleutel {}).toArray do IO.println s!"{m.sleutel} {a}"

/-- Wetten waarvan het Staatsblad op 29 december 2026 niet online te vinden was, niet bij Officiële Bekendmakingen en
niet in de scans van de Koninklijke Bibliotheek. -/
def staatsbladNietOnline : List String := ["AlgemeneOuderdomswet", "AlgemeneWetInzakeRijksbelastingen"]

/-- Elke wet en elke algemene maatregel van bestuur noemt het Staatsblad, met een link. -/
def Kaart.controleerStaatsblad (k : Kaart) : Array String := Id.run do
  let mut f := #[]
  for m in k.mappen do
    let some g := k.gegevens[m.sleutel]? | continue
    unless m.hoofd == "Regeling" && g.soort.inStaatsblad do continue
    if g.staatsblad.isEmpty then
      f := f.push s!"{m.sleutel}: `staatsblad` ontbreekt in Regeling.lean; zie \"Link naar het Staatsblad\" in CONTRIBUTING.md"
    let zonder := g.staatsblad.any (·.link.isNone)
    for s in g.staatsblad do
      if s.link.isNone then
        unless staatsbladNietOnline.contains m.sleutel do f := f.push s!"{m.sleutel}: Stb. {s.jaar}, {s.nummer} heeft geen link"
      else unless s.linkKlopt do
        f := f.push s!"{m.sleutel}: de link bij Stb. {s.jaar}, {s.nummer} hoort {s.officieleLink} te zijn, of een scan op resolver.kb.nl"
    if staatsbladNietOnline.contains m.sleutel && !g.staatsblad.isEmpty && !zonder then
      f := f.push s!"{m.sleutel}: heeft een link naar het Staatsblad; haal haar uit `staatsbladNietOnline`"
  return f

def controleer (k : Kaart) : IO (Array String) := do
  let mut f := #[]
  for (p, _) in ← teSynchroniseren k.mappen do f := f.push s!"{p}: importlijst klopt niet; draai `lake exe wetgeving sync`"
  for dir in ["Wetgeving", "Bronnen", "Rechtspraak", "Bekendmakingen"] do
    for l in ← losseBestanden dir do f := f.push s!"{l}: staat niet in de map van een regeling, bron, uitspraak of bekendmaking"
  let mut namen : Std.HashSet String := {}
  for m in k.mappen do
    if namen.contains m.sleutel then f := f.push s!"{m.sleutel}: deze mapnaam komt twee keer voor"
    namen := namen.insert m.sleutel
    unless ← (m.pad / "README.md").pathExists do f := f.push s!"{m.pad}: README.md ontbreekt"
    unless k.gegevens.contains m.sleutel do f := f.push s!"{m.module}: `def {if m.hoofd == "Uitspraak" then "uitspraak" else if m.hoofd == "Bekendmaking" then "bekendmaking" else "regeling"}` ontbreekt"
    if m.modules.isEmpty && !k.eisen.any (·.v.regeling == m.sleutel) then
      f := f.push s!"{m.sleutel}: geen regels in Lean en geen enkele `vereist` vraagt erom"
  for (d, p) in k.onbekend do f := f.push s!"{d}: artikel {p.artikel.getD ""} staat niet in {p.sleutel}/bron/artikelen.txt"
  for e in k.eisen do
    if !namen.contains e.v.regeling then
      f := f.push s!"{e.v.door}: vereist {e.v.regeling}, maar die map bestaat niet; maak haar met `lake exe wetgeving nieuw`"
    else if let some p := e.v.plaats then
      unless (k.lijsten.getD e.v.regeling {}).kent p.artikel do
        f := f.push s!"{e.v.door}: vereist {e.doel.toont}, maar dat artikel bestaat niet"
    if e.van == e.v.regeling then f := f.push s!"{e.v.door}: `vereist` is voor een andere regeling"
  for (a, b) in k.omgekeerd do
    let regel := if (b.splitOn ".").contains "Scenarios" then "niets mag op een scenario steunen"
      else if b.startsWith "Rechtspraak" then "een regeling mag niet op een uitspraak steunen"
      else "een hogere regeling mag niet op een gemeentelijke steunen"
    f := f.push s!"{a}: importeert {b}, maar {regel}"
  for (c, a) in k.axiomas do f := f.push s!"{c}: steunt op {a}; geen `sorry`, `axiom` of `native_decide`"
  f := f ++ k.controleerStaatsblad ++ k.controleerVerwijzingen ++ (← k.dodeNamen) ++ (← controleerStand k)
  return f

def nieuw (pad naam : String) (id : Option String) : IO Unit := do
  let delen := #["Wetgeving"] ++ (pad.splitOn "/").toArray
  let m : Map := ⟨delen.back!, delen, "Regeling", #[]⟩
  unless ["Rijk", "Internationaal", "Europa", "Provincie", "Waterschap", "Gemeente"].contains m.laag && delen.size > 2 do
    fout "Geef <laag>/<Sleutel>, met als laag Rijk, Internationaal, Europa, Provincie, Waterschap of Gemeente."
  if ← m.pad.pathExists then fout s!"{m.pad} bestaat al."
  if (← alleMappen).any (·.sleutel == m.sleutel) then fout s!"De sleutel {m.sleutel} bestaat al."
  IO.FS.createDirAll m.pad
  let idRegel := match id with | some i => s!"\n  id := some \"{i}\"" | none => ""
  IO.FS.writeFile (m.pad / "Regeling.lean") s!"import Basis.Regeling

/-! # {naam} -/

namespace Wetgeving.{m.sleutel}

def regeling : Regelingsgegevens where
  naam := \"{naam}\"
  soort := .{if m.laag == "Rijk" then "wet" else if m.laag == "Europa" then "euVerordening" else if m.laag == "Internationaal" then "verdrag" else "verordening"}{idRegel}

end Wetgeving.{m.sleutel}
"
  IO.FS.writeFile (m.pad / "README.md") s!"# {naam}

Nog niet uitgewerkt; `lake exe wetgeving gebruikt-door {m.sleutel}` laat zien waarvoor deze regeling nodig is.
"
  for (p, t) in ← teSynchroniseren (← alleMappen) do IO.FS.writeFile p t
  IO.println s!"Gemaakt: {m.pad}. Controleer `soort` in Regeling.lean."

/-- De tekening en de gegevens van `Bronnen.Ministeries`, met het bestand waarin zij staan. -/
unsafe def ministerieUitvoer (env : Environment) : IO (Array (System.FilePath × String)) :=
  #[("STAMBOOM.md", `Bronnen.Ministeries.tekening), ("ministeries.json", `Bronnen.Ministeries.json)].mapM fun (f, c) =>
    match env.evalConstCheck String {} ``String c with
    | .ok s => return ("Bronnen/Ministeries/" ++ f, s)
    | .error e => fout s!"{c}: {e}"

unsafe def laadMinisteries : IO (Array (System.FilePath × String)) := do
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let env ← try importModules #[{ module := `Bronnen.Ministeries.H01.Uitvoer }] {} (loadExts := true)
    catch e => throw <| IO.userError s!"{e}\nBouw eerst het project: lake build"
  ministerieUitvoer env

/-- Welke van die bestanden niet meer bij de besluiten passen. -/
unsafe def verouderdeMinisteries (k : Kaart) : IO (Array String) := do
  let mut f := #[]
  for (p, t) in ← ministerieUitvoer k.env do
    unless (← p.pathExists) && (← IO.FS.readFile p) == t do
      f := f.push s!"{p} is verouderd; draai `lake exe wetgeving ministeries --bijwerk`"
  return f

/-- Schrijf bestanden weg, of meld met `--check` alleen dat zij verouderd zijn. -/
def werkBij (check : Bool) (bestanden : Array (System.FilePath × String)) : IO UInt32 := do
  for (p, t) in bestanden do
    if check then IO.eprintln s!"Verouderd: {p}" else
      IO.FS.writeFile p t
      IO.println s!"Bijgewerkt: {p}"
  return if check && !bestanden.isEmpty then 1 else 0

unsafe def voerUit : List String → IO UInt32
  | "sync" :: r => do werkBij (r == ["--check"]) (← teSynchroniseren (← alleMappen))
  | ["nieuw", p, n] => do nieuw p n none; return 0
  | ["nieuw", p, n, i] => do nieuw p n (some i); return 0
  | ["nodig", s] => do nodig (← laad (← alleMappen)) s none; return 0
  | ["nodig", s, a] => do nodig (← laad (← alleMappen)) s (some a); return 0
  | ["gebruikt-door", s] => do gebruiktDoor (← laad (← alleMappen)) s none; return 0
  | ["gebruikt-door", s, a] => do gebruiktDoor (← laad (← alleMappen)) s (some a); return 0
  | ["volgende"] => do volgende (← laad (← alleMappen)); return 0
  | ["dekking"] => do dekking (← laad (← alleMappen)) none; return 0
  | ["dekking", s] => do dekking (← laad (← alleMappen)) (some s); return 0
  | ["kwaliteit"] => do kwaliteit (← laad (← alleMappen)); return 0
  | ["kwaliteit", "--bijwerk"] => do werkStandBij (← laad (← alleMappen))
  | ["verbeter"] => do verbeter (← laad (← alleMappen)) none; return 0
  | ["verbeter", s] => do
    let k ← laad (← alleMappen)
    let _ ← k.zoek s
    verbeter k (some s)
    return 0
  | ["vermeldingen"] => do vermeldingen (← laad (← alleMappen)) none; return 0
  | ["vermeldingen", s] => do
    let k ← laad (← alleMappen)
    let _ ← k.zoek s
    vermeldingen k (some s)
    return 0
  | ["verwijzingen"] => do verwijzingen (← laad (← alleMappen)) none false; return 0
  | ["verwijzingen", "--kort"] => do verwijzingen (← laad (← alleMappen)) none true; return 0
  | ["verwijzingen", s] => do
    let k ← laad (← alleMappen)
    let _ ← k.zoek s
    verwijzingen k (some s) false
    return 0
  | ["zonder-label"] => do zonderLabel (← laad (← alleMappen)) none; return 0
  | ["zonder-label", s] => do
    let k ← laad (← alleMappen)
    let _ ← k.zoek s
    zonderLabel k (some s)
    return 0
  | ["ministeries", "--tekening"] => do IO.print ((← laadMinisteries)[0]!).2; return 0
  | ["ministeries", "--json"] => do IO.print ((← laadMinisteries)[1]!).2; return 0
  | ["ministeries", "--bijwerk"] => do werkBij false (← laadMinisteries)
  | ["labels"] => do labels (← laad (← alleMappen)); return 0
  | ["controleer"] => do
    let k ← laad (← alleMappen)
    let f := (← controleer k) ++ (← verouderdeMinisteries k)
    for r in f do IO.eprintln r
    if f.isEmpty then IO.println "In orde."
    return if f.isEmpty then 0 else 1
  | _ => do IO.println hulp; return 2

end Kaart

unsafe def main (args : List String) : IO UInt32 := do
  try Kaart.voerUit args catch e => IO.eprintln e.toString; return 1
