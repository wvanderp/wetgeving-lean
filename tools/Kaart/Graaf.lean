import Kaart.Bestanden
import Basis.Verwijzing

/-!
De afhankelijkheden, gelezen uit de gecompileerde modules.

Een regel *gebruikt* een andere als Lean de constante in zijn definitie ziet. Stellingen tellen niet
mee: zij zeggen iets over regels, maar zijn zelf geen recht. Een declaratie zonder `@[artikel]` hoort
bij de getagde declaratie waarvan zij een onderdeel is (`Art7_Feiten.som` bij `Art7_Feiten`); anders
kijkt de kaart erdoorheen naar wat zij op haar beurt gebruikt.
-/

namespace Kaart

open Lean Wetgeving

/-- Een plek in de kaart: een regeling, eventueel een artikel daarvan. -/
structure Plek where
  sleutel : String
  artikel : Option String := none
  deriving BEq, Hashable, Inhabited

def Plek.toont (p : Plek) : String :=
  match p.artikel with | some a => s!"{p.sleutel} {a}" | none => p.sleutel

inductive Status where | open_ | beschikbaar | gekoppeld
  deriving BEq, Inhabited

def Status.toont : Status → String
  | .open_ => "open" | .beschikbaar => "beschikbaar" | .gekoppeld => "gekoppeld"

structure Eis where
  v : Vereiste
  /-- De regeling van de declaratie die iets nodig heeft. -/
  van : String
  /-- De artikelen van de declaratie. -/
  vanArtikelen : Array String
  status : Status
  deriving Inhabited

def Eis.doel (e : Eis) : Plek := ⟨e.v.regeling, e.v.plaats.map (·.artikel)⟩
def Eis.doelTekst (e : Eis) : String :=
  e.doel.toont ++ (match e.v.plaats.bind (·.lid) with | some l => s!" lid {l}" | none => "")

abbrev Kanten := Std.HashMap Plek (Std.HashSet Plek)

structure Kaart where
  mappen : Array Map
  gegevens : Std.HashMap String Regelingsgegevens
  lijsten : Std.HashMap String Artikellijst
  /-- Artikelen per regeling met een regel in Lean. -/
  artikelen : Std.HashMap String (Std.HashSet String)
  /-- Tags die niet in de officiële lijst staan. -/
  onbekend : Array (Name × Plek)
  /-- Kanten tussen regelingen (`artikel := none`). -/
  regelingen : Kanten
  /-- Kanten tussen artikelen; het doel heeft geen artikel als de gebruikte declaratie er geen heeft. -/
  artikelkanten : Kanten
  eisen : Array Eis
  /-- Imports die niet mogen: van een hogere laag naar de gemeente, of van een regeling naar een uitspraak. -/
  omgekeerd : Array (String × String)
  deriving Inhabited

def voegToe (k : Kanten) (a b : Plek) : Kanten :=
  if a == b then k else k.insert a ((k.getD a {}).insert b)

unsafe def laad (mappen : Array Map) : IO Kaart := do
  enableInitializersExecution
  initSearchPath (← findSysroot) [".lake/build/lib/lean"]
  let env ← try importModules (#[{ module := `Wetgeving }] ++ (mappen.filter (·.hoofd != "Regeling")).map fun m => { module := m.module.toName }) {} (loadExts := true)
    catch e => throw <| IO.userError s!"{e}\nBouw eerst het project: lake build"
  -- module → regeling
  let mut eigenaar : Array (Option String) := Array.replicate env.header.moduleNames.size none
  let mut laagVan : Std.HashMap String String := {}
  let perPad : Std.HashMap String String := .ofList (mappen.map fun m => (".".intercalate m.delen.toList, m.sleutel)).toList
  for m in mappen do laagVan := laagVan.insert m.sleutel m.laag
  for h : i in [0:env.header.moduleNames.size] do
    let mut n := env.header.moduleNames[i]
    while !n.isAnonymous do
      if let some s := perPad[n.toString]? then eigenaar := eigenaar.set! i (some s); break
      n := n.getPrefix
  let regelingVan (c : Name) : Option String := (env.getModuleIdxFor? c).bind fun i => eigenaar[i.toNat]!
  -- gegevens
  let mut gegevens := {}
  for m in mappen do
    let c := (env.header.moduleNames.findIdx? (·.toString == m.module)).bind fun i =>
      env.header.moduleData[i]!.constNames.find? fun c => c.getString! == "regeling" || c.getString! == "uitspraak"
    if let some c := c then
      match env.evalConstCheck Regelingsgegevens {} ``Regelingsgegevens c with
      | .ok g => gegevens := gegevens.insert m.sleutel g
      | .error e => throw <| IO.userError s!"{c}: {e}"
  let mut lijsten := {}
  for m in mappen do lijsten := lijsten.insert m.sleutel (← m.artikellijst)
  -- tags
  let regels := kaartExt.getState env
  let mut tags : Std.HashMap Name (Array Vindplaats) := {}
  let mut artikelen : Std.HashMap String (Std.HashSet String) := {}
  let mut onbekend := #[]
  for r in regels do
    if let .artikel t := r then
      tags := tags.insert t.decl ((tags.getD t.decl #[]).push t.plaats)
      if let some s := regelingVan t.decl then
        artikelen := artikelen.insert s ((artikelen.getD s {}).insert t.plaats.artikel)
        if let some l := lijsten[s]? then
          unless l.kent t.plaats.artikel do onbekend := onbekend.push (t.decl, ⟨s, t.plaats.artikel⟩)
  let tagsVan (c : Name) : Array Vindplaats := Id.run do
    let mut n := c
    while !n.isAnonymous do
      if let some t := tags[n]? then return t
      n := n.getPrefix
    return #[]
  -- wat een constante gebruikt, alleen binnen het project; met constructors en velden
  let gebruikt (c : Name) : Array Name :=
    match env.find? c with
    | none => #[]
    | some ci =>
      let basis := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
      let meer := match ci with
        | .inductInfo i => i.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[]
        | .ctorInfo i => #[i.induct]
        | _ => #[]
      (basis ++ meer).filter fun d => d != c && (regelingVan d).isSome
  let isStelling (c : Name) : Bool := match env.find? c with | some (.thmInfo _) => true | _ => false
  -- directe kanten en, per constante, de eerste getagde of vreemde declaraties
  let mut regelingen : Kanten := {}
  let mut artikelkanten : Kanten := {}
  for h : i in [0:env.header.moduleData.size] do
    let some s := eigenaar[i]! | continue
    for c in env.header.moduleData[i].constNames do
      if isStelling c || c.isInternalDetail then continue
      let mijn := tagsVan c
      -- loop door ongetagde declaraties van dezelfde regeling heen
      let mut gezien : NameSet := {}
      let mut stapel := gebruikt c
      while !stapel.isEmpty do
        let d := stapel.back!
        stapel := stapel.pop
        if gezien.contains d then continue
        gezien := gezien.insert d
        let some sd := regelingVan d | continue
        let td := tagsVan d
        if sd != s then regelingen := voegToe regelingen ⟨s, none⟩ ⟨sd, none⟩
        if sd == s && td.isEmpty then
          unless mijn.isEmpty do stapel := stapel ++ gebruikt d
        for a in mijn do
          let van : Plek := ⟨s, some a.artikel⟩
          if td.isEmpty then
            if sd != s then artikelkanten := voegToe artikelkanten van ⟨sd, none⟩
          else for b in td do artikelkanten := voegToe artikelkanten van ⟨sd, some b.artikel⟩
  -- vereisten
  let mut eisen := #[]
  for r in regels do
    if let .vereist v := r then
      let past (d : Name) : Bool := regelingVan d == some v.regeling && match v.plaats with
        | none => true
        | some p => (tagsVan d).any fun t => t.artikel == p.artikel &&
            (p.lid.isNone || t.lid.isNone || t.lid == p.lid)
      let bestaat : Bool := match v.plaats with
        | none => (artikelen.getD v.regeling {}).size > 0
        | some p => regels.any fun
          | .artikel t => regelingVan t.decl == some v.regeling && t.plaats.artikel == p.artikel &&
              (p.lid.isNone || t.plaats.lid.isNone || t.plaats.lid == p.lid)
          | _ => false
      let mut raak := false
      let mut gezien : NameSet := {}
      let mut stapel := #[v.door]
      while !stapel.isEmpty && !raak do
        let d := stapel.back!
        stapel := stapel.pop
        if gezien.contains d then continue
        gezien := gezien.insert d
        if past d then raak := true
        stapel := stapel ++ gebruikt d
      let van := (regelingVan v.door).getD "?"
      eisen := eisen.push {
        v, van, vanArtikelen := (tagsVan v.door).map (·.artikel)
        status := if raak then .gekoppeld else if bestaat then .beschikbaar else .open_ }
  -- een hogere laag mag niet op een lagere steunen, en geen regeling op een uitspraak
  let mut omgekeerd := #[]
  for h : i in [0:env.header.moduleData.size] do
    let some s := eigenaar[i]! | continue
    let laag := laagVan.getD s ""
    for imp in env.header.moduleData[i].imports do
      if (!["Gemeente", "Rechtspraak"].contains laag && (`Wetgeving.Gemeente).isPrefixOf imp.module) ||
          (laag != "Rechtspraak" && (`Rechtspraak).isPrefixOf imp.module) then
        omgekeerd := omgekeerd.push (env.header.moduleNames[i]!.toString, imp.module.toString)
  return { mappen, gegevens, lijsten, artikelen, onbekend, regelingen, artikelkanten, eisen, omgekeerd }

/-- De kanten andersom. -/
def omkeren (k : Kanten) : Kanten :=
  k.fold (init := {}) fun r a bs => bs.fold (init := r) fun r b => voegToe r b a

/-- Kanten tussen regelingen, met de nog niet gekoppelde eisen erbij. -/
def Kaart.metEisen (k : Kaart) : Kanten :=
  k.eisen.foldl (init := k.regelingen) fun r e => voegToe r ⟨e.van, none⟩ ⟨e.v.regeling, none⟩

/-- Alles wat vanaf `start` bereikbaar is, zonder `start` zelf tenzij er een kring is. -/
def bereik (k : Kanten) (start : Plek) : Std.HashSet Plek := Id.run do
  let mut r : Std.HashSet Plek := {}
  let mut stapel := (k.getD start {}).toArray
  while !stapel.isEmpty do
    let p := stapel.back!
    stapel := stapel.pop
    if r.contains p then continue
    r := r.insert p
    stapel := stapel ++ (k.getD p {}).toArray
  return r

/-- Groepen die elkaar over en weer nodig hebben, in de volgorde waarin men ze kan uitwerken:
eerst wat niets anders nodig heeft. -/
def volgorde (k : Kanten) (ps : Array Plek) : Array (Array Plek) := Id.run do
  let b : Std.HashMap Plek (Std.HashSet Plek) := .ofList (ps.map fun p => (p, bereik k p)).toList
  let mut klaar : Std.HashSet Plek := {}
  let mut r := #[]
  for p in ps.qsort fun a c => (b.getD a {}).size < (b.getD c {}).size ||
      ((b.getD a {}).size == (b.getD c {}).size && a.toont < c.toont) do
    if klaar.contains p then continue
    let groep := ps.filter fun q => q == p || ((b.getD p {}).contains q && (b.getD q {}).contains p)
    for q in groep do klaar := klaar.insert q
    r := r.push groep
  return r

end Kaart
