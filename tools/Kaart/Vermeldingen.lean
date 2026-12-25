import Kaart.Kwaliteit

/-!
Verbanden die alleen in de tekst staan.

De kaart ziet wat Lean ziet: een gebruikte definitie of een `vereist`. Noemt een docstring een andere regeling zonder
een van beide, dan ontbreekt er misschien een verband. Dit is een lijst om na te lopen, geen fout: een docstring mag
ook iets vergelijken.
-/

namespace Kaart

open Lean Wetgeving

/-- Gangbare namen die niet de officiële naam zijn. -/
def afkortingen : List (String × String) :=
  [("Awb", "AlgemeneWetBestuursrecht"), ("Sr", "WetboekVanStrafrecht"), ("Sv", "WetboekVanStrafvordering"),
   ("BW", "BurgerlijkWetboek"), ("Rv", "WetboekVanBurgerlijkeRechtsvordering"), ("AWR", "AlgemeneWetInzakeRijksbelastingen"),
   ("WED", "WetEconomischeDelicten"), ("Wet BRP", "WetBasisregistratiePersonen"), ("Wet RO", "WetOpDeRechterlijkeOrganisatie"),
   ("Wet Bibob", "WetBibob"), ("Bal", "BesluitActiviteitenLeefomgeving"), ("Bbl", "BesluitBouwwerkenLeefomgeving"),
   ("Wav", "WetArbeidVreemdelingen"), ("Vw", "Vreemdelingenwet2000"), ("Vb", "Vreemdelingenbesluit2000"),
   ("Vreemdelingenwet", "Vreemdelingenwet2000"), ("Wabo", "WetAlgemeneBepalingenOmgevingsrecht"),
   ("WVW", "Wegenverkeerswet1994"), ("Wegenverkeerswet", "Wegenverkeerswet1994"), ("Wm", "WetMilieubeheer"),
   ("Politiewet", "Politiewet2012"), ("Drank- en Horecawet", "Alcoholwet")]

/-- Alle namen waaronder een regeling in de tekst staat, de langste eerst: "Invoeringswet Omgevingswet" is niet de
Omgevingswet. -/
def Kaart.aanduidingen (k : Kaart) : Array (String × String) :=
  let namen := k.mappen.filterMap fun m => (k.gegevens[m.sleutel]?).map fun g => (g.naam, m.sleutel)
  (namen ++ afkortingen.toArray).qsort fun a b => a.1.length > b.1.length

/-- Komt `naam` als los woord voor in de stukken? Geeft ook de stukken zonder die naam. -/
def neemWeg (naam : String) (stukken : List String) : Bool × List String := Id.run do
  let mut raak := false
  let mut r := #[]
  for s in stukken do
    match s.splitOn naam with
    | [] => continue
    | d :: ds =>
      let mut huidig := d
      for e in ds do
        let voor := (huidig.toList.getLast?.map (·.isAlphanum)).getD false
        let na := (e.toList.head?.map (·.isAlphanum)).getD false
        if voor || na then huidig := huidig ++ naam ++ e
        else
          raak := true
          r := r.push huidig
          huidig := e
      r := r.push huidig
  return (raak, r.toList)

/-- De regelingen die een tekst noemt. -/
def genoemd (aanduidingen : Array (String × String)) (tekst : String) : Array String := Id.run do
  let mut stukken := [" ".intercalate ((tekst.split Char.isWhitespace).toList.map (·.toString) |>.filter (· != ""))]
  let mut r := #[]
  for (naam, sleutel) in aanduidingen do
    let (raak, rest) := neemWeg naam stukken
    if raak then
      stukken := rest
      unless r.contains sleutel do r := r.push sleutel
  return r

/-- De docstring van een declaratie, met die van haar velden of constructors. -/
def Kaart.tekstVan (k : Kaart) (c : Name) : IO String := do
  let onderdelen : Array Name := match k.env.find? c with
    | some (.inductInfo i) =>
      if isStructure k.env c then (getStructureFields k.env c).map (c ++ ·) else i.ctors.toArray
    | _ => #[]
  let ts ← (#[c] ++ onderdelen).filterMapM fun d => findDocString? k.env d
  return "\n".intercalate ts.toList

/-- Is vanaf `start` langs de kanten een constante van deze regeling te bereiken? -/
def bereiktRegeling (van : Array String) (kanten : Array (Array Nat)) (start : Nat) (sleutel : String) : Bool := Id.run do
  let mut bezocht : Std.HashSet Nat := {}
  let mut stapel := #[start]
  while !stapel.isEmpty do
    let d := stapel.back!
    stapel := stapel.pop
    if bezocht.contains d then continue
    bezocht := bezocht.insert d
    if van[d]! == sleutel then return true
    stapel := stapel ++ kanten[d]!
  return false

/-- Wie elke constante gebruikt: de kanten van `Gebruik.gebruikt` andersom. -/
def Gebruik.gebruikers (g : Gebruik) : Array (Array Nat) := Id.run do
  let mut r : Array (Array Nat) := Array.replicate g.gebruikt.size #[]
  for h : i in [0:g.gebruikt.size] do
    for d in g.gebruikt[i] do r := r.modify d (·.push i)
  return r

/-- Rekent `c` met de regeling of de regeling met `c`, zegt een stelling iets over allebei, of staat er een `vereist`? -/
def Kaart.verbonden (k : Kaart) (gebruikers : Array (Array Nat)) (c : Name) (sleutel : String) : Bool := Id.run do
  if k.eisen.any fun e => e.v.regeling == sleutel && (c.isPrefixOf e.v.door || e.v.door.isPrefixOf c) then return true
  let g := k.gebruik
  let some start := g.nummer[c]? | return false
  return bereiktRegeling g.van g.gebruikt start sleutel || bereiktRegeling g.van gebruikers start sleutel ||
    g.uitspraken.any fun ns => ns.contains start && ns.any (g.van[·]! == sleutel)

/-- Regels die een andere regeling noemen zonder dat de kaart een verband kent. -/
def vermeldingen (k : Kaart) (alleen : Option String) : IO Unit := do
  let as := k.aanduidingen
  let gebruikers := k.gebruik.gebruikers
  let mut n := 0
  for r in k.regels.qsort fun a b => a.sleutel < b.sleutel || (a.sleutel == b.sleutel && a.naam.toString < b.naam.toString) do
    if alleen.any (· != r.sleutel) then continue
    let tekst ← k.tekstVan r.naam
    for s in genoemd as tekst do
      if s != r.sleutel && !k.verbonden gebruikers r.naam s then
        let zin := (tekst.splitOn "\n").find? fun z => (genoemd as z).contains s
        IO.println s!"{r.naam} (art. {", ".intercalate r.artikelen.toList.eraseDups}) noemt {s}: {(zin.getD "").trimAscii}"
        n := n + 1
  IO.println s!"\n{n} vermeldingen zonder koppeling of `vereist`."

/-- Zegt de docstring vooraan dat dit een artikel is? -/
def noemtArtikel (tekst : String) : Bool :=
  let t := (tekst.trimAscii.toString.replace "*" "").toLower
  ["art. ", "artikel "].any fun v => t.startsWith v && ((t.drop v.length).toString.toList.head?.map (·.isDigit)).getD false

/-- Definities zonder `@[artikel]`, ook niet op de declaratie waarvan zij een onderdeel zijn, die zelf zeggen welk
artikel zij zijn: de docstring begint ermee of de naam noemt het. -/
def zonderLabel (k : Kaart) (alleen : Option String) : IO Unit := do
  let mut gelabeld : NameSet := {}
  for r in k.regels do gelabeld := gelabeld.insert r.naam
  let sleutels : Std.HashSet String := .ofList ((k.mappen.filter (·.hoofd == "Regeling")).map (·.sleutel)).toList
  let mut n := 0
  for (c, i) in k.gebruik.nummer.toArray.qsort (·.2 < ·.2) do
    let s := k.gebruik.van[i]!
    if alleen.any (· != s) || !sleutels.contains s || c.isInternalDetail then continue
    unless (k.env.find? c) matches some (.defnInfo _) | some (.inductInfo _) do continue
    if (declRangeExt.find? k.env c).isNone || k.env.isProjectionFn c || Meta.isInstanceCore k.env c then continue
    let mut m := c
    let mut heeft := false
    while !m.isAnonymous && !heeft do
      heeft := gelabeld.contains m
      m := m.getPrefix
    if heeft then continue
    let tekst := ((← findDocString? k.env c).getD "")
    -- een vervallen artikel heeft geen regel, dus ook geen label
    if (tekst.splitOn "vervallen").length > 1 then continue
    if noemtArtikel tekst || isRegelnaam c.getString! then
      IO.println s!"{s}: {c}: {((tekst.splitOn "\n").headD "").trimAscii}"
      n := n + 1
  IO.println s!"\n{n} definities zonder label."

end Kaart
