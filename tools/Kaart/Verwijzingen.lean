import Kaart.Vermeldingen
import Basis.VerkeerdeVerwijzing

/-! Verwijzingen in de wettekst die niet kloppen, zoals vastgelegd met `verkeerdeVerwijzing`. -/

namespace Kaart

open Lean Wetgeving

/-- `Kieswet E 13 lid 1 onder b`; de eigen regeling wordt niet genoemd. -/
def doeltekst (d : Verwijsdoel) : String :=
  (d.regeling.map (· ++ " ")).getD "" ++ d.artikel ++ (d.lid.map (s!" lid {·}")).getD "" ++ (d.onder.map (s!" onder {·}")).getD ""

def doelteksten (ds : Array Verwijsdoel) : String := " en ".intercalate (ds.map doeltekst).toList

def bedoelingtekst : Bedoeling → String
  | .onbekend => "onbekend"
  | .geen => "geen"
  | .doelen ds => doelteksten ds

/-- Alle verkeerde verwijzingen, met de regeling waarin zij staan. -/
def Kaart.fouten (k : Kaart) : Array (String × VerkeerdeVerwijzing) :=
  let pad (m : Map) : Name := (".".intercalate m.delen.toList).toName
  let mappen := k.mappen.map fun m => (pad m, m.sleutel)
  (verkeerdeVerwijzingExt.getState k.env).map fun v =>
    (((mappen.find? fun (p, _) => p.isPrefixOf v.module).map (·.2)).getD "", v)

/-- Eén regel per verwijzing; `tools/test_actualiteit.py` legt dit naast wat het script in de tekst leest. -/
def fouttekst (s : String) (v : VerkeerdeVerwijzing) : String :=
  s!"{s} {doeltekst v.plaats}: staat {doelteksten v.staat}; bedoeld {bedoelingtekst v.bedoeld}" ++ (v.vanaf.map (s!"; vanaf {·}")).getD ""

/-- Een bijlage staat niet in de officiële lijst van artikelen. -/
def Kaart.kentDoel (k : Kaart) (s : String) (d : Verwijsdoel) : Bool :=
  d.artikel.startsWith "bijlage" || (k.lijsten.getD (d.regeling.getD s) {}).kent d.artikel

/-- Staat er een artikel dat niet (meer) bestaat? Dan bevestigt de officiële lijst de fout. -/
def Kaart.dood (k : Kaart) (s : String) (v : VerkeerdeVerwijzing) : Bool := v.staat.any (!k.kentDoel s ·)

def verwijzingen (k : Kaart) (alleen : Option String) (kort : Bool) : IO Unit := do
  let fs := k.fouten.filter fun f => alleen.all (· == f.1)
  for (s, v) in fs.qsort fun a b => a.1 < b.1 || (a.1 == b.1 && doeltekst a.2.plaats < doeltekst b.2.plaats) do
    IO.println (fouttekst s v)
    unless kort do
      if let some t := v.stelling then IO.println s!"    stelling {t}"
      if k.dood s v then IO.println "    een genoemd artikel staat niet in de officiële lijst"
      unless v.reden.isEmpty do IO.println s!"    {v.reden}"
  unless kort do
    let stelling := (fs.filter (·.2.stelling.isSome)).size
    let lijst := (fs.filter fun (s, v) => v.stelling.isNone && k.dood s v).size
    IO.println s!"\n{fs.size} verkeerde verwijzingen: {stelling} met een stelling, {lijst} alleen bevestigd door de artikellijst, {fs.size - stelling - lijst} alleen beschreven."

/-- Wat `controleer` van een vastgelegde verwijzing vraagt. -/
def Kaart.controleerVerwijzingen (k : Kaart) : Array String := Id.run do
  let mut r := #[]
  let mut gezien : Std.HashSet String := {}
  for (s, v) in k.fouten do
    let t := fouttekst s v
    if s.isEmpty then r := r.push s!"{v.module}: `verkeerdeVerwijzing` hoort in de map van een regeling"; continue
    let bedoeld := match v.bedoeld with | .doelen ds => ds | _ => #[]
    let mut onbekend := false
    for d in v.staat ++ bedoeld do
      if let some x := d.regeling then
        if x == s then r := r.push s!"{t}: laat de eigen sleutel weg"
        unless k.mappen.any (·.sleutel == x) do onbekend := true; r := r.push s!"{t}: de map {x} bestaat niet"
    unless k.kentDoel s v.plaats do r := r.push s!"{t}: artikel {v.plaats.artikel} staat niet in {s}/bron/artikelen.txt"
    unless onbekend do
      for d in bedoeld do unless k.kentDoel s d do r := r.push s!"{t}: het bedoelde {doeltekst d} bestaat niet"
    let sleutel := s!"{s} {doeltekst v.plaats} {doelteksten v.staat}"
    if gezien.contains sleutel then r := r.push s!"{t}: staat er twee keer"
    gezien := gezien.insert sleutel
  return r

end Kaart
