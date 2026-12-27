import Bronnen.Ministeries.H01.Geschiedenis

/-!
# De tekening en de gegevens

Beide teksten volgen uit `besluiten`; niemand houdt een tweede lijst bij. `lake exe wetgeving ministeries --bijwerk` schrijft ze naar `STAMBOOM.md`
en `ministeries.json`, en `controleer` kijkt of die nog kloppen.
-/

namespace Bronnen.Ministeries

open Wetgeving Wetgeving.Ministeries

def datumTekst (d : Datum) : String :=
  let twee (n : Nat) := if n < 10 then s!"0{n}" else toString n
  s!"{d.jaar}-{twee d.maand}-{twee d.dag}"

/-- De besluiten die hebben gewerkt. -/
def gewerkt : List Organisatiebesluit := besluiten.filter (·.werkt)

/-! ## Tekening -/

/-- Een naam kan terugkomen. Elke periode krijgt daarom een eigen knoop, genoemd naar het besluit waarmee zij begint. -/
structure Knoop where
  ministerie : Ministerie
  begin_ : Option Organisatiebesluit
  /-- Het besluit waarbij de naam eerder verdween, als niet is gevonden hoe zij terugkwam. -/
  eerderWeg : Option Organisatiebesluit := none
  deriving DecidableEq

def Knoop.id (k : Knoop) : String :=
  let naam := (toString (repr k.ministerie)).splitOn "." |>.getLastD ""
  match k.begin_ with
  | some b => s!"{naam}_{b.vanaf.jaar}"
  | none => match k.eerderWeg with
    | some b => s!"{naam}_na_{b.vanaf.jaar}"
    | none => naam

/-- Laat het besluit de naam `m` ontstaan? -/
def begintIn (b : Organisatiebesluit) (m : Ministerie) : Bool :=
  b.veranderingen.any fun
    | .naamswijziging _ naar => naar == m
    | .instelling n => n == m
    | _ => false

/-- De knoop die `m` had vlak vóór besluit nummer `i`, of erna. Verdween de naam en is niet gevonden hoe zij terugkwam, dan is het een nieuwe knoop:
de tekening springt niet over een gat. -/
def knoop (m : Ministerie) (i : Nat) (na : Bool) : Knoop :=
  match (gewerkt.take (if na then i + 1 else i)).reverse.find? fun b => begintIn b m || Herkomst.eindigt b m with
  | some b => if begintIn b m then ⟨m, some b, none⟩ else ⟨m, none, some b⟩
  | none => ⟨m, none, none⟩

structure Kant where
  van : Knoop
  naar : Knoop
  band : Band
  besluit : Organisatiebesluit
  deriving DecidableEq

/-- Alle naamswijzigingen, samenvoegingen en afsplitsingen. Losse taken staan alleen in de gegevens. Een ministerie dat een ander besluit van
dezelfde dag eerst hernoemde, heet hier al naar de nieuwe naam. -/
def kanten : List Kant :=
  gewerkt.zipIdx.flatMap fun (b, i) =>
    let voor := Stand.na (gewerkt.take i)
    let oud (v : Ministerie) := knoop (voor.volg b.vanaf v) i false
    (b.veranderingen.flatMap fun
      | .naamswijziging v n => [⟨oud v, knoop n i true, .naam, b⟩]
      | .alles vs n => vs.map fun v => ⟨oud v, knoop n i true, .opname, b⟩
      | .taken _ vs (.bij n) =>
        if begintIn b n && !b.veranderingen.any (fun | .naamswijziging _ x => x == n | _ => false) then
          vs.map fun v => ⟨oud v, knoop n i true, .afsplitsing, b⟩ else []
      | _ => []).eraseDups

def knopen : List Knoop :=
  (kanten.flatMap (fun k => [k.van, k.naar]) ++ standNu.bestaand.map fun s => knoop s.ministerie gewerkt.length false).eraseDups

def aanhaling (s : String) : String := "\"" ++ s ++ "\""

/-- De stamboom als Mermaid. GitHub tekent dit zelf. -/
def mermaid : String :=
  let knoopregel (k : Knoop) :=
    let sinds := match k.begin_, k.eerderWeg with
      | some b, _ => s!"sinds {b.vanaf.jaar}"
      | none, some b => s!"terug na {b.vanaf.jaar}, niet gevonden hoe"
      | none, none => "begin niet gevonden"
    let nu := standNu.bestaat k.ministerie && k == knoop k.ministerie gewerkt.length false
    let soort := if nu && ministeriesNu.contains k.ministerie then ":::nu" else if nu then ":::los" else ""
    s!"  {k.id}[{aanhaling (k.ministerie.naam ++ "<br/>" ++ sinds)}]{soort}"
  let kantregel (k : Kant) :=
    let pijl := match k.band with | .naam => "-->" | .opname => "==>" | .afsplitsing => "-.->"
    s!"  {k.van.id} {pijl}|{k.besluit.vanaf.jaar}| {k.naar.id}"
  "\n".intercalate (["flowchart LR", "  classDef nu fill:#d5e8d4,stroke:#2d6a2d,color:#000",
    "  classDef los fill:#ffe6cc,stroke:#b36b00,color:#000"] ++ knopen.map knoopregel ++ kanten.map kantregel)

def tekening : String := s!"# Stamboom van de ministeries

Gemaakt door `lake exe wetgeving ministeries --bijwerk`; bewerk dit bestand niet zelf.

Groen: bestaat nu. Oranje: volgens de gelezen besluiten nooit opgeheven of hernoemd, dus daar ontbreekt een besluit. Een gewone pijl is een
nieuwe naam, een dikke pijl een samenvoeging, een stippellijn een afsplitsing. Overdrachten van losse taken staan in
[ministeries.json](ministeries.json).

```mermaid
{mermaid}
```
"

/-! ## Gegevens -/

def tekst (s : String) : String :=
  aanhaling (((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n")

def lijst (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

def object (l : List (String × String)) : String := "{" ++ ", ".intercalate (l.map fun (k, v) => tekst k ++ ": " ++ v) ++ "}"

def namen (l : List Ministerie) : String := lijst (l.map (tekst ·.naam))

def veranderingJson : Verandering → String
  | .naamswijziging v n => object [("soort", tekst "naamswijziging"), ("van", namen [v]), ("naar", tekst n.naam)]
  | .instelling m => object [("soort", tekst "instelling"), ("naar", tekst m.naam)]
  | .opheffing m => object [("soort", tekst "opheffing"), ("van", namen [m])]
  | .alles v n => object [("soort", tekst "alles"), ("van", namen v), ("naar", tekst n.naam)]
  | .intrekking b => object [("soort", tekst "intrekking"), ("besluit", tekst b)]
  | .taken ts v n => object [("soort", tekst "taken"), ("taken", lijst (ts.map (tekst ·.naam))), ("van", namen v), ("naar", tekst n.naam)]

def grondslagTekst : Grondslag → String
  | .grondwet a => s!"Grondwet, artikel {a}"
  | .hoofdstuk h => s!"Grondwet, hoofdstuk {h}"
  | .eerderBesluit s => s!"het besluit {s}"
  | .vermelding => "vermelding van een niet gevonden besluit"
  | .bericht => "bericht zonder besluitnummer"
  | .nietGenoemd => "niet genoemd"
  | .wet => "wet over de gevolgen"

def besluitJson (b : Organisatiebesluit) : String :=
  object [("besluit", tekst b.sleutel), ("vindplaats", tekst b.vindplaats), ("url", tekst b.url),
    ("grondslag", tekst (grondslagTekst b.grondslag)),
    ("ondertekend", tekst (datumTekst b.ondertekend)), ("bekendgemaakt", tekst (datumTekst b.bekendgemaakt)),
    ("vanaf", tekst (datumTekst b.vanaf)), ("heeftGewerkt", toString b.werkt), ("datumInBesluit", toString (b.ingang != .nietBepaald && b.werkt)),
    ("veranderingen", lijst (b.veranderingen.map veranderingJson))]

/-- Alles als JSON: de ministeries van nu met hun herkomst, de taken, de breuken en de besluiten. -/
def json : String :=
  let regels (l : List String) := "[\n    " ++ ",\n    ".intercalate l ++ "\n  ]"
  let ministerie (m : Ministerie) :=
    let h := herkomst m
    object [("naam", tekst m.naam), ("stappen", lijst (h.stappen.map fun s => object [("naar", tekst s.naar.naam), ("van", tekst s.van.naam),
        ("band", tekst s.band.naamTekst), ("besluit", tekst s.besluit), ("datum", tekst (datumTekst s.datum))])),
      ("ingesteldBij", lijst (h.ingesteld.map (tekst ·.2))), ("herkomstOnbekend", namen h.open_),
      ("spoorVerbroken", lijst (h.verbroken.map fun (v, b) => object [("naam", tekst v.naam), ("besluit", tekst b)]))]
  "{\n  " ++ ",\n  ".intercalate [
    tekst "ministeries" ++ ": " ++ regels (ministeriesNu.map ministerie),
    tekst "taken" ++ ": " ++ regels (standNu.taken.map fun (t, d) => object [("taak", tekst t.naam), ("bij", tekst d.naam)]),
    tekst "breuken" ++ ": " ++ regels (standNu.breuken.map fun b => object [("taak", tekst b.taak.naam), ("besluit", tekst b.besluit),
      ("volgensEerdereBesluiten", tekst b.volgensEerder.naam), ("volgensDitBesluit", namen b.volgensBesluit)]),
    tekst "besluiten" ++ ": " ++ regels (besluiten.map besluitJson)] ++ "\n}\n"

end Bronnen.Ministeries
