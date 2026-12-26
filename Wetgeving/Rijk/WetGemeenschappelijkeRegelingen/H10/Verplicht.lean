import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Toezicht
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen

/-!
# Wet gemeenschappelijke regelingen, hoofdstuk X (art. 99–103f): verplichte samenwerking

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Eerst wijst de overheid gemeenten aan die moeten samenwerken; doen zij dat niet, dan legt zij een regeling op.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Wie aanwijst (art. 99 lid 1, 101 en 103a–103c) -/

/-- Wie gemeenten tot samenwerking kan verplichten. -/
@[artikel "99" 1, artikel "103a", artikel "103c" 1]
inductive Aanwijzer where
  | gedeputeerdeStaten
  /-- Als alleen burgemeesters de regeling treffen (art. 103a). -/
  | commissaris
  /-- Onze Minister wie het aangaat, in overeenstemming met de minister van BZK. -/
  | minister
  deriving DecidableEq, Repr

/-- Art. 99, 103a, 103b en 103c: wie de aanwijzing geeft. Doet er een provincie mee (hoofdstuk IV en VI), dan de minister. Alleen gemeenten kunnen worden gedwongen, dus zonder gemeente (II, III en VII) kan het niet;
`caribisch` valt erbuiten. `alleenBurgemeesters`: de regeling is er alleen een tussen burgemeesters. -/
@[artikel "99" 1, artikel "103a", artikel "103b", artikel "103c" 1]
def Hoofdstuk.aanwijzer (h : Hoofdstuk) (alleenBurgemeesters : Bool) : Option Aanwijzer :=
  if !h.overheden.contains .gemeente then none
  else if h.metProvincie then some .minister
  else if alleenBurgemeesters && h == .gemeenten then some .commissaris else some .gedeputeerdeStaten

/-- **Een provincie of waterschap kan niet tot samenwerking worden gedwongen**, een gemeente wel, ook om met hen samen te werken. -/
theorem aanwijzer_tabel : Hoofdstuk.europees.map (·.aanwijzer false) = [some .gedeputeerdeStaten, none, none, some .minister, some .gedeputeerdeStaten, some .minister, none] ∧
    Hoofdstuk.gemeenten.aanwijzer true = some .commissaris ∧ Hoofdstuk.gemeentenProvincies.aanwijzer true = some .minister ∧ Hoofdstuk.caribisch.aanwijzer false = none := by decide

/-- Art. 101: liggen de gemeenten in meer provincies, dan zijn gelijkluidende besluiten van al die provincies nodig. `besluiten`: per provincie de tekst, of `none`. -/
@[artikel "101"]
def gelijkluidend {T : Type} [DecidableEq T] (besluiten : List (Option T)) : Bool :=
  match besluiten with
  | some t :: rest => rest.all (· == some t)
  | _ => false

/-- **Eén provincie die niet meedoet, houdt de verplichting tegen.** Bij een vrijwillige regeling is juist één provincie bevoegd (art. 29). -/
theorem gelijkluidend_alle : gelijkluidend [some 1, some 1, some 1] = true ∧ gelijkluidend [some 1, none] = false ∧ gelijkluidend [some 1, some 2] = false ∧ gelijkluidend [none, some 1] = false ∧ gelijkluidend [some 1] = true ∧
    gelijkluidend ([] : List (Option Nat)) = false ∧ bevoegdeProvincie 1 [1, 2] = 1 := by decide

/-! ## De aanwijzing (art. 99) -/

/-- Wat een aanwijzing of oplegging verlangt (art. 99 lid 1 en 2 en 100 lid 2). -/
@[artikel "99" 1, artikel "99" 2, artikel "100" 1, artikel "100" 2, artikel "103d"]
def Handeling.afdwingbaar (w : Handeling) : Bool := w != .verlengen

/-- Art. 103d: in hoofdstuk IV, V en VI valt onder oplegging alleen ook toetreding en uittreding; wijziging en opheffing noemt de tekst daar niet. -/
@[artikel "103d"]
def Handeling.afdwingbaarIn (w : Handeling) (h : Hoofdstuk) : Bool := if h == .gemeenten then w.afdwingbaar else [.treffen, .toetreden, .uittreden].contains w

/-- Tussen gemeenten kan ook een wijziging of opheffing worden opgelegd, met een waterschap of provincie erbij niet. -/
theorem afdwingbaar_verschil : [Handeling.treffen, .wijzigen, .toetreden, .uittreden, .opheffen, .verlengen].map (·.afdwingbaarIn .gemeenten) = [true, true, true, true, true, false] ∧
    [Handeling.treffen, .wijzigen, .toetreden, .uittreden, .opheffen, .verlengen].map (·.afdwingbaarIn .gemeentenWaterschappen) = [true, false, true, true, false, false] := by decide

/-- Een aanwijzing van gedeputeerde staten (art. 99). -/
@[artikel "99" 1, artikel "99" 2, artikel "99" 3, artikel "99" 4, artikel "103b", artikel "103c" 1, artikel "103c" 2, artikel "103c" 3]
structure Aanwijzing where
  wat : Handeling := .treffen
  /-- Lid 1: het bestuur van een of meer gemeenten vroeg erom. -/
  verzoekGemeente : Bool
  /-- Lid 1: een zwaarwegend openbaar belang vereist het (oordeel). -/
  zwaarwegendBelang : Bool
  /-- Lid 3: de dag waarop de besturen tot overleg in de gelegenheid zijn gesteld. -/
  overlegVanaf : Dag
  /-- Lid 3: er is ook overlegd met het bestaande openbaar lichaam of gemeenschappelijk orgaan. -/
  overlegLichaam : Bool := false
  dag : Dag
  /-- Lid 4: de laatste dag waarop de regeling moet zijn gezonden. -/
  termijn : Dag
  deriving DecidableEq, Repr

/-- Art. 99 lid 3: het overleg duurt "ten hoogste dertien weken". -/
@[artikel "99" 3]
def Aanwijzing.overlegUiterlijk (a : Aanwijzing) : Dag := a.overlegVanaf + weken 13

/-- Art. 99 lid 1–4: is de aanwijzing goed? Dertien weken zijn een maximum voor het overleg, dus een aanwijzing kan eerder komen. De termijn is ten hoogste zes maanden. -/
@[artikel "99" 1, artikel "99" 2, artikel "99" 3, artikel "99" 4]
def Aanwijzing.goed (a : Aanwijzing) : Bool :=
  a.wat.afdwingbaar && a.verzoekGemeente && a.zwaarwegendBelang && decide (a.overlegVanaf ≤ a.dag) && (a.wat == .treffen || a.overlegLichaam) && decide (a.termijn ≤ Kalender.maandenLater a.dag 6)

/-- Een aanwijzing van 1 april 2026, na overleg vanaf 1 februari, met tijd tot en met 1 oktober. -/
def voorbeeldaanwijzing : Aanwijzing where
  verzoekGemeente := true
  zwaarwegendBelang := true
  overlegVanaf := Datum.nr ⟨2026, 2, 1⟩
  dag := Datum.nr ⟨2026, 4, 1⟩
  termijn := Datum.nr ⟨2026, 10, 1⟩

/-- Elke eis telt. **De provincie kan niet uit eigen beweging dwingen: er moet een gemeente om vragen.** -/
theorem aanwijzing_elkeEis : let a := voorbeeldaanwijzing
    a.goed = true ∧ { a with verzoekGemeente := false }.goed = false ∧ { a with zwaarwegendBelang := false }.goed = false ∧ { a with overlegVanaf := a.dag + 1 }.goed = false ∧ { a with termijn := a.termijn + 1 }.goed = false ∧
    { a with wat := .wijzigen }.goed = false ∧ { a with wat := .wijzigen, overlegLichaam := true }.goed = true ∧ { a with wat := .verlengen, overlegLichaam := true }.goed = false ∧ a.overlegUiterlijk = Datum.nr ⟨2026, 5, 3⟩ := by decide +kernel

/-- Een uitnodiging van de minister aan gedeputeerde staten om een aanwijzing te geven (art. 102). -/
@[artikel "102" 1, artikel "102" 2, artikel "102" 3]
structure Uitnodiging where
  overeenstemmingBZK : Bool
  provincieGehoord : Bool
  termijnGesteld : Bool
  deriving DecidableEq, Repr

@[inherit_doc Uitnodiging, artikel "102" 1, artikel "102" 2, artikel "102" 3]
def Uitnodiging.goed (u : Uitnodiging) : Bool := u.overeenstemmingBZK && u.provincieGehoord && u.termijnGesteld

/-- Art. 102: wat er gebeurt als de provincie de uitnodiging naast zich neerlegt: niets. De wet laat de bevoegdheid niet overgaan op de minister, anders dan bij taakverwaarlozing (art. 32c lid 1). -/
@[artikel "102" 1]
def aanwijzerNaUitnodiging (_u : Uitnodiging) (_genegeerd : Bool) : Aanwijzer := .gedeputeerdeStaten

/-- **De minister kan de provincie uitnodigen, niet dwingen.** Elke eis aan de uitnodiging telt. -/
theorem uitnodiging (a b c g : Bool) : (Uitnodiging.mk a b c).goed = (a && b && c) ∧ aanwijzerNaUitnodiging ⟨a, b, c⟩ g = .gedeputeerdeStaten := ⟨rfl, rfl⟩

/-! ## De oplegging (art. 100, 103b, 103c en 103f) -/

/-- Wat de gemeenten met een aanwijzing deden (art. 100 lid 1). -/
@[artikel "100" 1]
inductive Gevolg where
  | geenRegeling
  /-- Er is een regeling gezonden; `voldoende`: zij voert de aanwijzing genoeg uit (oordeel). -/
  | gezonden (voldoende : Bool)
  deriving DecidableEq, Repr

/-- Een oplegging (art. 100). -/
@[artikel "100" 1, artikel "100" 2, artikel "100" 3]
structure Oplegging where
  aanwijzing : Aanwijzing
  gevolg : Gevolg
  dag : Dag
  /-- Lid 3: de gemeentebesturen zijn over het ontwerp gehoord. -/
  gemeentenGehoord : Bool
  /-- Lid 3: het bestaande openbaar lichaam of gemeenschappelijk orgaan ook. -/
  lichaamGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 100 lid 1–3: leggen gedeputeerde staten terecht op? Na de termijn van de aanwijzing, "uiterlijk binnen zes maanden" daarna, en alleen als de gemeenten het zelf niet deden. -/
@[artikel "100" 1, artikel "100" 2, artikel "100" 3]
def Oplegging.goed (o : Oplegging) : Bool :=
  o.aanwijzing.goed && o.gevolg != .gezonden true && decide (o.aanwijzing.termijn < o.dag) && decide (o.dag ≤ Kalender.maandenLater o.aanwijzing.termijn 6) && o.gemeentenGehoord &&
    (o.aanwijzing.wat == .treffen || o.lichaamGehoord)

/-- Elke eis telt. **Regelen de gemeenten het op tijd zelf, dan kan de provincie niets opleggen; wacht zij zelf langer dan zes maanden, dan ook niet meer.** -/
theorem oplegging_elkeEis : let o : Oplegging := ⟨voorbeeldaanwijzing, .geenRegeling, Datum.nr ⟨2027, 4, 1⟩, true, false⟩
    o.goed = true ∧ { o with gevolg := .gezonden true }.goed = false ∧ { o with gevolg := .gezonden false }.goed = true ∧ { o with dag := Datum.nr ⟨2026, 10, 1⟩ }.goed = false ∧ { o with dag := Datum.nr ⟨2026, 10, 2⟩ }.goed = true ∧
    { o with dag := Datum.nr ⟨2027, 4, 2⟩ }.goed = false ∧ { o with gemeentenGehoord := false }.goed = false ∧ { o with aanwijzing := { voorbeeldaanwijzing with zwaarwegendBelang := false } }.goed = false ∧
    { o with aanwijzing := { voorbeeldaanwijzing with wat := .uittreden, overlegLichaam := true } }.goed = false ∧ { o with aanwijzing := { voorbeeldaanwijzing with wat := .uittreden, overlegLichaam := true }, lichaamGehoord := true }.goed = true := by
  decide +kernel

/-- Of art. 100, de oplegging, geldt: bij gemeenten rechtstreeks, bij gemeenten met waterschappen via art. 103b. Art. 103c, voor regelingen met provincies, noemt alleen art. 99 lid 3. -/
@[artikel "100" 1, artikel "103b", artikel "103c" 1]
def Hoofdstuk.opleggingGeregeld (h : Hoofdstuk) : Bool := h == .gemeenten || h == .gemeentenWaterschappen

/-- **De minister kan gemeenten aanwijzen om met een provincie samen te werken, maar de wet zegt niet dat hij de regeling kan opleggen als zij weigeren.** Art. 103d en 103e gaan er wel van uit. -/
theorem oplegging_gat : Hoofdstuk.europees.filter (fun h => (h.aanwijzer false).isSome && !h.opleggingGeregeld) = [.gemeentenProvincies, .alleDrie] ∧
    ∀ h : Hoofdstuk, h.opleggingGeregeld = true → (h.aanwijzer false) = some .gedeputeerdeStaten := by
  refine ⟨by decide, fun h => by cases h <;> decide⟩

/-- Art. 103c lid 3: bij een aanwijzing door de minister is er ook overleg met de andere partijen; na het stellen van een termijn worden zij ook gehoord. -/
@[artikel "103c" 2, artikel "103c" 3]
def ministerZorgvuldig (termijnGesteld overlegAnderen anderenGehoord : Bool) : Bool := termijnGesteld && overlegAnderen && anderenGehoord

/-- Waterschappen en stichtingen worden dus twee keer betrokken, ook al worden zij niet gedwongen. -/
theorem ministerZorgvuldig_eisen (a b c : Bool) : ministerZorgvuldig a b c = (a && b && c) := rfl

/-- Art. 103e: een opgelegde regeling volgt verder de regels van haar eigen hoofdstuk. -/
@[artikel "103e"]
def hoofdstukNaOplegging (d : Deelnemers) : Option Hoofdstuk := d.hoofdstuk.filter fun h => (h.aanwijzer false).isSome

/-- Elke afdwingbare regeling heeft een hoofdstuk; een regeling van alleen provincies komt hier niet voor. -/
theorem hoofdstukNaOplegging_tabel : ([⟨3, 0, 0, 0⟩, ⟨2, 1, 0, 0⟩, ⟨2, 0, 1, 0⟩, ⟨2, 1, 1, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 1, 1, 0⟩] : List Deelnemers).map hoofdstukNaOplegging =
    [some .gemeenten, some .gemeentenProvincies, some .gemeentenWaterschappen, some .alleDrie, none, none] := by decide

/-- Een bezwaar tegen een van de twee besluiten. -/
@[artikel "103f"]
inductive Opleggingsgrond where
  | tegenAanwijzing | tegenOplegging
  deriving DecidableEq, Repr

/-- Art. 103f: telt dit argument mee in bezwaar of beroep? Tegen de oplegging helpt geen argument dat eigenlijk de aanwijzing betreft. -/
@[artikel "103f"]
def Opleggingsgrond.teltMee (g : Opleggingsgrond) (bezwaarTegenOplegging : Bool) : Bool := if bezwaarTegenOplegging then g == .tegenOplegging else g == .tegenAanwijzing

/-- **Wie het niet eens is met de verplichting om samen te werken, moet dat meteen bij de aanwijzing zeggen.** Bij de oplegging is het te laat. -/
theorem bezwaar_opTijd : Opleggingsgrond.tegenAanwijzing.teltMee true = false ∧ Opleggingsgrond.tegenAanwijzing.teltMee false = true ∧ Opleggingsgrond.tegenOplegging.teltMee true = true ∧
    Opleggingsgrond.tegenOplegging.teltMee false = false := by decide

end Wetgeving.WetGemeenschappelijkeRegelingen
