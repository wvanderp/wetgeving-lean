import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangbevel
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Ontslagtoestemming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Transitievergoeding

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: cao, insolventie en compensatie bij de transitievergoeding (art. 7:673b, 7:673c en 7:673e)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wanneer een cao de transitievergoeding vervangt (`Transitiecao.vervangt`), wanneer de werkgever haar niet of in delen betaalt (`Transitieschuld`), en wat hij van het UWV terugkrijgt (`Compensatieverzoek.vergoeding`). Art. 7:673a en 7:673d zijn vervallen. Bedragen in centen, als breuk.

**Lezingen.**
1. *De cao (7:673b lid 2).* Eén vereniging die aan de eisen voldoet, is genoeg, op de dag waarop de cao is gesloten. Lid 2 geldt niet voor een regeling van een bestuursorgaan. Zo leest `Ontslagtoestemming.lean` ook art. 7:671a lid 3, dat dezelfde eisen stelt. Andere lezing: elke vereniging moet voldoen.
2. *De voorziening (7:673b lid 1 onder b).* Een voorziening tegen werkloosheid, een redelijke financiële vergoeding, of allebei. Het recht erop moet uit dezelfde cao of regeling komen.
3. *Niet langer verschuldigd (7:673c lid 1).* Wat nog niet is betaald, vervalt en herleeft niet; wat is betaald, blijft betaald. Alleen een insolventie die nog duurde op de dag na het einde van de arbeidsovereenkomst, of die later begon, telt. Zo leest `EindeVanRechtswege.lean` dezelfde woorden in art. 7:668 lid 3. Andere lezing: na de insolventie is zij weer verschuldigd.
4. *In termijnen (7:673c lid 2).* Het bedrag blijft gelijk, tenzij de regeling een verhoging geeft; alleen de dagen waarop delen opeisbaar worden, verschuiven. Na de laatste dag is alles opeisbaar.
5. *Na de periode (7:673e lid 1 onder a).* De periode van art. 7:670 lid 1 en 11 is verstreken op de laatste dag van de arbeidsovereenkomst, of al op de dag van de opzegging, de ontbinding of het sluiten van de beëindigingsovereenkomst. Dat laatste telt als de werknemer daarna nog opknapte. Bij een einde van rechtswege telt alleen de laatste dag.
6. *De dag na twee jaar (7:673e lid 2).* De eerste dag nadat twee jaar ongeschiktheid is verstreken, geteld zoals in art. 7:670 lid 1, met de samentelling van de laatste zin. De verlenging van lid 11 telt hier niet: de tekst noemt alleen "de termijn van twee jaar, bedoeld in artikel 670, lid 1, onderdeel a". De zes weken na de AOW-leeftijd zijn ook geen termijn van twee jaar.
7. *Wat is verstrekt (7:673e lid 2).* Het geld dat de werknemer kreeg. Kosten die de werkgever in mindering bracht, horen daar niet bij; zij verhogen alleen het maximum, zodat wie ze niet aftrok de volle vergoeding terugkrijgt. Andere lezing: de afgetrokken kosten worden ook vergoed.
8. *Beëindigingsovereenkomst (7:673e lid 3).* Gerekend alsof de werkgever op dezelfde dag had opgezegd. Andere lezing: als de werknemer het initiatief nam, is er ook dan niets verschuldigd.
9. *Onder b, 2°.* Dit onderdeel is nog niet in werking en geeft dus geen vergoeding.
10. *Bereikt of heeft bereikt (7:673e lid 1 onder b, 1°).* Uiterlijk op de laatste dag van de arbeidsovereenkomst, tenzij de algemene maatregel van bestuur van lid 4 een andere dag geeft.
11. *Dertien weken (7:673e lid 6).* Alleen lid 1 van art. 7:10 Awb wijkt. Verdagen, opschorten en verder uitstel (lid 2 tot en met 4) kunnen nog. Dertien weken is te lang voor de Algemene termijnenwet: een einde in het weekend schuift niet door.

**Invoer.** Hoeveel werknemers de werkgever van onderdeel b hooguit mag hebben, de voorwaarden voor betaling in termijnen en het percentage van de verhoging: die staan in regelingen die niet in Lean staan. Het loon op de dag na twee jaar ziekte. Of de betaling tot onaanvaardbare gevolgen leidt.
Voor de wettelijke rente van art. 7:686a lid 1: `Transitieschuld.openstaand`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vervangen door een cao (art. 7:673b) -/

/-- Een cao of regeling die zegt dat de transitievergoeding niet is verschuldigd (art. 7:673b). -/
@[artikel "7:673b" 1, artikel "7:673b" 2]
structure Transitiecao where
  bron : Afspraakbron := .cao
  /-- De dag waarop de cao is gesloten. -/
  gesloten : Dag
  /-- Lid 2: de verenigingen van werknemers die de cao sloten. -/
  verenigingen : List Caovereniging := []
  /-- Lid 1 onder b: op grond hiervan heeft de werknemer recht op "een voorziening die bijdraagt aan het beperken van werkloosheid". -/
  tegenWerkloosheid : Bool := false
  /-- Lid 1 onder b: of op "een redelijke financiële vergoeding". -/
  redelijkeVergoeding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:673b: waarin kan worden bepaald dat de transitievergoeding niet is verschuldigd? -/
@[artikel "7:673b" 1]
def art7_673b_dwang : Arbeidsdwang := .tenNadeleAlleen collectieveBronnen none

/-- Art. 7:673b lid 1 onder a: de omstandigheden van art. 7:669 lid 3 onder a, waardoor de overeenkomst eindigde of niet is voortgezet. -/
@[artikel "7:673b" 1, artikel "7:669" 3]
def Ontslagomstandigheden.bedrijfseconomisch : Ontslagomstandigheden → Bool
  | .vervallen oorzaak => oorzaak.voldoet
  | _ => false

/-- Art. 7:673b lid 1 en 2: vervangt deze cao of regeling de transitievergoeding bij een einde wegens deze omstandigheden? -/
@[artikel "7:673b" 1, artikel "7:673b" 2]
def Transitiecao.vervangt (c : Transitiecao) (wegens : Ontslagomstandigheden) : Bool :=
  art7_673b_dwang.beding c.bron true == .geldig && wegens.bedrijfseconomisch && (c.tegenWerkloosheid || c.redelijkeVergoeding) && (c.bron != .cao || c.verenigingen.any (·.voldoet c.gesloten))

/-- Art. 7:673 met 7:673b: wat de werkgever verschuldigd is, als er misschien een cao geldt. -/
@[artikel "7:673b" 1]
def Transitiegeval.verschuldigdMetCao (g : Transitiegeval) (cao : Option Transitiecao) (wegens : Ontslagomstandigheden) : Bedragbreuk :=
  if cao.any (·.vervangt wegens) then (0, 1) else g.verschuldigd

/-- Een cao die de voorbeeldbond op 1 januari 2026 sloot, met begeleiding naar ander werk. -/
def voorbeeldTransitiecao : Transitiecao := { gesloten := Datum.nr ⟨2026, 1, 1⟩, verenigingen := [voorbeeldBond], tegenWerkloosheid := true }

/-- **Een cao kan de transitievergoeding alleen schrappen als er iets redelijks voor terugkomt.** Hulp naar werk of een redelijk bedrag is elk genoeg. Het moet gaan om een reorganisatie of sluiting, en de bond moet aan dezelfde eisen voldoen als bij een ontslagcommissie. In het contract zelf kan het niet. -/
theorem art7_673b_eisen : let c := voorbeeldTransitiecao; let sluiting := Ontslagomstandigheden.vervallen .eindeOnderneming; let jong : Caovereniging := { voorbeeldBond with rechtsbevoegdSinds := Datum.nr ⟨2024, 1, 2⟩ }
    c.vervangt sluiting = true ∧ c.vervangt (.vervallen (.maatregelen true true true 26)) = true ∧ c.vervangt (.vervallen (.maatregelen true true true 25)) = false ∧ c.vervangt (.verstoord true true) = false ∧ c.vervangt (.langdurigZiek true ⟨26, 26⟩) = false ∧
    { c with tegenWerkloosheid := false }.vervangt sluiting = false ∧ { c with tegenWerkloosheid := false, redelijkeVergoeding := true }.vervangt sluiting = true ∧ { c with verenigingen := [jong] }.vervangt sluiting = false ∧ { c with verenigingen := [jong, voorbeeldBond] }.vervangt sluiting = true ∧
    { c with bron := .schriftelijk }.vervangt sluiting = false ∧ { c with bron := .mondeling }.vervangt sluiting = false ∧ { c with bron := .bestuursorgaan, verenigingen := [] }.vervangt sluiting = true := by decide +kernel

/-- **Wie door een cao niets krijgt, krijgt het ook later niet alsnog dubbel.** De waarde van de voorziening gaat af van een latere transitievergoeding waarin dezelfde jaren meetellen (art. 7:673 lid 5 onder b). Zonder geldige cao blijft de vergoeding verschuldigd. -/
theorem art7_673b_en_7_673_lid5 : let sluiting := Ontslagomstandigheden.vervallen .eindeOnderneming; let g := voorbeeldTransitie voorbeeldTransitiedeel
    g.verschuldigdMetCao (some voorbeeldTransitiecao) sluiting = (0, 1) ∧ g.verschuldigdMetCao none sluiting = (1200000, 1) ∧ g.verschuldigdMetCao (some { voorbeeldTransitiecao with verenigingen := [] }) sluiting = (1200000, 1) ∧
    (voorbeeldDrieTransities ({ · with voorziening := some 90000 }) id).verschuldigdMetCao none sluiting = (270000, 1) := by decide +kernel

/-- **Dezelfde bond kan een ontslagcommissie instellen en de transitievergoeding vervangen**: art. 7:671a lid 3 en 7:673b lid 2 vragen hetzelfde. -/
theorem art7_673b_lid2_en_7_671a (c : Ontslagcommissie) (h : c.aangewezen = true) : ({ bron := c.bron, gesloten := c.gesloten, verenigingen := c.verenigingen, redelijkeVergoeding := true } : Transitiecao).vervangt (.vervallen .eindeOnderneming) = true := by
  simp only [Ontslagcommissie.aangewezen, Bool.and_eq_true] at h
  have hd : ∀ b, collectieveBronnen.contains b = true → (art7_673b_dwang.beding b true == .geldig) = true := by intro b; cases b <;> decide
  simp [Transitiecao.vervangt, Ontslagomstandigheden.bedrijfseconomisch, Vervaloorzaak.voldoet, hd _ h.1.1.1, h.2]

/-! ## Insolventie en betaling in termijnen (art. 7:673c) -/

/-- Afspraken over betaling in termijnen (art. 7:673c lid 2). -/
@[artikel "7:673c" 2]
structure Transitietermijnen where
  /-- De betaling ineens "leidt tot onaanvaardbare gevolgen voor de bedrijfsvoering van de werkgever". -/
  onaanvaardbareGevolgen : Bool := true
  /-- Is voldaan aan de voorwaarden van de ministeriële regeling? -/
  volgensVoorwaarden : Bool := true
  /-- De verhoging volgens die regeling, in honderdsten van een procent. -/
  verhoging : Nat := 0
  /-- Vanaf welke dag welk bedrag opeisbaar is. -/
  delen : List (Dag × Nat)
  deriving DecidableEq, Repr

/-- Art. 7:673c lid 2: kan de werkgever in termijnen betalen? -/
@[artikel "7:673c" 2]
def Transitietermijnen.toegestaan (t : Transitietermijnen) : Bool := t.onaanvaardbareGevolgen && t.volgensVoorwaarden

/-- Een transitievergoeding die de werkgever nog moet betalen (art. 7:673c). -/
@[artikel "7:673c" 1, artikel "7:673c" 2]
structure Transitieschuld where
  /-- Wat volgens art. 7:673 en 7:673b is verschuldigd. -/
  bedrag : Bedragbreuk
  /-- De laatste dag van de arbeidsovereenkomst. -/
  einde : Dag
  insolventie : List Insolventietijd := []
  termijnen : Option Transitietermijnen := none
  betalingen : List (Dag × Nat) := []
  deriving DecidableEq, Repr

/-- Art. 7:673c lid 1: is de transitievergoeding op dag `op` "niet langer verschuldigd"? -/
@[artikel "7:673c" 1]
def Transitieschuld.vervallen (s : Transitieschuld) (op : Dag) : Bool := s.insolventie.any (·.doetVervallen (s.einde + 1) op)

/-- Art. 7:673c lid 2: het hele bedrag, met de verhoging als de werkgever in termijnen betaalt. -/
@[artikel "7:673c" 2]
def Transitieschuld.totaal (s : Transitieschuld) : Bedragbreuk := match s.termijnen.filter (·.toegestaan) with
  | some t => Bedragbreuk.vereenvoudigd (s.bedrag.1 * (10000 + t.verhoging), s.bedrag.2 * 10000)
  | none => s.bedrag

/-- Art. 7:673c lid 1 en 2: wat tot en met dag `op` in totaal betaald had moeten zijn: niets voor het einde, daarna alles of de delen waarvan de dag is gekomen. -/
@[artikel "7:673c" 1, artikel "7:673c" 2]
def Transitieschuld.opeisbaar (s : Transitieschuld) (op : Dag) : Bedragbreuk :=
  if op ≤ s.einde then (0, 1) else match s.termijnen.filter (·.toegestaan) with
  | some t => if t.delen.all (·.1 ≤ op) then s.totaal else Bedragbreuk.laagste (((t.delen.filter (·.1 ≤ op)).map (·.2)).sum, 1) s.totaal
  | none => s.totaal

/-- Art. 7:673c: wat op dag `op` nog openstaat en opeisbaar is. Na insolventie is dat niets. Hierover kan de wettelijke rente van art. 7:686a lid 1 lopen. -/
@[artikel "7:673c" 1, artikel "7:673c" 2, artikel "7:686a" 1]
def Transitieschuld.openstaand (s : Transitieschuld) (op : Dag) : Bedragbreuk :=
  if s.vervallen op then (0, 1) else (s.opeisbaar op).zonder (((s.betalingen.filter (·.1 ≤ op)).map (·.2)).sum, 1)

/-- De schuld van het voorbeeldcontract dat op 30 juni 2026 eindigde: € 12.000. -/
def voorbeeldTransitieschuld : Transitieschuld := { bedrag := (voorbeeldTransitie voorbeeldTransitiedeel).verschuldigd, einde := Datum.nr ⟨2026, 6, 30⟩ }

/-- **Gaat de werkgever failliet, dan is hij de vergoeding niet meer verschuldigd**, ook bij surseance en schuldsanering. Wat al is betaald, blijft betaald. Een insolventie die voorbij was voor het dienstverband eindigde, doet niets; een die later eindigt, brengt de vergoeding niet terug. -/
theorem art7_673c_lid1 (i : Aanzeginsolventie) : let s := voorbeeldTransitieschuld; let met (van : Dag) (tot : Option Dag) := { s with insolventie := [{ soort := i, van := van, totEnMet := tot }] }; let e := s.einde
    s.openstaand e = (0, 1) ∧ s.openstaand (e + 1) = (1200000, 1) ∧ (met (e + 10) none).openstaand (e + 9) = (1200000, 1) ∧ (met (e + 10) none).openstaand (e + 10) = (0, 1) ∧ (met (e + 10) (some (e + 20))).openstaand (e + 30) = (0, 1) ∧
    (met 1 (some e)).openstaand (e + 30) = (1200000, 1) ∧ (met 1 (some (e + 1))).openstaand (e + 30) = (0, 1) ∧ { s with betalingen := [(e + 5, 200000)] }.openstaand (e + 4) = (1200000, 1) ∧ { s with betalingen := [(e + 5, 200000)] }.openstaand (e + 5) = (1000000, 1) := by
  cases i <;> decide +kernel

/-- **Kan de werkgever het bedrag ineens niet dragen, dan mag hij in delen betalen**, soms met een verhoging. Is de betaling wel te dragen, of is niet aan de voorwaarden van de minister voldaan, dan moet hij meteen alles betalen. -/
theorem art7_673c_lid2 : let s := voorbeeldTransitieschuld; let e := s.einde; let t : Transitietermijnen := { delen := [(e + 1, 400000), (e + 91, 400000), (e + 181, 400000)] }; let o (t : Transitietermijnen) (n : Nat) := { s with termijnen := some t }.openstaand (e + n)
    o t 0 = (0, 1) ∧ o t 1 = (400000, 1) ∧ o t 90 = (400000, 1) ∧ o t 91 = (800000, 1) ∧ o t 181 = (1200000, 1) ∧ o { t with verhoging := 500 } 91 = (800000, 1) ∧ o { t with verhoging := 500 } 181 = (1260000, 1) ∧
    o { t with onaanvaardbareGevolgen := false } 1 = (1200000, 1) ∧ o { t with volgensVoorwaarden := false, verhoging := 500 } 1 = (1200000, 1) ∧ o { t with delen := [(e + 1, 1300000), (e + 91, 1)] } 1 = (1200000, 1) := by decide +kernel

/-- **Dezelfde woorden, hetzelfde gevolg: insolventie laat ook de vergoeding voor te laat aanzeggen vervallen** (art. 7:668 lid 3). Is die vanaf de dag na het einde verschuldigd, dan vervallen beide op dezelfde dag. -/
theorem art7_673c_lid1_en_7_668 (g : Eindegeval) (b : List Aanzegging) (loon : Nat) (s : Transitieschuld) (op : Dag) (h : g.aanzegvergoedingVanaf = some (s.einde + 1)) (hv : s.vervallen op = true) :
    g.aanzegvergoedingOp b loon s.insolventie op = (0, 1) ∧ s.openstaand op = (0, 1) := by
  have hv' : s.insolventie.any (·.doetVervallen (s.einde + 1) op) = true := hv
  simp [Eindegeval.aanzegvergoedingOp, h, hv', Transitieschuld.openstaand, hv]

/-! ## De vergoeding van het UWV (art. 7:673e) -/

/-- Wat er met de werkgever is, als hij zijn onderneming beëindigt (art. 7:673e lid 1 onder b). -/
@[artikel "7:673e" 1]
inductive Werkgeverseinde where
  /-- 1°: de dag waarop hij de AOW-leeftijd bereikt. -/
  | aow (bereikt : Dag)
  /-- 2°: "dit onderdeel is nog niet in werking getreden". -/
  | nogNietInWerking
  /-- 3°: de dag van zijn overlijden. -/
  | overleden (op : Dag)
  deriving DecidableEq, Repr

vereist AlgemeneOuderdomswet art "7a" lid 1 voor Werkgeverseinde omdat "art. 7:673e lid 1 onder b, 1°: de leeftijd van de werkgever"

/-- Waarom de werkgever een vergoeding vraagt (art. 7:673e lid 1). -/
@[artikel "7:673e" 1]
inductive Compensatiegrond where
  /-- a. `nietMeerInStaat`: 1°: zij is beëindigd omdat de werknemer wegens ziekte of gebreken niet meer in staat was de bedongen arbeid te verrichten. `besloten`: de dag van de opzegging, de ontbinding of de beëindigingsovereenkomst. -/
  | ziekte (verloop : Ziekteverloop) (nietMeerInStaat : Bool) (besloten : Option Dag)
  /-- b. `werknemers`: hoeveel hij er in dienst had; `grens`: het aantal van de algemene maatregel van bestuur. `uiterlijk`: de laatste dag waarop hij de leeftijd kan bereiken, als die maatregel (lid 4) die geeft. -/
  | bedrijfseinde (oorzaak : Vervaloorzaak) (werknemers grens : Nat) (werkgever : Werkgeverseinde) (uiterlijk : Option Dag)
  deriving DecidableEq, Repr

/-- Een verzoek van de werkgever om een vergoeding (art. 7:673e). -/
@[artikel "7:673e" 1, artikel "7:673e" 2, artikel "7:673e" 3]
structure Compensatieverzoek where
  geval : Transitiegeval
  grond : Compensatiegrond
  /-- Lid 2: wat hij "in verband met het eindigen of niet voortzetten van de arbeidsovereenkomst aan de werknemer heeft verstrekt". -/
  verstrekt : Nat
  /-- Lid 2: het loon per maand op de dag na twee jaar ziekte. -/
  loonToen : Nat := geval.laatste.maandloon
  cao : Option Transitiecao := none
  deriving DecidableEq, Repr

/-- Art. 7:673e lid 3: is de overeenkomst "bij overeenkomst … beëindigd", dan wordt gerekend alsof de werkgever had opgezegd. -/
@[artikel "7:673e" 3]
def Transitiegeval.alsOpgezegd (g : Transitiegeval) : Transitiegeval :=
  if g.laatste.wijze == .wederzijdsGoedvinden then { g with laatste := { g.laatste with wijze := .opgezegd, initiatief := .werkgever } } else g

/-- De dag waarop de overeenkomst zou zijn geëindigd, ingevuld als haar laatste dag, met het loon van toen. -/
@[artikel "7:673e" 2]
def Transitiegeval.metEindeOp (g : Transitiegeval) (dag : Dag) (loon : Nat) : Transitiegeval :=
  { g with laatste := { g.laatste with dienst := { g.laatste.dienst with andersGeeindigd := some dag }, maandloon := loon } }

/-- De eerste dag waarop er in deze stukken `n` dagen zijn geteld. -/
@[artikel "7:673e" 2, artikel "7:670" 1]
def dagNaGeteld : List Ziektestuk → Nat → Option Dag
  | [], _ => none
  | s :: rest, n => if !s.telt then dagNaGeteld rest n else if n ≤ s.tot + 1 - s.van then some (s.van + n) else dagNaGeteld rest (n - (s.tot + 1 - s.van))

/-- Art. 7:673e lid 2, tweede en derde zin: "de dag na het verstrijken van de termijn van twee jaar", voor de ongeschiktheid van dag `op`. De verlenging van art. 7:670 lid 11 telt niet mee. -/
@[artikel "7:673e" 2, artikel "7:670" 1]
def Ziekteverloop.dagNaTweeJaar (z : Ziekteverloop) (op : Dag) : Option Dag :=
  let reeks := z.reeks op
  reeks.head?.bind fun eerste => dagNaGeteld reeks (tweeJarenInDagen eerste.van)

/-- Art. 7:673e lid 1 onder a: de dag waarop de periode van art. 7:670 lid 1 en 11 was verstreken en waarop de werknemer nog ongeschikt was; `none`: onderdeel a is niet vervuld. -/
@[artikel "7:673e" 1, artikel "7:670" 11]
def ziektedagNaPeriode (d : Transitiedeel) (z : Ziekteverloop) (nietMeerInStaat : Bool) (besloten : Option Dag) : Option Dag := d.dienst.laatsteDag.bind fun e =>
  if d.wijze == .nietVoortgezet then (if z.termijnVerstreken e then some e else none)
  else if nietMeerInStaat then (e :: (besloten.filter (· ≤ e)).toList).find? z.termijnVerstreken else none

/-- Art. 7:673e lid 1 onder b: bereikte de werkgever op tijd de leeftijd, of is hij overleden? Onderdeel 2° geeft nog niets. -/
@[artikel "7:673e" 1]
def Werkgeverseinde.voldoet : Werkgeverseinde → Dag → Bool
  | .aow bereikt, uiterlijk => decide (bereikt ≤ uiterlijk)
  | .nogNietInWerking, _ => false
  | .overleden op, uiterlijk => decide (op ≤ uiterlijk)

/-- Het geval waarmee art. 7:673e rekent, na lid 3. -/
@[artikel "7:673e" 3]
def Compensatieverzoek.rekengeval (v : Compensatieverzoek) : Transitiegeval := v.geval.alsOpgezegd

/-- Art. 7:673e lid 1 en 3: valt dit einde onder onderdeel a of b? -/
@[artikel "7:673e" 1, artikel "7:673e" 3]
def Compensatieverzoek.grondVoldaan (v : Compensatieverzoek) : Bool := match v.grond with
  | .ziekte z ziek besloten => (ziektedagNaPeriode v.rekengeval.laatste z ziek besloten).isSome
  | .bedrijfseinde oorzaak werknemers grens werkgever uiterlijk => oorzaak == .eindeOnderneming && decide (werknemers < grens) &&
      v.geval.laatste.dienst.laatsteDag.any fun e => werkgever.voldoet (uiterlijk.getD e)

/-- Art. 7:673e lid 1: de omstandigheden van het einde, voor een cao als bedoeld in art. 7:673b. Alleen onderdeel b gaat over het vervallen van arbeidsplaatsen. -/
@[artikel "7:673e" 1, artikel "7:673b" 1]
def Compensatieverzoek.vervangenDoorCao (v : Compensatieverzoek) : Bool := match v.grond with
  | .ziekte .. => false
  | .bedrijfseinde oorzaak .. => v.cao.any (·.vervangt (.vervallen oorzaak))

/-- Art. 7:673e lid 2, eerste zin: het bedrag dat de werkgever verschuldigd is, "verhoogd met de kosten die … in mindering mogen worden gebracht". -/
@[artikel "7:673e" 2]
def Compensatieverzoek.eersteMaximum (v : Compensatieverzoek) : Bedragbreuk := v.rekengeval.verschuldigd.plus (Bedragbreuk.laagste (v.rekengeval.aftrekbareKosten, 1) v.rekengeval.voorKosten)

/-- Art. 7:673e lid 2, tweede en derde zin: het bedrag, voor aftrek van kosten, als de overeenkomst was geëindigd op de dag na twee jaar ziekte. Alleen bij onderdeel a; `none`: dit maximum geldt niet. -/
@[artikel "7:673e" 2]
def Compensatieverzoek.tweedeMaximum (v : Compensatieverzoek) : Option Bedragbreuk := match v.grond with
  | .ziekte z ziek besloten => (ziektedagNaPeriode v.rekengeval.laatste z ziek besloten).bind fun op => (z.dagNaTweeJaar op).map fun dag => (v.rekengeval.metEindeOp dag v.loonToen).voorKosten
  | .bedrijfseinde .. => none

/-- **Art. 7:673e lid 1 tot en met 3**: de vergoeding die het UWV op verzoek verstrekt. -/
@[artikel "7:673e" 1, artikel "7:673e" 2, artikel "7:673e" 3]
def Compensatieverzoek.vergoeding (v : Compensatieverzoek) : Bedragbreuk :=
  if v.grondVoldaan && v.rekengeval.recht && !v.vervangenDoorCao then
    let eerst := Bedragbreuk.laagste (v.verstrekt, 1) v.eersteMaximum
    v.tweedeMaximum.elim eerst (Bedragbreuk.laagste eerst)
  else (0, 1)

/-- Een werknemer in dienst sinds 1 januari 2020 die op 1 januari 2024 ziek werd, met € 3.600 per maand. Het einde is op dag `tot`, na opzegging, en de werkgever betaalde `verstrekt`. -/
def voorbeeldCompensatie (tot : Datum) (verstrekt : Nat) : Compensatieverzoek :=
  { geval := voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2020, 1, 1⟩, andersGeeindigd := some tot.nr } }, grond := .ziekte (voorbeeldZiek ⟨2024, 1, 1⟩) true none, verstrekt := verstrekt }

/-- **Wie een langdurig zieke werknemer ontslaat, krijgt de vergoeding terug, maar de maanden na twee jaar ziekte zijn voor eigen rekening.** Na zes jaar en een dag is de vergoeding € 7.200 en een eenendertigste van € 100. Duurt het dienstverband nog een half jaar langer, dan blijft dat het maximum. Wie minder betaalde, krijgt niet meer dan dat. -/
theorem art7_673e_lid2_maxima : let v := fun (t : Datum) (n : Nat) => (voorbeeldCompensatie t n).vergoeding
    (voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000).eersteMaximum = (780000, 1) ∧ (voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000).tweedeMaximum = some (720000 * 31 + 10000, 31) ∧ v ⟨2026, 6, 30⟩ 780000 = (720000 * 31 + 10000, 31) ∧ v ⟨2026, 6, 30⟩ 700000 = (700000, 1) ∧
    v ⟨2026, 1, 1⟩ 9900000 = (720000 * 31 + 10000, 31) ∧ v ⟨2025, 12, 31⟩ 720000 = (0, 1) ∧ { voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000 with loonToen := 180000 }.vergoeding = (360000 * 31 + 5000, 31) := by decide +kernel

/-- **Een jaar loonsanctie schuift de compensatie op, maar verhoogt haar niet.** Het UWV vergoedt pas als ook de verlenging van art. 7:670 lid 11 voorbij is, en rekent dan toch tot de dag na twee jaar. -/
theorem art7_673e_loonsanctie : let v (tot : Datum) := { voorbeeldCompensatie tot 9900000 with grond := .ziekte { voorbeeldZiek ⟨2024, 1, 1⟩ with verlenging := { tekortkomingWia := 364 } } true none }.vergoeding
    v ⟨2026, 12, 30⟩ = (0, 1) ∧ v ⟨2026, 12, 31⟩ = (720000 * 31 + 10000, 31) := by decide +kernel

/-- **Kosten die de werkgever had mogen aftrekken maar niet aftrok, krijgt hij ook terug.** Trok hij ze wel af, dan krijgt hij terug wat hij de werknemer betaalde. -/
theorem art7_673e_lid2_kosten : let v := voorbeeldCompensatie ⟨2026, 1, 1⟩ 700000; let k := { v with geval := { v.geval with kosten := [{ soort := .maatregel true true, bedrag := 100000 }] } }
    k.eersteMaximum = (720000 * 31 + 10000, 31) ∧ k.vergoeding = (700000, 1) ∧ { k with verstrekt := 620000 }.vergoeding = (620000, 1) ∧
    { k with geval := { k.geval with kosten := [{ soort := .maatregel true true, bedrag := 9900000 }] } }.eersteMaximum = (720000 * 31 + 10000, 31) := by decide +kernel

/-- **De dag na twee jaar klopt met het opzegverbod: op die dag is de termijn verstreken en een dag eerder niet.** Een korte onderbreking en het verlof rond een bevalling schuiven haar op, ook als de werknemer al eerder de AOW-leeftijd bereikte. -/
theorem Ziekteverloop.dagNaTweeJaar_grens : let op := Datum.nr ⟨2026, 12, 1⟩; let goed (z : Ziekteverloop) (d : Datum) := z.dagNaTweeJaar op = some d.nr ∧ z.termijnVerstreken d.nr = true ∧ z.termijnVerstreken (d.nr - 1) = false
    goed (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2026, 1, 1⟩ ∧ goed (voorbeeldTweemaalZiek ⟨2024, 7, 28⟩ (.ander 1)) ⟨2026, 1, 28⟩ ∧ goed (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 7, 29⟩ ∧ goed (voorbeeldZiekRondVerlof ⟨2024, 3, 31⟩ ⟨2024, 7, 22⟩ (.ander 0)) ⟨2026, 4, 23⟩ ∧
    { voorbeeldZiek ⟨2024, 1, 1⟩ with aow := some (Datum.nr ⟨2023, 1, 1⟩) }.dagNaTweeJaar op = some (Datum.nr ⟨2026, 1, 1⟩) ∧ (voorbeeldZiek ⟨2025, 1, 1⟩).dagNaTweeJaar op = none ∧ ({} : Ziekteverloop).dagNaTweeJaar op = none := by decide +kernel

/-- **Is de werknemer precies na de laatste getelde dag beter, dan is de dag erna al de gezochte dag.** Anders telt het volgende stuk verder, en een stuk dat niet meetelt, wordt overgeslagen. -/
theorem dagNaGeteld_grenzen : let l (t : Bool) : List Ziektestuk := [⟨1, 10, .ander 0, true⟩, ⟨15, 18, .ander 0, t⟩, ⟨21, 30, .ander 0, true⟩]
    dagNaGeteld (l true) 9 = some 10 ∧ dagNaGeteld (l true) 10 = some 11 ∧ dagNaGeteld (l true) 11 = some 16 ∧ dagNaGeteld (l false) 11 = some 22 ∧ dagNaGeteld (l false) 20 = some 31 ∧ dagNaGeteld (l false) 21 = none := by decide

/-- **Alleen ontslag wegens de ziekte telt, maar loopt een tijdelijk contract af, dan is ziek zijn op de laatste dag genoeg.** Knapte de werknemer na de opzegging nog op, dan telt de dag van de opzegging. Een opzegging van na het einde doet niet mee. -/
theorem art7_673e_lid1_a : let eind := Datum.nr ⟨2026, 6, 30⟩; let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000; let beter : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some (eind - 10) }] }
    let met (w : Arbeidseindewijze) (z : Ziekteverloop) (b : Bool) (o : Option Dag) := { v with geval := { v.geval with laatste := { v.geval.laatste with wijze := w } }, grond := .ziekte z b o }.vergoeding; let ziek := voorbeeldZiek ⟨2024, 1, 1⟩
    met .opgezegd ziek true none = (700000, 1) ∧ met .ontbonden ziek true none = (700000, 1) ∧ met .opgezegd ziek false none = (0, 1) ∧ met .nietVoortgezet ziek false none = (700000, 1) ∧ met .nietVoortgezet beter true (some (eind - 20)) = (0, 1) ∧
    met .opgezegd beter true none = (0, 1) ∧ met .opgezegd beter true (some (eind - 20)) = (700000, 1) ∧ met .opgezegd { perioden := [{ van := Datum.nr ⟨2024, 7, 2⟩ }] } true (some (eind + 30)) = (0, 1) := by decide +kernel

/-- **Een kleine werkgever die stopt door zijn pensioen of overlijdt, krijgt de vergoeding ook terug.** Hij moet minder werknemers hebben dan de grens, en het hele bedrijf moet stoppen. Voor onderdeel 2° is er nog niets. Het maximum van twee jaar ziekte geldt hier niet. -/
theorem art7_673e_lid1_b : let eind := Datum.nr ⟨2026, 6, 30⟩; let v (o : Vervaloorzaak) (n : Nat) (w : Werkgeverseinde) (u : Option Dag) := { voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000 with grond := .bedrijfseinde o n 25 w u }
    let s (n : Nat) (w : Werkgeverseinde) (u : Option Dag) := (v .eindeOnderneming n w u).vergoeding
    s 24 (.aow eind) none = (780000, 1) ∧ s 25 (.aow eind) none = (0, 1) ∧ s 24 (.aow (eind + 1)) none = (0, 1) ∧ s 24 (.aow (eind + 1)) (some (eind + 180)) = (780000, 1) ∧ s 24 (.overleden (eind - 60)) none = (780000, 1) ∧ s 24 (.overleden eind) none = (780000, 1) ∧ s 24 (.overleden (eind + 1)) none = (0, 1) ∧
    s 24 .nogNietInWerking (some (eind + 180)) = (0, 1) ∧ (v (.maatregelen true true true 26) 24 (.aow eind) none).vergoeding = (0, 1) ∧ (v .eindeOnderneming 24 (.aow eind) none).tweedeMaximum = none ∧
    { v .eindeOnderneming 24 (.aow eind) none with cao := some voorbeeldTransitiecao }.vergoeding = (0, 1) ∧ { voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000 with cao := some voorbeeldTransitiecao }.vergoeding = (700000, 1) := by decide +kernel

/-- **Ook na een beëindigingsovereenkomst krijgt de werkgever zijn geld terug**, hoewel hij de werknemer dan wettelijk niets verschuldigd was. Was er ook bij opzegging niets verschuldigd, zoals na het pensioen, dan krijgt hij niets. Zegde de werknemer zelf op, dan evenmin. -/
theorem art7_673e_lid3 : let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000; let met (d : Transitiedeel) := { v with geval := { v.geval with laatste := d } }; let samen := { v.geval.laatste with wijze := .wederzijdsGoedvinden }
    (met samen).geval.verschuldigd = (0, 1) ∧ (met samen).vergoeding = (700000, 1) ∧ (met { samen with initiatief := .werknemer }).vergoeding = (700000, 1) ∧ (met { samen with wegensLeeftijd := true }).vergoeding = (0, 1) ∧
    (met { samen with wijze := .opgezegd, initiatief := .werknemer }).vergoeding = (0, 1) := by decide +kernel

/-- **Het UWV vergoedt nooit meer dan de werkgever de werknemer gaf**, bij elk dienstverband en elke ziekte. -/
theorem Compensatieverzoek.hoogstensVerstrekt (v : Compensatieverzoek) : v.vergoeding.1 ≤ v.verstrekt * v.vergoeding.2 := by
  have l : ∀ x y : Bedragbreuk, 0 < x.2 → x.1 ≤ v.verstrekt * x.2 → 0 < (Bedragbreuk.laagste x y).2 ∧ (Bedragbreuk.laagste x y).1 ≤ v.verstrekt * (Bedragbreuk.laagste x y).2 := by
    intro x y hp hx
    unfold Bedragbreuk.laagste
    split
    · exact ⟨hp, hx⟩
    · rename_i h
      have h1 : y.1 * x.2 < x.1 * y.2 := by omega
      have h2 : x.1 * y.2 ≤ v.verstrekt * x.2 * y.2 := Nat.mul_le_mul_right _ hx
      refine ⟨Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1, Nat.le_of_mul_le_mul_right ?_ hp⟩
      rw [Nat.mul_right_comm]
      omega
  unfold Compensatieverzoek.vergoeding
  split
  · have e := l (v.verstrekt, 1) v.eersteMaximum Nat.one_pos (by simp)
    cases v.tweedeMaximum with
    | none => exact e.2
    | some m => exact (l _ m e.1 e.2).2
  · simp

/-! ## Herzien, terugvorderen en bezwaar (art. 7:673e lid 5 en 6) -/

/-- Art. 7:673e lid 5, eerste zin: herziet het UWV het besluit, omdat `toegekend` "ten onrechte of tot een te hoog bedrag" is? -/
@[artikel "7:673e" 5]
def Compensatieverzoek.herzien (v : Compensatieverzoek) (toegekend : Nat) : Bool := decide (v.vergoeding.1 < toegekend * v.vergoeding.2)

/-- Art. 7:673e lid 5, tweede zin: wat van het betaalde bedrag "wordt teruggevorderd". Zonder te hoge toekenning is dat niets. -/
@[artikel "7:673e" 5]
def Compensatieverzoek.terugvordering (v : Compensatieverzoek) (toegekend betaald : Nat) : Bedragbreuk := if v.herzien toegekend then Bedragbreuk.zonder (betaald, 1) v.vergoeding else (0, 1)

/-- Art. 7:673e lid 5, slot: de terugvordering "kan vervolgens bij dwangbevel worden ingevorderd". De rest regelt art. 4:117 Awb: `aangemaandTot` is de laatste dag van de aanmaningstermijn. -/
@[artikel "7:673e" 5]
def Compensatieverzoek.dwangbevelfeiten (v : Compensatieverzoek) (toegekend betaald : Nat) (aangemaandTot terugbetaald : Option Dag) : Awb.Art4_117_Feiten :=
  { bijWetToegekend := decide (0 < (v.terugvordering toegekend betaald).1), eindeAanmaning := aangemaandTot, volledigBetaald := terugbetaald }

/-- **Wat het UWV te veel betaalde, haalt het terug, zo nodig met een dwangbevel.** Dat kan pas na de aanmaningstermijn van de Algemene wet bestuursrecht, en niet als alles is terugbetaald. Was de toekenning juist, dan is er niets terug te halen. Was er nergens recht op, dan gaat alles terug. -/
theorem art7_673e_lid5 : let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000; let gezond := { v with grond := .ziekte {} true none }; let m (toe : Nat) (tot terug : Option Dag) := (v.dwangbevelfeiten toe toe tot terug).magUitvaardigen 100
    v.herzien 700000 = false ∧ v.herzien 700001 = true ∧ v.terugvordering 750000 750000 = (50000, 1) ∧ v.terugvordering 750000 720000 = (20000, 1) ∧ m 700001 (some 99) none = true ∧ v.terugvordering 700000 700000 = (0, 1) ∧ gezond.terugvordering 700000 700000 = (700000, 1) ∧
    m 750000 (some 99) none = true ∧ m 750000 (some 100) none = false ∧ m 750000 none none = false ∧ m 750000 (some 99) (some 100) = false ∧ m 700000 (some 99) none = false := by decide +kernel

/-- Art. 7:673e lid 6: de termijn voor de beslissing op bezwaar: dertien weken, "gerekend vanaf de dag na die waarop de termijn voor het indienen van het bezwaarschrift is verstreken". De verdaging van art. 7:10 lid 3 Awb blijft ten hoogste zes weken. -/
@[artikel "7:673e" 6]
def art7_673e_lid6_beslistermijn (eindeBezwaartermijn : Dag) (commissie : Bool) (verdaagd : Nat := 0) : Awb.Beslistermijn :=
  { Awb.beslistermijnBezwaar eindeBezwaartermijn commissie verdaagd with weken_ := 13 }

/-- **Het UWV heeft ruim twee keer zo lang om op bezwaar te beslissen als een ander bestuursorgaan**: dertien weken in plaats van zes, en ook met een adviescommissie dertien in plaats van twaalf. Liep de bezwaartermijn op zaterdag 30 mei 2026 nog tot en met maandag 1 juni, dan is de laatste dag 31 augustus. Na verdaging met zes weken wordt het 12 oktober, ook als om meer is gevraagd. Valt de laatste dag op een zaterdag, dan schuift hij niet door; de termijn van zes weken doet dat wel. -/
theorem art7_673e_lid6_en_awb : let dag (t : Awb.Beslistermijn) := Kalender.datumVan t.uitersteDag; let e := Datum.nr ⟨2026, 6, 1⟩; let za := Datum.nr ⟨2026, 5, 30⟩
    dag (art7_673e_lid6_beslistermijn e false) = ⟨2026, 8, 31⟩ ∧ dag (art7_673e_lid6_beslistermijn e true) = ⟨2026, 8, 31⟩ ∧ dag (Awb.beslistermijnBezwaar e false) = ⟨2026, 7, 13⟩ ∧ dag (Awb.beslistermijnBezwaar e true) = ⟨2026, 8, 24⟩ ∧
    dag (art7_673e_lid6_beslistermijn e false 6) = ⟨2026, 10, 12⟩ ∧ dag (art7_673e_lid6_beslistermijn e false 9) = ⟨2026, 10, 12⟩ ∧ dag (art7_673e_lid6_beslistermijn za false) = ⟨2026, 8, 29⟩ ∧ dag (Awb.beslistermijnBezwaar za false) = ⟨2026, 7, 13⟩ := by decide +kernel

/-! ## Nadere regels (art. 7:673c lid 2 en 7:673e lid 4 en 7) -/

/-- Wat art. 7:673c en 7:673e aan een ander laten om te regelen. -/
@[artikel "7:673c" 2, artikel "7:673e" 4, artikel "7:673e" 7]
inductive Compensatieregel where
  /-- Art. 7:673c lid 2: de voorwaarden voor betaling in termijnen. -/
  | termijnbetaling
  /-- Art. 7:673c lid 2, tweede zin: de verhoging. -/
  | verhoging
  /-- Art. 7:673e lid 4: nadere regels voor lid 1 onder b. -/
  | bedrijfseinde
  /-- Art. 7:673e lid 7: de aanvraag. -/
  | aanvraag
  deriving DecidableEq, Repr

/-- Art. 7:673c lid 2 en 7:673e lid 4 en 7: moet het worden geregeld ("worden … regels gesteld")? De verhoging "kan worden bepaald"; zonder voorwaarden van de Minister kan niet in termijnen worden betaald. -/
@[artikel "7:673c" 2, artikel "7:673e" 4, artikel "7:673e" 7]
def Compensatieregel.verplicht : Compensatieregel → Bool
  | .termijnbetaling | .verhoging => false
  | .bedrijfseinde | .aanvraag => true

/-- Art. 7:673c lid 2 en 7:673e lid 4 en 7: regelt de Minister van Sociale Zaken en Werkgelegenheid het, of een algemene maatregel van bestuur? -/
@[artikel "7:673c" 2, artikel "7:673e" 4, artikel "7:673e" 7]
def Compensatieregel.bijMinisterieleRegeling (r : Compensatieregel) : Bool := r != .bedrijfseinde

/-- **Voor de stoppende kleine werkgever moet er een algemene maatregel van bestuur zijn; de aanvraag regelt de Minister.** -/
theorem Compensatieregel.wie (r : Compensatieregel) : (r.verplicht = true ∧ r.bijMinisterieleRegeling = true ↔ r = .aanvraag) ∧ (r.bijMinisterieleRegeling = false ↔ r = .bedrijfseinde) ∧ (r.verplicht = false ↔ r = .termijnbetaling ∨ r = .verhoging) := by cases r <;> decide

end Wetgeving.BurgerlijkWetboek
