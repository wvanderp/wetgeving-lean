import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangbevel
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Ontslagtoestemming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Transitievergoeding

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: cao, insolventie en compensatie bij de transitievergoeding (art. 7:673b, 7:673c en 7:673e)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wanneer een cao de transitievergoeding vervangt (`Transitiecao.vervangt`), wanneer de werkgever haar niet of in delen betaalt (`Transitieschuld`), en wat hij van het UWV terugkrijgt (`Compensatieverzoek.vergoeding`). Art. 7:673a en 7:673d zijn vervallen. Bedragen in centen, als breuk; `none`: het bedrag is niet te zeggen, omdat een maximum van art. 7:673 lid 2 ontbreekt en ertoe doet.

**Lezingen.**
1. *De cao (7:673b lid 2).* Eén vereniging die aan de eisen voldoet, is genoeg, op de dag waarop de cao is gesloten. Lid 2 geldt niet voor een regeling van een bestuursorgaan. Zo leest `Ontslagtoestemming.lean` ook art. 7:671a lid 3, dat dezelfde eisen stelt. Andere lezing: elke vereniging moet voldoen.
2. *De voorziening (7:673b lid 1 onder b).* Een voorziening tegen werkloosheid, een redelijke financiële vergoeding, of allebei. Het recht erop moet uit dezelfde cao of regeling komen. De cao of regeling moet gelden op de laatste dag van de arbeidsovereenkomst en voor deze werknemer. Andere lezing: de dag van de opzegging telt, of een cao werkt na haar einde nog door.
3. *Niet langer verschuldigd (7:673c lid 1).* Wat nog niet is betaald, vervalt en herleeft niet; wat is betaald, blijft betaald. Alleen een insolventie die nog duurde op de dag na het einde van de arbeidsovereenkomst, of die later begon, telt. Zo leest `EindeVanRechtswege.lean` dezelfde woorden in art. 7:668 lid 3. Andere lezing: na de insolventie is zij weer verschuldigd.
4. *In termijnen (7:673c lid 2).* Het bedrag blijft gelijk, tenzij de regeling een verhoging geeft; alleen de dagen waarop delen opeisbaar worden, verschuiven. Na de laatste dag is alles opeisbaar.
5. *Na de periode (7:673e lid 1 onder a).* De periode van art. 7:670 lid 1 en 11 is verstreken op de laatste dag van de arbeidsovereenkomst, of al op de dag van de opzegging, de ontbinding of het sluiten van de beëindigingsovereenkomst. Dat laatste telt als de werknemer daarna nog opknapte. Bij een einde van rechtswege telt alleen de laatste dag.
6. *De dag na twee jaar (7:673e lid 2).* De eerste dag nadat twee jaar ongeschiktheid is verstreken, geteld zoals in art. 7:670 lid 1, met de samentelling van de laatste zin. De verlenging van lid 11 telt hier niet: de tekst noemt alleen "de termijn van twee jaar, bedoeld in artikel 670, lid 1, onderdeel a". De zes weken na de AOW-leeftijd zijn ook geen termijn van twee jaar. Gerekend wordt met de overeenkomst met dezelfde of een opvolgende werkgever die op die dag liep; werk bij een ander telt niet. Was er toen nog geen, dan is dit maximum nul. Viel de dag in een tussenpoos, dan telt de tijd tot die tussenpoos. Liepen er twee overeenkomsten bij werkgevers die allebei door de laatste zijn opgevolgd maar niet elkaars opvolger zijn, dan telt alleen die het langst doorliep, en bij gelijke stand de eerste: de tweede zin gaat over het einde van één overeenkomst. Andere lezing: de tijd bij allebei telt, want bij het echte einde wordt ook alles samengeteld. Latere overeenkomsten en wat daarbij is betaald, tellen niet mee, en van eerdere telt de tijd tot en met die dag. Of bij een eerder einde een vergoeding was verschuldigd, hangt af van hoe de overeenkomsten echt liepen.
7. *Wat is verstrekt (7:673e lid 2).* Het geld dat de werknemer kreeg. Kosten die de werkgever in mindering bracht, horen daar niet bij; zij verhogen alleen het maximum, zodat wie ze niet aftrok de volle vergoeding terugkrijgt. Andere lezing: de afgetrokken kosten worden ook vergoed.
8. *Beëindigingsovereenkomst (7:673e lid 3).* Gerekend alsof de werkgever op dezelfde dag had opgezegd. Andere lezing: als de werknemer het initiatief nam, is er ook dan niets verschuldigd.
9. *Onder b, 2°.* Dit onderdeel is nog niet in werking en geeft dus geen vergoeding.
10. *Bereikt of is overleden (7:673e lid 1 onder b, 1° en 3°).* De leeftijd is bereikt, of de werkgever overleden, uiterlijk op de laatste dag van de arbeidsovereenkomst, tenzij de algemene maatregel van bestuur van lid 4 een andere dag geeft.
11. *Dertien weken (7:673e lid 6).* Alleen lid 1 van art. 7:10 Awb wijkt. Verdagen, opschorten en verder uitstel (lid 2 tot en met 4) kunnen nog. Dertien weken is te lang voor de Algemene termijnenwet: een einde in het weekend schuift niet door.
12. *Een te hoog bedrag (7:673e lid 5).* Het UWV betaalt hele centen en mag een deel van een cent naar boven afronden. Pas wat daarboven komt, is te hoog. Andere lezing: elk verschil telt.
13. *Onverschuldigd betaald (7:673e lid 5, tweede zin).* Ook wat boven een juiste toekenning is betaald: voor dat deel is er geen besluit dat de betaling draagt. Andere lezing: dit lid geldt alleen na een herziening, en voor een te hoge betaling geldt het gewone recht. Is de vergoeding niet te zeggen omdat een maximum ontbreekt, dan staat wel vast dat zij niet hoger is dan wat is verstrekt en dan het maximum dat wel bekend is; herzien en terugvorderen kan dan voor zover dat vaststaat.

**Invoer.** Of de cao voor deze werknemer geldt. Hoeveel werknemers de werkgever van onderdeel b hooguit mag hebben, de voorwaarden voor betaling in termijnen en het percentage van de verhoging: die staan in regelingen die niet in Lean staan. Het loon op de dag na twee jaar ziekte. Of de betaling tot onaanvaardbare gevolgen leidt.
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
  /-- De eerste dag waarop zij geldt. -/
  van : Dag := gesloten
  /-- De laatste dag waarop zij geldt; `none`: er is geen einddag. -/
  totEnMet : Option Dag := none
  /-- Geldt zij voor deze arbeidsovereenkomst: valt die onder haar werkingssfeer en zijn partijen eraan gebonden? -/
  geldtVoorWerknemer : Bool := true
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

/-- Art. 7:673b lid 1 en 2: vervangt deze cao of regeling de transitievergoeding bij een einde op dag `einde` wegens deze omstandigheden? -/
@[artikel "7:673b" 1, artikel "7:673b" 2]
def Transitiecao.vervangt (c : Transitiecao) (wegens : Ontslagomstandigheden) (einde : Dag) : Bool :=
  decide (c.van ≤ einde) && c.totEnMet.all (einde ≤ ·) && c.geldtVoorWerknemer &&
  art7_673b_dwang.beding c.bron true == .geldig && wegens.bedrijfseconomisch && (c.tegenWerkloosheid || c.redelijkeVergoeding) && (c.bron != .cao || c.verenigingen.any (·.voldoet c.gesloten))

/-- Art. 7:673 met 7:673b: wat de werkgever verschuldigd is, als er misschien een cao geldt. -/
@[artikel "7:673b" 1]
def Transitiegeval.verschuldigdMetCao (g : Transitiegeval) (cao : Option Transitiecao) (wegens : Ontslagomstandigheden) : Option Bedragbreuk :=
  if cao.any fun c => g.laatste.dienst.laatsteDag.any (c.vervangt wegens) then some (0, 1) else g.verschuldigd

/-- Een cao die de voorbeeldbond op 1 januari 2026 sloot, met begeleiding naar ander werk. -/
def voorbeeldTransitiecao : Transitiecao := { gesloten := Datum.nr ⟨2026, 1, 1⟩, verenigingen := [voorbeeldBond], tegenWerkloosheid := true }

/-- **Een cao kan de transitievergoeding alleen schrappen als er iets redelijks voor terugkomt.** Hulp naar werk of een redelijk bedrag is elk genoeg. Het moet gaan om een reorganisatie of sluiting, en de bond moet aan dezelfde eisen voldoen als bij een ontslagcommissie. In het contract zelf kan het niet. -/
theorem art7_673b_eisen : let c := voorbeeldTransitiecao; let e := Datum.nr ⟨2026, 6, 30⟩; let sluiting := Ontslagomstandigheden.vervallen .eindeOnderneming; let jong : Caovereniging := { voorbeeldBond with rechtsbevoegdSinds := Datum.nr ⟨2024, 1, 2⟩ }
    c.vervangt sluiting e = true ∧ c.vervangt (.vervallen (.maatregelen true true true 26)) e = true ∧ c.vervangt (.vervallen (.maatregelen true true true 25)) e = false ∧ c.vervangt (.verstoord true true) e = false ∧ c.vervangt (.langdurigZiek true ⟨26, 26⟩) e = false ∧
    { c with tegenWerkloosheid := false }.vervangt sluiting e = false ∧ { c with tegenWerkloosheid := false, redelijkeVergoeding := true }.vervangt sluiting e = true ∧ { c with verenigingen := [jong] }.vervangt sluiting e = false ∧ { c with verenigingen := [jong, voorbeeldBond] }.vervangt sluiting e = true ∧
    { c with bron := .schriftelijk }.vervangt sluiting e = false ∧ { c with bron := .mondeling }.vervangt sluiting e = false ∧ { c with bron := .bestuursorgaan, verenigingen := [] }.vervangt sluiting e = true := by decide +kernel

/-- **Een cao die al is afgelopen of nog moet ingaan, schrapt niets**, en een cao voor een andere bedrijfstak ook niet. De eerste en de laatste dag tellen mee. -/
theorem art7_673b_looptijd : let c := { voorbeeldTransitiecao with van := Datum.nr ⟨2026, 2, 1⟩, totEnMet := some (Datum.nr ⟨2026, 12, 31⟩) }; let v (c : Transitiecao) (d : Datum) := c.vervangt (.vervallen .eindeOnderneming) d.nr; let g := voorbeeldTransitie voorbeeldTransitiedeel; let wegens := Ontslagomstandigheden.vervallen .eindeOnderneming
    v c ⟨2026, 1, 31⟩ = false ∧ v c ⟨2026, 2, 1⟩ = true ∧ v c ⟨2026, 12, 31⟩ = true ∧ v c ⟨2027, 1, 1⟩ = false ∧ v { c with geldtVoorWerknemer := false } ⟨2026, 6, 30⟩ = false ∧ v voorbeeldTransitiecao ⟨2025, 12, 31⟩ = false ∧
    g.verschuldigdMetCao (some c) wegens = some (0, 1) ∧ g.verschuldigdMetCao (some { c with totEnMet := some (Datum.nr ⟨2026, 6, 29⟩) }) wegens = some (1200000, 1) ∧ g.verschuldigdMetCao (some { c with geldtVoorWerknemer := false }) wegens = some (1200000, 1) := by decide +kernel

/-- **Wie door een cao niets krijgt, krijgt het ook later niet alsnog dubbel.** De waarde van de voorziening gaat af van een latere transitievergoeding waarin dezelfde jaren meetellen (art. 7:673 lid 5 onder b). Zonder geldige cao blijft de vergoeding verschuldigd. -/
theorem art7_673b_en_7_673_lid5 : let sluiting := Ontslagomstandigheden.vervallen .eindeOnderneming; let g := voorbeeldTransitie voorbeeldTransitiedeel
    g.verschuldigdMetCao (some voorbeeldTransitiecao) sluiting = some (0, 1) ∧ g.verschuldigdMetCao none sluiting = some (1200000, 1) ∧ g.verschuldigdMetCao (some { voorbeeldTransitiecao with verenigingen := [] }) sluiting = some (1200000, 1) ∧
    (voorbeeldDrieTransities ({ · with voorziening := some 90000 }) id).verschuldigdMetCao none sluiting = some (270000, 1) := by decide +kernel

/-- **Dezelfde bond kan een ontslagcommissie instellen en de transitievergoeding vervangen**: art. 7:671a lid 3 en 7:673b lid 2 vragen hetzelfde. -/
theorem art7_673b_lid2_en_7_671a (c : Ontslagcommissie) (h : c.aangewezen = true) (einde : Dag) (he : c.gesloten ≤ einde) : ({ bron := c.bron, gesloten := c.gesloten, verenigingen := c.verenigingen, redelijkeVergoeding := true } : Transitiecao).vervangt (.vervallen .eindeOnderneming) einde = true := by
  simp only [Ontslagcommissie.aangewezen, Bool.and_eq_true] at h
  have hd : ∀ b, collectieveBronnen.contains b = true → (art7_673b_dwang.beding b true == .geldig) = true := by intro b; cases b <;> decide
  simp [Transitiecao.vervangt, Ontslagomstandigheden.bedrijfseconomisch, Vervaloorzaak.voldoet, hd _ h.1.1.1, h.2, he]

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
def voorbeeldTransitieschuld : Transitieschuld := { bedrag := (voorbeeldTransitie voorbeeldTransitiedeel).verschuldigd.getD (0, 1), einde := Datum.nr ⟨2026, 6, 30⟩ }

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
  /-- b. `werknemers`: hoeveel hij er in dienst had; `grens`: het aantal van de algemene maatregel van bestuur. `uiterlijk`: de laatste dag waarop hij de leeftijd kan bereiken of kan overlijden, als die maatregel (lid 4) die geeft; `none`: de laatste dag van de arbeidsovereenkomst (lezing 10). -/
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

/-- De overeenkomst tot en met dag `dag`. Loopt zij langer, dan valt ook weg wat bij het latere einde is betaald of verstrekt. -/
@[artikel "7:673e" 2]
def Transitiedeel.totDag (d : Transitiedeel) (dag : Dag) : Transitiedeel :=
  if d.dienst.laatsteDag.all (dag < ·) then { d with dienst := { d.dienst with andersGeeindigd := some dag }, betaald := false, voorziening := none } else d

/-- **Wat op de gekozen dag zelf al was geëindigd en betaald, blijft staan; wat later eindigde, wordt ingekort en de betaling van later vervalt.** Een overeenkomst zonder einde loopt tot en met die dag. -/
theorem Transitiedeel.totDag_grenzen : let d : Transitiedeel := { dienst := { ingang := 10, duur := .totEnMet 20 }, maandloon := 1, betaald := true, voorziening := some 5 }; let na (d : Transitiedeel) (dag : Dag) := let t := d.totDag dag; (t.dienst.laatsteDag, t.betaald, t.voorziening)
    na d 20 = (some 20, true, some 5) ∧ na d 21 = (some 20, true, some 5) ∧ na d 19 = (some 19, false, none) ∧ na { d with dienst := { ingang := 10 } } 15 = (some 15, false, none) := by decide

/-- De overeenkomst die het laatst eindigt; `none`: de lijst is leeg. Bij gelijke stand de eerste. -/
def Transitiedeel.langstLopend (l : List Transitiedeel) : Option Transitiedeel := l.foldl (fun beste d => match beste with
  | none => some d
  | some b => if b.dienst.laatsteDag.any fun x => d.dienst.laatsteDag.all (x < ·) then some d else some b) none

/-- **Een overeenkomst zonder einde loopt het langst; eindigen er twee op dezelfde dag, dan telt de eerste.** Het maakt niet uit in welke volgorde zij staan. -/
theorem Transitiedeel.langstLopend_grenzen : let c (w : Nat) (d : Dienstduur) : Transitiedeel := { dienst := { ingang := 1, duur := d, werkgever := w }, maandloon := 1 }; let wie (l : List Transitiedeel) := (Transitiedeel.langstLopend l).map (·.dienst.werkgever)
    wie [] = none ∧ wie [c 1 (.totEnMet 10), c 2 (.totEnMet 20)] = some 2 ∧ wie [c 1 (.totEnMet 20), c 2 (.totEnMet 10)] = some 1 ∧ wie [c 1 (.totEnMet 10), c 2 (.totEnMet 10)] = some 1 ∧
    wie [c 1 (.totEnMet 10), c 2 .onbepaald] = some 2 ∧ wie [c 1 .onbepaald, c 2 (.totEnMet 10)] = some 1 := by decide

/-- Art. 7:673e lid 2, tweede zin: "de arbeidsovereenkomst" waarvan het einde op dag `dag` wordt gedacht. Dat is de laatste, als die toen al liep. Anders de overeenkomst met dezelfde of een opvolgende werkgever die op die dag liep, en bij meer de langst lopende. Viel de dag in een tussenpoos, dan de samengetelde overeenkomst die daarvoor het laatst eindigde (lezing 6). -/
@[artikel "7:673e" 2]
def Transitiegeval.overeenkomstOp (g : Transitiegeval) (dag : Dag) : Option Transitiedeel :=
  let keten := (g.reeks g.posten g.laatste).map (·.1)
  if g.laatste.geheel.loopt dag then some g.laatste else
    Transitiedeel.langstLopend (g.eerdere.filter fun d => d.geheel.loopt dag && (({ opvolgers := g.opvolgers } : Opvolgmaat).verwant d.dienst.werkgever g.laatste.dienst.werkgever || keten.contains d)) <|>
    Transitiedeel.langstLopend (keten.filter (·.dienst.laatsteDag.any (· < dag)))

/-- Legt bij een eerdere overeenkomst vast welke andere haar echt voortzette of opvolgde, zodat het inkorten van die andere niets verandert aan wat toen was verschuldigd. `alle`: de overeenkomsten zoals zij echt liepen. -/
@[artikel "7:673e" 2, artikel "7:673" 1]
def Transitiedeel.metEchteOpvolger (d : Transitiedeel) (alle : List Arbeidscontract) : Transitiedeel :=
  let los := { d with opvolgend := none }
  let kandidaten := alle ++ d.opvolgend.toList
  { d with opvolgend := kandidaten.find? (los.aansluitendVoortgezet [·]) <|> kandidaten.find? (los.opvolgingGesloten [·]) <|> d.opvolgend }

/-- Art. 7:673e lid 2, tweede zin: het geval zoals het was geweest "bij het beëindigen of niet voortzetten van de arbeidsovereenkomst op" dag `dag`, met het loon van toen. De overeenkomst van die dag (`overeenkomstOp`) eindigt dan op de manier waarop de laatste echt eindigde; wat later inging, telt niet mee. `none`: er was toen nog geen overeenkomst met deze of een opvolgende werkgever. -/
@[artikel "7:673e" 2]
def Transitiegeval.metEindeOp (g : Transitiegeval) (dag : Dag) (loon : Nat) : Option Transitiegeval := (g.overeenkomstOp dag).map fun d =>
  let nu := (d.totDag dag).geheel
  let dienst := if g.laatste.wijze == .nietVoortgezet then { nu with duur := .totEnMet (nu.laatsteDag.getD dag), andersGeeindigd := none } else nu
  { g with
    eerdere := (((g.eerdere ++ [g.laatste]).erase d).filter (·.geheel.ingang ≤ dag)).map fun e => (e.metEchteOpvolger (g.dienstenVoor e)).totDag dag
    laatste := { g.laatste with dienst := dienst, maandloon := loon, opvolgend := none, vereiste := {}, naVast := [], oorsprong := d.oorsprong } }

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
  | .bedrijfseinde oorzaak .. => v.cao.any fun c => v.geval.laatste.dienst.laatsteDag.any (c.vervangt (.vervallen oorzaak))

/-- Art. 7:673e lid 2, eerste zin: het bedrag dat de werkgever verschuldigd is, "verhoogd met de kosten die … in mindering mogen worden gebracht". -/
@[artikel "7:673e" 2]
def Compensatieverzoek.eersteMaximum (v : Compensatieverzoek) : Option Bedragbreuk :=
  v.rekengeval.verschuldigd.bind fun b => v.rekengeval.voorKosten.map fun vol => Bedragbreuk.plus b (Bedragbreuk.laagste (v.rekengeval.aftrekbareKosten, 1) vol)

/-- Art. 7:673e lid 2, tweede en derde zin: de dag na twee jaar ziekte, waarop het tweede maximum wordt berekend. Alleen bij onderdeel a; `none`: dat maximum geldt niet. -/
@[artikel "7:673e" 2]
def Compensatieverzoek.maximumdag (v : Compensatieverzoek) : Option Dag := match v.grond with
  | .ziekte z ziek besloten => (ziektedagNaPeriode v.rekengeval.laatste z ziek besloten).bind z.dagNaTweeJaar
  | .bedrijfseinde .. => none

/-- Art. 7:673e lid 2, tweede zin: het bedrag, voor aftrek van kosten, als de overeenkomst op dag `dag` was geëindigd. Was de werknemer toen nog niet bij deze of een opvolgende werkgever in dienst, dan is dat nul. -/
@[artikel "7:673e" 2]
def Compensatieverzoek.tweedeMaximum (v : Compensatieverzoek) (dag : Dag) : Option Bedragbreuk := match v.rekengeval.metEindeOp dag v.loonToen with
  | some g => g.voorKosten
  | none => some (0, 1)

/-- Art. 7:673e lid 2: de maxima die hier gelden, elk met wat het in elk geval is als het zelf onbekend is. -/
@[artikel "7:673e" 2]
def Compensatieverzoek.maxima (v : Compensatieverzoek) : List (Option Bedragbreuk × Bedragbreuk) :=
  (v.eersteMaximum, v.rekengeval.voorKostenMinstens) :: v.maximumdag.toList.map fun dag =>
    (v.tweedeMaximum dag, (v.rekengeval.metEindeOp dag v.loonToen).elim (0, 1) (·.voorKostenMinstens))

/-- Art. 7:673e lid 2: het laagste van wat is verstrekt en de maxima die bekend zijn. Hoger is de vergoeding nooit. -/
@[artikel "7:673e" 2]
def Compensatieverzoek.hoogstens (v : Compensatieverzoek) : Bedragbreuk := (v.maxima.filterMap (·.1)).foldl Bedragbreuk.laagste (v.verstrekt, 1)

/-- **Art. 7:673e lid 1 tot en met 3**: de vergoeding die het UWV op verzoek verstrekt. Een onbekend maximum doet er niet toe als het in elk geval niet lager is dan de rest; anders is de vergoeding onbekend (`none`). -/
@[artikel "7:673e" 1, artikel "7:673e" 2, artikel "7:673e" 3]
def Compensatieverzoek.vergoeding (v : Compensatieverzoek) : Option Bedragbreuk :=
  if v.grondVoldaan && v.rekengeval.recht && !v.vervangenDoorCao then
    if v.maxima.all fun (m, minstens) => m.isSome || decide (v.hoogstens.1 * minstens.2 ≤ minstens.1 * v.hoogstens.2) then some v.hoogstens else none
  else some (0, 1)

/-- Een werknemer in dienst sinds 1 januari 2020 die op 1 januari 2024 ziek werd, met € 3.600 per maand. Het einde is op dag `tot`, na opzegging, en de werkgever betaalde `verstrekt`. -/
def voorbeeldCompensatie (tot : Datum) (verstrekt : Nat) : Compensatieverzoek :=
  { geval := voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2020, 1, 1⟩, andersGeeindigd := some tot.nr } }, grond := .ziekte (voorbeeldZiek ⟨2024, 1, 1⟩) true none, verstrekt := verstrekt }

/-- **Wie een langdurig zieke werknemer ontslaat, krijgt de vergoeding terug, maar de maanden na twee jaar ziekte zijn voor eigen rekening.** Na zes jaar en een dag is de vergoeding € 7.200 en een eenendertigste van € 100. Duurt het dienstverband nog een half jaar langer, dan blijft dat het maximum. Wie minder betaalde, krijgt niet meer dan dat. -/
theorem art7_673e_lid2_maxima : let v := fun (t : Datum) (n : Nat) => (voorbeeldCompensatie t n).vergoeding
    (voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000).eersteMaximum = some (780000, 1) ∧ (voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000).maximumdag = some (Datum.nr ⟨2026, 1, 1⟩) ∧ (voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000).tweedeMaximum (Datum.nr ⟨2026, 1, 1⟩) = some (720000 * 31 + 10000, 31) ∧ v ⟨2026, 6, 30⟩ 780000 = some (720000 * 31 + 10000, 31) ∧ v ⟨2026, 6, 30⟩ 700000 = some (700000, 1) ∧
    v ⟨2026, 1, 1⟩ 9900000 = some (720000 * 31 + 10000, 31) ∧ v ⟨2025, 12, 31⟩ 720000 = some (0, 1) ∧ { voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000 with loonToen := 180000 }.vergoeding = some (360000 * 31 + 5000, 31) := by decide +kernel

/-- **Viel de dag na twee jaar ziekte nog in een eerder contract, dan telt alleen de tijd tot en met die dag.** Twee aansluitende contracten, van 1 januari 2022 tot en met 30 juni 2025 en daarna tot en met 30 juni 2026, en ziek vanaf 1 januari 2023: de dag is 1 januari 2025, dus 36 maanden en een dag in plaats van 54. Of het laatste contract afliep of werd opgezegd, maakt niet uit. Is bij een einde na die dag betaald, dan telt die aftrek voor het tweede maximum niet, maar voor het eerste wel; een betaling van ervoor gaat van allebei af. -/
theorem art7_673e_lid2_eerderContract (w : Arbeidseindewijze) (h : w ≠ .wederzijdsGoedvinden) : let deel (van tot : Datum) (b : Bool) : Transitiedeel := { voorbeeldTransitiedeel with wijze := .nietVoortgezet, betaald := b, dienst := { ingang := van.nr, duur := .totEnMet tot.nr } }
    let v (een : Transitiedeel) (twee : Datum) : Compensatieverzoek := { geval := { voorbeeldTransitie { deel twee ⟨2026, 6, 30⟩ false with wijze := w } with eerdere := [een] }, grond := .ziekte (voorbeeldZiek ⟨2023, 1, 1⟩) true none, verstrekt := 9900000 }; let dag := Datum.nr ⟨2025, 1, 1⟩
    let aan := v (deel ⟨2022, 1, 1⟩ ⟨2025, 6, 30⟩ false) ⟨2025, 7, 1⟩; let later := v (deel ⟨2022, 1, 1⟩ ⟨2025, 5, 31⟩ true) ⟨2025, 7, 1⟩; let ervoor := v (deel ⟨2022, 1, 1⟩ ⟨2024, 6, 30⟩ true) ⟨2024, 8, 1⟩
    aan.maximumdag = some dag ∧ aan.eersteMaximum = some (540000, 1) ∧ aan.tweedeMaximum dag = some (360000 * 31 + 10000, 31) ∧ aan.vergoeding = some (360000 * 31 + 10000, 31) ∧
    later.eersteMaximum = some (120000, 1) ∧ later.tweedeMaximum dag = some (360000 * 31 + 10000, 31) ∧ ervoor.eersteMaximum = some (230000, 1) ∧ ervoor.tweedeMaximum dag = some (50000 * 31 + 10000, 31) ∧
    aan.tweedeMaximum (Datum.nr ⟨2021, 12, 31⟩) = some (0, 1) ∧ aan.tweedeMaximum (Datum.nr ⟨2025, 7, 1⟩) = some (420000 * 31 + 10000, 31) := by
  cases w <;> first | exact absurd rfl h | decide +kernel

/-- **Een baan bij een ander en een kort contract ernaast veranderen het maximum niet.** Het lange contract loopt van 1 januari 2022 tot en met 30 juni 2026 en de dag is 1 januari 2025: 36 maanden en een dag, wat er ook naast loopt of liep. Is het lange contract al op 30 juni 2025 opgevolgd door een nieuw, dan is het ook zo. Werkte hij op die dag nog alleen bij een vreemde werkgever, dan is het maximum nul; was dat een opvolger, dan telt die tijd mee. Viel de dag tussen twee contracten, dan telt de tijd daarvoor, hier 35 maanden. -/
theorem art7_673e_lid2_welkeOvereenkomst : let d (j m t : Nat) := Datum.nr ⟨j, m, t⟩; let c (w : Nat) (van tot : Dag) : Transitiedeel := { voorbeeldTransitiedeel with dienst := { ingang := van, duur := .totEnMet tot, werkgever := w } }; let dag := d 2025 1 1
    let t (l : List Transitiedeel) (laatste : Transitiedeel) (o : List (Nat × Nat)) := ({ geval := { voorbeeldTransitie laatste with eerdere := l, opvolgers := o }, grond := .ziekte (voorbeeldZiek ⟨2023, 1, 1⟩) true none, verstrekt := 9900000 } : Compensatieverzoek).tweedeMaximum dag
    let lang := c 0 (d 2022 1 1) (d 2026 6 30); let een := c 0 (d 2022 1 1) (d 2025 6 30); let twee := c 0 (d 2025 7 1) (d 2026 6 30); let goed := some (360000 * 31 + 10000, 31)
    (∀ w ∈ [0, 1], ∀ tot ∈ [d 2024 8 31, dag, d 2025 3 31], t [c w (d 2024 6 1) tot] lang [] = goed ∧ t [een, c w (d 2024 6 1) tot] twee [] = goed) ∧ t [een, c 1 (d 2024 6 1) (d 2025 8 31)] twee [] = goed ∧
    t [c 1 (d 2022 1 1) (d 2025 6 30)] twee [] = some (0, 1) ∧ t [c 1 (d 2022 1 1) (d 2025 6 30)] twee [(1, 0)] = goed ∧ t [c 1 (d 2022 1 1) (d 2024 6 30), c 2 (d 2024 7 1) (d 2025 6 30)] twee [(1, 2), (2, 0)] = goed ∧
    t [c 2 (d 2022 1 1) (d 2025 2 28), c 1 (d 2025 3 1) (d 2025 6 30)] twee [(2, 1), (1, 0)] = goed ∧
    t [c 0 (d 2022 1 1) (d 2024 11 30)] (c 0 (d 2025 3 1) (d 2026 6 30)) [] = some (350000, 1) ∧ t [c 0 (d 2012 1 1) (d 2014 12 31)] twee [] = some (0, 1) := by decide +kernel

/-- **Werkte hij op die dag bij twee werkgevers die allebei zijn opgevolgd, maar niet door elkaar, dan telt alleen het contract dat het langst doorliep** (lezing 6). Dat is hier 36 maanden en een dag en niet de 60 van de ander. Zijn die twee wel elkaars opvolger, dan telt ook de langere tijd mee. -/
theorem art7_673e_lid2_tweeOpvolgers : let d (j m t : Nat) := Datum.nr ⟨j, m, t⟩; let c (w : Nat) (van tot : Dag) : Transitiedeel := { voorbeeldTransitiedeel with dienst := { ingang := van, duur := .totEnMet tot, werkgever := w } }
    let t (o : List (Nat × Nat)) := ({ geval := { voorbeeldTransitie (c 0 (d 2025 7 1) (d 2026 6 30)) with eerdere := [c 2 (d 2020 1 1) (d 2025 5 31), c 1 (d 2022 1 1) (d 2025 6 30)], opvolgers := o }, grond := .ziekte (voorbeeldZiek ⟨2023, 1, 1⟩) true none, verstrekt := 9900000 } : Compensatieverzoek).tweedeMaximum (d 2025 1 1)
    t [(1, 0), (2, 0)] = some (360000 * 31 + 10000, 31) ∧ t [(1, 0), (2, 0), (1, 2)] = some (600000 * 31 + 10000, 31) := by decide +kernel

/-- **Begon het tweede contract op de laatste dag van het eerste, dan was het eerste voortgezet en gaat wat toen is betaald er niet af.** De dag na twee jaar is hier juist die dag, 1 januari 2025: het maximum blijft € 3.603,23 en wordt niet nul. Hetzelfde als het tweede contract een dag later begint. Is het eerste contract stilzwijgend voortgezet, dan telt het vanaf de eerste dag mee. -/
theorem art7_673e_lid2_echteEinddagen : let dag := Datum.nr ⟨2025, 1, 1⟩; let a : Transitiedeel := { voorbeeldTransitiedeel with wijze := .nietVoortgezet, betaald := true, dienst := { ingang := Datum.nr ⟨2022, 1, 1⟩, duur := .totEnMet dag } }
    let b (i : Dag) : Transitiedeel := { voorbeeldTransitiedeel with wijze := .nietVoortgezet, dienst := { ingang := i, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩) } }; let t (l : List Transitiedeel) (laatste : Transitiedeel) := ({ geval := { voorbeeldTransitie laatste with eerdere := l }, grond := .ziekte (voorbeeldZiek ⟨2023, 1, 1⟩) true none, verstrekt := 9900000 } : Compensatieverzoek).tweedeMaximum dag
    let goed := some (360000 * 31 + 10000, 31)
    t [a] (b dag) = goed ∧ t [a] (b (dag + 1)) = goed ∧ t [] { b (dag + 1) with oorsprong := some a.dienst } = goed ∧ t [a] { b (dag + 1) with oorsprong := some a.dienst } = goed := by decide +kernel

/-- **Ook voor het tweede maximum telt B zoals zij was gesloten.** A eindigde op 30 juni 2023 en daarbij is € 1.200 betaald. B was die dag gesloten, begon op 1 oktober 2023, liep na een jaar door en was toen vast. De gekozen dag is 1 januari 2025. Kon B bij het sluiten niet tussentijds worden opgezegd, dan was die € 1.200 verschuldigd en gaat zij eraf: 15 maanden en een dag in plaats van 27. -/
theorem art7_673e_lid2_zoalsGesloten : let b (t : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2023, 10, 1⟩, aangegaan := Datum.nr ⟨2023, 6, 30⟩, duur := .totEnMet (Datum.nr ⟨2024, 9, 30⟩), tussentijds := t }; let a : Transitiedeel := { voorbeeldJaarNietVoortgezet with betaald := true, dienst := { ingang := Datum.nr ⟨2022, 7, 1⟩, duur := .totEnMet (Datum.nr ⟨2023, 6, 30⟩) } }
    let t (b : Arbeidscontract) := ({ geval := { voorbeeldTransitie { voorbeeldTransitiedeel with dienst := { ingang := Datum.nr ⟨2024, 10, 1⟩, andersGeeindigd := some (Datum.nr ⟨2026, 6, 30⟩) }, oorsprong := some b } with eerdere := [a] }, grond := .ziekte (voorbeeldZiek ⟨2023, 1, 1⟩) true none, verstrekt := 9900000 } : Compensatieverzoek).tweedeMaximum (Datum.nr ⟨2025, 1, 1⟩)
    t (b []) = some (150000 * 31 + 10000, 31) ∧ t (b [.werkgever, .werknemer]) = some (270000 * 31 + 10000, 31) := by decide +kernel

/-- **Een jaar loonsanctie schuift de compensatie op, maar verhoogt haar niet.** Het UWV vergoedt pas als ook de verlenging van art. 7:670 lid 11 voorbij is, en rekent dan toch tot de dag na twee jaar. -/
theorem art7_673e_loonsanctie : let v (tot : Datum) := { voorbeeldCompensatie tot 9900000 with grond := .ziekte { voorbeeldZiek ⟨2024, 1, 1⟩ with verlengingen := [{ eersteDag := Datum.nr ⟨2024, 1, 1⟩, wiaTekortWerkgever := 364 }] } true none }.vergoeding
    v ⟨2026, 12, 30⟩ = some (0, 1) ∧ v ⟨2026, 12, 31⟩ = some (720000 * 31 + 10000, 31) := by decide +kernel

/-- **Kosten die de werkgever had mogen aftrekken maar niet aftrok, krijgt hij ook terug.** Trok hij ze wel af, dan krijgt hij terug wat hij de werknemer betaalde. -/
theorem art7_673e_lid2_kosten : let v := voorbeeldCompensatie ⟨2026, 1, 1⟩ 700000; let k := { v with geval := { v.geval with kosten := [{ soort := .maatregel true true, bedrag := 100000 }] } }
    k.eersteMaximum = some (720000 * 31 + 10000, 31) ∧ k.vergoeding = some (700000, 1) ∧ { k with verstrekt := 620000 }.vergoeding = some (620000, 1) ∧
    { k with geval := { k.geval with kosten := [{ soort := .maatregel true true, bedrag := 9900000 }] } }.eersteMaximum = some (720000 * 31 + 10000, 31) := by decide +kernel

/-- **De dag na twee jaar klopt met het opzegverbod: op die dag is de termijn verstreken en een dag eerder niet.** Een korte onderbreking en het verlof rond een bevalling schuiven haar op, ook als de werknemer al eerder de AOW-leeftijd bereikte. -/
theorem Ziekteverloop.dagNaTweeJaar_grens : let op := Datum.nr ⟨2026, 12, 1⟩; let goed (z : Ziekteverloop) (d : Datum) := z.dagNaTweeJaar op = some d.nr ∧ z.termijnVerstreken d.nr = true ∧ z.termijnVerstreken (d.nr - 1) = false
    goed (voorbeeldZiek ⟨2024, 1, 1⟩) ⟨2026, 1, 1⟩ ∧ goed (voorbeeldTweemaalZiek ⟨2024, 7, 28⟩ (.ander 1)) ⟨2026, 1, 28⟩ ∧ goed (voorbeeldTweemaalZiek ⟨2024, 7, 29⟩ (.ander 0)) ⟨2026, 7, 29⟩ ∧ goed (voorbeeldZiekRondVerlof ⟨2024, 3, 31⟩ ⟨2024, 7, 22⟩ (.ander 0)) ⟨2026, 4, 23⟩ ∧
    { voorbeeldZiek ⟨2024, 1, 1⟩ with aow := some (Datum.nr ⟨2023, 1, 1⟩) }.dagNaTweeJaar op = some (Datum.nr ⟨2026, 1, 1⟩) ∧ (voorbeeldZiek ⟨2025, 1, 1⟩).dagNaTweeJaar op = none ∧ ({} : Ziekteverloop).dagNaTweeJaar op = none := by decide +kernel

/-- **Is de werknemer precies na de laatste getelde dag beter, dan is de dag erna al de gezochte dag.** Anders telt het volgende stuk verder, en een stuk dat niet meetelt, wordt overgeslagen. -/
theorem dagNaGeteld_grenzen : let l (t : Bool) : List Ziektestuk := [⟨1, 10, .ander 0, true⟩, ⟨15, 18, .ander 0, t⟩, ⟨21, 30, .ander 0, true⟩]
    dagNaGeteld (l true) 9 = some 10 ∧ dagNaGeteld (l true) 10 = some 11 ∧ dagNaGeteld (l true) 11 = some 16 ∧ dagNaGeteld (l false) 11 = some 22 ∧ dagNaGeteld (l false) 20 = some 31 ∧ dagNaGeteld (l false) 21 = none := by decide

/-- **Alleen ontslag wegens de ziekte telt, maar loopt een tijdelijk contract af, dan is ziek zijn op de laatste dag genoeg.** Knapte de werknemer na de opzegging nog op, dan telt de dag van de opzegging. Een opzegging van na het einde doet niet mee. -/
theorem art7_673e_lid1_a : let eind := Datum.nr ⟨2026, 6, 30⟩; let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000; let beter : Ziekteverloop := { perioden := [{ van := Datum.nr ⟨2024, 1, 1⟩, totEnMet := some (eind - 10) }] }
    let met (w : Arbeidseindewijze) (z : Ziekteverloop) (b : Bool) (o : Option Dag) := { v with geval := { v.geval with laatste := { v.geval.laatste with wijze := w, dienst := { ingang := Datum.nr ⟨2020, 1, 1⟩, duur := .totEnMet eind } } }, grond := .ziekte z b o }.vergoeding; let ziek := voorbeeldZiek ⟨2024, 1, 1⟩
    met .opgezegd ziek true none = some (700000, 1) ∧ met .ontbonden ziek true none = some (700000, 1) ∧ met .opgezegd ziek false none = some (0, 1) ∧ met .nietVoortgezet ziek false none = some (700000, 1) ∧ met .nietVoortgezet beter true (some (eind - 20)) = some (0, 1) ∧
    met .opgezegd beter true none = some (0, 1) ∧ met .opgezegd beter true (some (eind - 20)) = some (700000, 1) ∧ met .opgezegd { perioden := [{ van := Datum.nr ⟨2024, 7, 2⟩ }] } true (some (eind + 30)) = some (0, 1) := by decide +kernel

/-- **Een kleine werkgever die stopt door zijn pensioen of overlijdt, krijgt de vergoeding ook terug.** Voor de leeftijd en het overlijden geldt dezelfde uiterste dag. Hij moet minder werknemers hebben dan de grens, en het hele bedrijf moet stoppen. Voor onderdeel 2° is er nog niets. Het maximum van twee jaar ziekte geldt hier niet. -/
theorem art7_673e_lid1_b : let eind := Datum.nr ⟨2026, 6, 30⟩; let v (o : Vervaloorzaak) (n : Nat) (w : Werkgeverseinde) (u : Option Dag) := { voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000 with grond := .bedrijfseinde o n 25 w u }
    let s (n : Nat) (w : Werkgeverseinde) (u : Option Dag) := (v .eindeOnderneming n w u).vergoeding
    s 24 (.aow eind) none = some (780000, 1) ∧ s 25 (.aow eind) none = some (0, 1) ∧ s 24 (.aow (eind + 1)) none = some (0, 1) ∧ s 24 (.aow (eind + 1)) (some (eind + 180)) = some (780000, 1) ∧ s 24 (.overleden (eind - 60)) none = some (780000, 1) ∧ s 24 (.overleden eind) none = some (780000, 1) ∧ s 24 (.overleden (eind + 1)) none = some (0, 1) ∧ s 24 (.overleden (eind + 180)) (some (eind + 180)) = some (780000, 1) ∧ s 24 (.overleden (eind + 181)) (some (eind + 180)) = some (0, 1) ∧ s 24 (.aow (eind + 181)) (some (eind + 180)) = some (0, 1) ∧
    s 24 .nogNietInWerking (some (eind + 180)) = some (0, 1) ∧ (v (.maatregelen true true true 26) 24 (.aow eind) none).vergoeding = some (0, 1) ∧ (v .eindeOnderneming 24 (.aow eind) none).maximumdag = none ∧
    { v .eindeOnderneming 24 (.aow eind) none with cao := some voorbeeldTransitiecao }.vergoeding = some (0, 1) ∧ { voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000 with cao := some voorbeeldTransitiecao }.vergoeding = some (700000, 1) := by decide +kernel

/-- **Ook na een beëindigingsovereenkomst krijgt de werkgever zijn geld terug**, hoewel hij de werknemer dan wettelijk niets verschuldigd was. Was er ook bij opzegging niets verschuldigd, zoals na het pensioen, dan krijgt hij niets. Zegde de werknemer zelf op, dan evenmin. -/
theorem art7_673e_lid3 : let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000; let met (d : Transitiedeel) := { v with geval := { v.geval with laatste := d } }; let samen := { v.geval.laatste with wijze := .wederzijdsGoedvinden }
    (met samen).geval.verschuldigd = some (0, 1) ∧ (met samen).vergoeding = some (700000, 1) ∧ (met { samen with initiatief := .werknemer }).vergoeding = some (700000, 1) ∧ (met { samen with wegensLeeftijd := true }).vergoeding = some (0, 1) ∧
    (met { samen with wijze := .opgezegd, initiatief := .werknemer }).vergoeding = some (0, 1) := by decide +kernel

/-- Het laagste van een bedrag en een rij maxima is nooit hoger dan het bedrag waarmee de rij begint. -/
theorem Compensatieverzoek.hoogstens_verstrekt (v : Compensatieverzoek) : v.hoogstens.1 ≤ v.verstrekt * v.hoogstens.2 := by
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
  have rij : ∀ (ys : List Bedragbreuk) (x : Bedragbreuk), 0 < x.2 → x.1 ≤ v.verstrekt * x.2 → (ys.foldl Bedragbreuk.laagste x).1 ≤ v.verstrekt * (ys.foldl Bedragbreuk.laagste x).2 := by
    intro ys
    induction ys with
    | nil => intro x _ hx; exact hx
    | cons y ys ih => intro x hp hx; exact ih _ (l x y hp hx).1 (l x y hp hx).2
  exact rij _ _ Nat.one_pos (by simp)

/-- **Het UWV vergoedt nooit meer dan de werkgever de werknemer gaf**, bij elk dienstverband en elke ziekte. -/
theorem Compensatieverzoek.hoogstensVerstrekt (v : Compensatieverzoek) (b : Bedragbreuk) (h : v.vergoeding = some b) : b.1 ≤ v.verstrekt * b.2 := by
  unfold Compensatieverzoek.vergoeding at h
  split at h
  · split at h
    · cases h
      exact v.hoogstens_verstrekt
    · cases h
  · cases h
    simp

/-! ## Herzien, terugvorderen en bezwaar (art. 7:673e lid 5 en 6) -/

/-- Een bedrag in hele centen, met een deel van een cent naar boven afgerond. -/
def Bedragbreuk.heleCenten (b : Bedragbreuk) : Nat := (b.1 + b.2 - 1) / b.2

/-- Art. 7:673e lid 5: het hoogste bedrag in hele centen dat niet "tot een te hoog bedrag" is: de vergoeding, naar boven afgerond (lezing 12). `none`: dat is niet te zeggen. -/
@[artikel "7:673e" 5]
def Compensatieverzoek.toekenbaar (v : Compensatieverzoek) : Option Nat := v.vergoeding.map Bedragbreuk.heleCenten

/-- Art. 7:673e lid 2 en 5: het bedrag waarvan vaststaat dat de vergoeding niet hoger is. Is zij bekend, dan is dat de vergoeding zelf; anders het laagste van wat is verstrekt en elk maximum dat wel bekend is (lezing 13). -/
@[artikel "7:673e" 2, artikel "7:673e" 5]
def Compensatieverzoek.bovengrens (v : Compensatieverzoek) : Nat := v.toekenbaar.getD v.hoogstens.heleCenten

/-- Art. 7:673e lid 5, eerste zin: herziet het UWV het besluit, omdat `toegekend` "ten onrechte of tot een te hoog bedrag" is? Alleen als dat vaststaat. -/
@[artikel "7:673e" 5]
def Compensatieverzoek.herzien (v : Compensatieverzoek) (toegekend : Nat) : Bool := decide (v.bovengrens < toegekend)

/-- Art. 7:673e lid 5, tweede zin: wat van het betaalde bedrag "onverschuldigd" is betaald en "wordt teruggevorderd": alles boven de toekenning, na een herziening boven de herziene toekenning (lezing 13). Is de vergoeding zelf niet te zeggen, dan is dit wat in elk geval terug moet. -/
@[artikel "7:673e" 5]
def Compensatieverzoek.terugvordering (v : Compensatieverzoek) (toegekend betaald : Nat) : Nat := betaald - if v.herzien toegekend then v.bovengrens else toegekend

/-- Art. 7:673e lid 5, slot: de terugvordering "kan vervolgens bij dwangbevel worden ingevorderd". De rest regelt art. 4:117 Awb: `aangemaandTot` is de laatste dag van de aanmaningstermijn. -/
@[artikel "7:673e" 5]
def Compensatieverzoek.dwangbevelfeiten (v : Compensatieverzoek) (toegekend betaald : Nat) (aangemaandTot terugbetaald : Option Dag) : Awb.Art4_117_Feiten :=
  { bijWetToegekend := decide (0 < v.terugvordering toegekend betaald), eindeAanmaning := aangemaandTot, volledigBetaald := terugbetaald }

/-- **Wat het UWV te veel betaalde, haalt het terug, zo nodig met een dwangbevel.** Dat kan pas na de aanmaningstermijn van de Algemene wet bestuursrecht, en niet als alles is terugbetaald. Was de toekenning juist, dan is er niets terug te halen. Was er nergens recht op, dan gaat alles terug. -/
theorem art7_673e_lid5 : let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000; let gezond := { v with grond := .ziekte {} true none }; let m (toe : Nat) (tot terug : Option Dag) := (v.dwangbevelfeiten toe toe tot terug).magUitvaardigen 100
    v.herzien 700000 = false ∧ v.herzien 700001 = true ∧ v.terugvordering 750000 750000 = 50000 ∧ v.terugvordering 750000 720000 = 20000 ∧ m 700001 (some 99) none = true ∧ v.terugvordering 700000 700000 = 0 ∧ gezond.terugvordering 700000 700000 = 700000 ∧
    m 750000 (some 99) none = true ∧ m 750000 (some 100) none = false ∧ m 750000 none none = false ∧ m 750000 (some 99) (some 100) = false ∧ m 700000 (some 99) none = false := by decide +kernel

/-- **Een cent naar boven afronden is geen fout.** De vergoeding is hier 720.322 en achttien eenendertigste cent. Het UWV mag 720.323 cent toekennen; bij 720.324 herziet het en haalt het één cent terug. Het afgeronde bedrag is nooit een hele cent te veel. -/
theorem art7_673e_lid5_afronding : let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 780000
    v.vergoeding = some (720322 * 31 + 18, 31) ∧ v.toekenbaar = some 720323 ∧ v.herzien 720322 = false ∧ v.herzien 720323 = false ∧ v.terugvordering 720323 720323 = 0 ∧ v.herzien 720324 = true ∧ v.terugvordering 720324 720324 = 1 := by decide +kernel

/-- **Betaalt het UWV meer uit dan het toekende, dan moet het meerdere ook terug**, hoewel de toekenning klopt en niet wordt herzien. Bij € 7.000 toegekend en € 7.500 betaald is dat € 500. Dat geldt ook als er meer had kunnen worden toegekend. -/
theorem art7_673e_lid5_teVeelBetaald : let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ 700000
    v.herzien 700000 = false ∧ v.terugvordering 700000 750000 = 50000 ∧ v.terugvordering 600000 650000 = 50000 ∧ v.terugvordering 700000 600000 = 0 ∧ (v.dwangbevelfeiten 700000 750000 (some 99) none).magUitvaardigen 100 = true := by decide +kernel

/-- **Kende het UWV meer toe dan de werkgever de werknemer gaf, dan herziet het altijd**, ook als de vergoeding zelf niet is te berekenen. -/
theorem art7_673e_lid5_bovenVerstrekt (v : Compensatieverzoek) (toegekend : Nat) (h : v.verstrekt < toegekend) : v.herzien toegekend = true := by
  have cent : ∀ b : Bedragbreuk, b.1 ≤ v.verstrekt * b.2 → b.heleCenten ≤ v.verstrekt := by
    intro b hb
    unfold Bedragbreuk.heleCenten
    rcases Nat.eq_zero_or_pos b.2 with h0 | hp
    · simp [h0]
    · refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
      rw [Nat.mul_succ, Nat.mul_comm]
      omega
  have g : v.bovengrens ≤ v.verstrekt := by
    unfold Compensatieverzoek.bovengrens Compensatieverzoek.toekenbaar
    cases hv : v.vergoeding with
    | some b => exact cent b (v.hoogstensVerstrekt b hv)
    | none => exact cent _ v.hoogstens_verstrekt
  simp only [Compensatieverzoek.herzien, decide_eq_true_eq]
  omega

/-- Iemand die van 1 februari van jaar `j` tot en met 30 juni 2026 in dienst was en ziek werd op 1 januari 2024, zonder dat een maximum van art. 7:673 lid 2 bekend is. -/
def voorbeeldCompensatieLang (j verstrekt : Nat) : Compensatieverzoek := let v := voorbeeldCompensatie ⟨2026, 6, 30⟩ verstrekt
  { v with geval := { v.geval with geboren := ⟨1960, 5, 1⟩, maxima := [], laatste := { v.geval.laatste with dienst := { v.geval.laatste.dienst with ingang := Datum.nr ⟨j, 2, 1⟩ } } } }

/-- **Een onbekend maximum is pas een probleem als de werkgever meer gaf dan twaalf maandlonen.** Hier duurde het dienstverband meer dan 36 jaar, en twaalf maandlonen zijn € 43.200. Tot en met dat bedrag krijgt de werkgever terug wat hij gaf, want lager kan geen van beide maxima zijn. Is het tweede maximum wel bekend en lager, dan geldt dat. -/
theorem art7_673e_lid2_onbekendMaximum : let v := fun j n => (voorbeeldCompensatieLang j n).vergoeding
    v 1985 100 = some (100, 1) ∧ v 1985 4320000 = some (4320000, 1) ∧ v 1985 4320001 = none ∧ v 1990 9900000 = some (4310000 * 31 + 10000, 31) := by decide +kernel

/-- **Ging er eerder betaald geld af, dan ligt die grens zoveel lager.** Na een contract van 59 maanden was € 5.900 betaald; de grens is dan € 37.300. Kende de rechter ondanks wangedrag € 10.000 toe (art. 7:673 lid 8), dan is dat het maximum. -/
theorem art7_673e_lid2_onbekendMetAftrek : let v (n : Nat) := voorbeeldCompensatieLang 1990 n; let een : Transitiedeel := { voorbeeldTransitiedeel with wijze := .nietVoortgezet, betaald := true, dienst := { ingang := Datum.nr ⟨1985, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨1989, 12, 31⟩) } }
    let na (n : Nat) := { v n with geval := { (v n).geval with eerdere := [een] } }.vergoeding; let toe (n : Nat) := let w := voorbeeldCompensatieLang 1985 n; { w with geval := { w.geval with laatste := { w.geval.laatste with verwijtWerknemer := true, onaanvaardbaar := true, toegekend := 1000000 } } }.vergoeding
    na 3730000 = some (3730000, 1) ∧ na 3730001 = none ∧ toe 9900000 = some (1000000, 1) ∧ toe 500000 = some (500000, 1) := by decide +kernel

/-- **Is een van de twee maxima bekend, dan herziet het UWV daarop, ook als het andere onbekend is.** In dienst van 1 januari 1985 tot en met 30 juni 2026 en ziek sinds 1 juli 2023: het eerste maximum is € 49.800, maar het maximum voor 2025, het jaar van de dag na twee jaar, ontbreekt. Van € 99.000 moet minstens € 49.200 terug. -/
theorem art7_673e_lid5_eersteMaximum : let v := voorbeeldCompensatieLang 1985 9900000; let v := { v with grond := .ziekte (voorbeeldZiek ⟨2023, 7, 1⟩) true none, geval := { v.geval with maxima := [transitiemaximumInTekst], laatste := { v.geval.laatste with dienst := { v.geval.laatste.dienst with ingang := Datum.nr ⟨1985, 1, 1⟩ } } } }
    v.eersteMaximum = some (4980000, 1) ∧ v.maximumdag = some (Datum.nr ⟨2025, 7, 1⟩) ∧ v.tweedeMaximum (Datum.nr ⟨2025, 7, 1⟩) = none ∧ v.vergoeding = none ∧ v.bovengrens = 4980000 ∧ v.herzien 9900000 = true ∧ v.terugvordering 9900000 9900000 = 4920000 ∧ v.herzien 4980000 = false := by decide +kernel

/-- **Is de vergoeding niet te zeggen, dan herziet het UWV alleen voor zover vaststaat dat het te veel is.** Was er € 1 verstrekt en € 99.000 toegekend, dan moet de rest terug; was er € 99.000 verstrekt en is geen maximum bekend, dan staat niets vast en is een dwangbevel niet mogelijk. -/
theorem art7_673e_lid5_onbekend : let v := voorbeeldCompensatieLang
    (v 1985 9900000).vergoeding = none ∧ (v 1985 9900000).herzien 9900000 = false ∧ (v 1985 9900000).terugvordering 9900000 9900000 = 0 ∧ ((v 1985 9900000).dwangbevelfeiten 9900000 9900000 (some 99) none).magUitvaardigen 100 = false ∧
    (v 1985 100).herzien 9900000 = true ∧ (v 1985 100).herzien 100 = false ∧ (v 1985 100).terugvordering 9900000 9900000 = 9899900 ∧
    (v 1990 9900000).bovengrens = 4310323 ∧ (v 1990 9900000).herzien 4310323 = false ∧ (v 1990 9900000).herzien 4310324 = true := by decide +kernel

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
