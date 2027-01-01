import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagVernietiging

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: hoger beroep en cassatie in ontslagzaken (art. 7:683)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wat de rechter in hoger beroep kan doen als de kantonrechter ten onrechte ontbond, vernietigde of tot herstel veroordeelde, of dat ten onrechte weigerde. De regels voor herstel en de bestuurder staan in `OntslagVernietiging.lean`, die voor ontbinding in `ArbeidOntbinding.lean`.

**Lezingen.**
1. *Het tijdstip van het einde (lid 5 en 6).* Niet voor de dag van de beslissing in beroep, want tot die dag liep de overeenkomst, en niet na een einde dat al vaststaat, zoals de laatste dag van een tijdelijk contract. Is zij dan al geëindigd, dan valt er niets te bepalen. Bij lid 5 is de rechter niet aan de opzegtermijn van art. 7:671b lid 9 gebonden; alleen "ten aanzien van de toekenning van een vergoeding" gelden die artikelen. Andere lezing: ook een eerdere dag kan.
2. *Naar welke dag (lid 5).* Of het verzoek "ten onrechte is afgewezen", dus ook of er een redelijke grond was en of een opzegverbod gold, wordt beoordeeld naar de dag van de afwijzing. Ziekte die pas daarna begon, telt niet. Of er nog een overeenkomst is, tot wanneer zij loopt en hoeveel loon er resteert, wordt beoordeeld naar de dag van de beslissing in beroep.
   Andere lezing: het hof beoordeelt alles naar de dag van zijn eigen beslissing.
3. *De bestuurder (lid 3).* Herstel is uitgesloten waar Boek 2 dat zegt; de billijke vergoeding blijft.

**Invoer.** Het oordeel dat de eerdere beslissing onjuist was, en wat billijk is.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Hoger beroep en cassatie (art. 7:683) -/

/-- Wat de rechter in een ontslagzaak besliste. -/
@[artikel "7:683" 1, artikel "7:683" 2]
inductive Ontslagbeschikking where
  /-- Ontbinding op grond van art. 7:671b (verzoek van de werkgever) of 7:671c (van de werknemer). -/
  | ontbinding (opVerzoekVan : Arbeidspartij)
  /-- Vernietiging van de opzegging op grond van art. 7:677 lid 4 of 7:681. -/
  | vernietiging
  /-- Herstel op grond van art. 7:682. -/
  | herstel
  /-- Iets anders, zoals alleen een vergoeding. -/
  | ander
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "360" lid 1 voor Ontslagbeschikking omdat "de gewone regel bij een beschikking: hoger beroep schorst de werking, tenzij zij uitvoerbaar bij voorraad is verklaard"

/-- Art. 7:683 lid 1: schorst hoger beroep of cassatie de tenuitvoerlegging? Bij ontbinding, vernietiging en herstel nooit. Bij een andere beschikking geldt de gewone regel. -/
@[artikel "7:683" 1]
def Ontslagbeschikking.beroepSchorst (b : Ontslagbeschikking) (uitvoerbaarBijVoorraad : Bool) : Bool := match b with
  | .ontbinding _ | .vernietiging | .herstel => false
  | .ander => !uitvoerbaarBijVoorraad

/-- Waarover iemand in hoger beroep of cassatie wil. -/
@[artikel "7:683" 2]
inductive Beroepsonderwerp where
  /-- Dat er is ontbonden, of tegen welke dag. -/
  | einde
  /-- "de vergoeding, bedoeld in artikel 671c, lid 2 of lid 3". -/
  | vergoeding
  deriving DecidableEq, Repr

/-- Art. 7:683 lid 2: kan het beroep hierover gaan? Bij "een op verzoek van de werknemer toegewezen ontbinding" alleen over de vergoeding. -/
@[artikel "7:683" 2]
def Ontslagbeschikking.beroepMogelijkOver (b : Ontslagbeschikking) (o : Beroepsonderwerp) : Bool := b != .ontbinding .werknemer || o == .vergoeding

/-- **Wie in hoger beroep gaat, houdt het ontslag of de terugkeer daarmee niet tegen.** Moet de werkgever alleen een vergoeding betalen, dan hoeft dat tijdens het beroep niet, tenzij de rechter anders bepaalde. Kreeg de werknemer zelf ontbinding, dan kan het beroep alleen over geld gaan. -/
theorem art7_683_lid1_lid2 (p : Arbeidspartij) (u : Bool) : [Ontslagbeschikking.ontbinding p, .vernietiging, .herstel].map (·.beroepSchorst u) = [false, false, false] ∧ Ontslagbeschikking.ander.beroepSchorst false = true ∧ Ontslagbeschikking.ander.beroepSchorst true = false ∧
    ((Ontslagbeschikking.ontbinding p).beroepMogelijkOver .einde = true ↔ p = .werkgever) ∧ (Ontslagbeschikking.ontbinding p).beroepMogelijkOver .vergoeding = true ∧ Ontslagbeschikking.herstel.beroepMogelijkOver .einde = true := by
  cases p <;> cases u <;> decide

/-- Welke rechter oordeelt. -/
@[artikel "7:683" 3, artikel "7:683" 5, artikel "7:683" 6]
inductive Ontslaginstantie where
  | eersteAanleg
  /-- "in hoger beroep" -/
  | hogerBeroep
  /-- De Hoge Raad zelf. -/
  | cassatie
  /-- "na verwijzing in cassatie" -/
  | naVerwijzing
  deriving DecidableEq, Repr

/-- Wat de rechter in beroep van de eerdere beslissing vindt: wat daarbij "ten onrechte" is gebeurd. -/
@[artikel "7:683" 3, artikel "7:683" 5, artikel "7:683" 6]
inductive Beroepsoordeel where
  /-- De eerdere beslissing klopt. -/
  | juist
  /-- Ontbinding is ten onrechte toegewezen of afgewezen, op verzoek van deze partij. -/
  | ontbinding (opVerzoekVan : Arbeidspartij) (toegewezen : Bool)
  /-- Vernietiging van de opzegging is ten onrechte toegewezen of afgewezen. -/
  | vernietiging (toegewezen : Bool)
  /-- Herstel is ten onrechte toegewezen of afgewezen. -/
  | herstel (toegewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:683 lid 3, 5 en 6: welk lid zegt wat er dan gebeurt? Bij een ontbinding op verzoek van de werknemer die ten onrechte is toegewezen geen: daarover is geen beroep mogelijk (lid 2). -/
@[artikel "7:683" 3, artikel "7:683" 5, artikel "7:683" 6]
def Beroepsoordeel.lid : Beroepsoordeel → Option Nat
  | .ontbinding .werkgever true | .vernietiging false | .herstel false => some 3
  | .ontbinding _ false => some 5
  | .vernietiging true | .herstel true => some 6
  | .juist | .ontbinding .werknemer true => none

/-- Wat de rechter in beroep over de arbeidsovereenkomst bepaalt. De vergoeding van lid 5 staat in `Werkgeversontbinding.inBeroep` en `Werknemersontbinding.inBeroep`. -/
@[artikel "7:683" 3, artikel "7:683" 4, artikel "7:683" 5, artikel "7:683" 6]
structure Beroepsuitspraak where
  /-- De dag van de beslissing in beroep. -/
  beslist : Dag
  herstel : Option Herstelveroordeling := none
  /-- De billijke vergoeding van lid 3, in centen. -/
  billijk : Nat := 0
  /-- "op welk tijdstip de arbeidsovereenkomst eindigt". -/
  eindigt : Option Dag := none
  deriving DecidableEq, Repr

/-- **Art. 7:683 lid 3 tot en met 6**: kan de rechter dit bepalen? Lid 3: herstel of een billijke vergoeding, niet allebei; herstel zoals in art. 7:682 lid 6 (lid 4), en niet voor een bestuurder voor wie Boek 2 het verbiedt. Lid 5 en 6: hij "bepaalt" een einde, niet later dan een einde dat al vaststaat; is de overeenkomst op de dag van de beslissing al geëindigd, dan bepaalt hij geen einde. `overeenkomst`: zoals zij op die dag is. `geeindigd`: de dag waarop de overeenkomst na de eerdere beslissing eindigde. -/
@[artikel "7:683" 3, artikel "7:683" 4, artikel "7:683" 5, artikel "7:683" 6]
def Beroepsuitspraak.mogelijk (u : Beroepsuitspraak) (i : Ontslaginstantie) (o : Beroepsoordeel) (geeindigd : Dag) (overeenkomst : Eindegeval) (bestuurder : Bestuurdersfunctie := .geen) : Bool := (i == .hogerBeroep || i == .naVerwijzing) && match o.lid with
  | some 3 => u.eindigt.isNone && match u.herstel with
    | some h => !bestuurder.herstelVerboden && h.voldoet 1 geeindigd && u.billijk == 0
    | none => true
  | some _ => u.herstel.isNone && u.billijk == 0 && if overeenkomst.vaststaandEinde.any (· < u.beslist) then u.eindigt.isNone else u.eindigt.any fun d => decide (u.beslist ≤ d) && overeenkomst.vaststaandEinde.all (d ≤ ·)
  | none => u.herstel.isNone && u.billijk == 0 && u.eindigt.isNone

/-- **Elke vergissing van de kantonrechter heeft haar eigen herstel.** Ten onrechte ontslagen: terug in dienst of geld. Ten onrechte in dienst gebleven: alsnog een einde. -/
theorem art7_683_welkLid (p : Arbeidspartij) : Beroepsoordeel.lid (.ontbinding .werkgever true) = some 3 ∧ Beroepsoordeel.lid (.vernietiging false) = some 3 ∧ Beroepsoordeel.lid (.herstel false) = some 3 ∧ Beroepsoordeel.lid (.ontbinding p false) = some 5 ∧
    Beroepsoordeel.lid (.vernietiging true) = some 6 ∧ Beroepsoordeel.lid (.herstel true) = some 6 ∧ Beroepsoordeel.lid (.ontbinding .werknemer true) = none ∧ Beroepsoordeel.juist.lid = none := by cases p <;> decide

/-- **Werd de werknemer ten onrechte ontslagen, dan kan de rechter in hoger beroep de werkgever tot herstel veroordelen of geld toekennen, maar niet allebei.** Zit er tijd tussen het einde en het herstel, dan regelt hij de onderbreking. Een einde bepaalt hij dan niet. Een bestuurder kan alleen geld krijgen. -/
theorem art7_683_lid3_lid4 (o : Beroepsoordeel) (ho : o.lid = some 3) (e d : Dag) (n : Nat) (g : Eindegeval) : let m (h : Option Herstelveroordeling) (b : Nat) (t : Option Dag) (w : Bestuurdersfunctie) := ({ beslist := d, herstel := h, billijk := b, eindigt := t } : Beroepsuitspraak).mogelijk .hogerBeroep o e g w
    m (some { vanaf := e + 2, voorzieningen := true }) 0 none .geen = true ∧ m (some { vanaf := e + 2 }) 0 none .geen = false ∧ m none n none .geen = true ∧ m (some { vanaf := e + 1 }) 0 none .geen = true ∧ m (some { vanaf := e + 1 }) (n + 1) none .geen = false ∧ m none n (some d) .geen = false ∧
    m (some { vanaf := e + 1 }) 0 none (.vanRechtspersoon .beslotenVennootschap) = false ∧ m none n none (.vanRechtspersoon .beslotenVennootschap) = true := by
  have a : ¬ e + 2 ≤ e + 1 := Nat.not_succ_le_self (e + 1)
  have c : e ≤ e + 2 := Nat.le_add_right e 2
  have q : Bestuurdersfunctie.geen.herstelVerboden = false := rfl
  have b : (Bestuurdersfunctie.vanRechtspersoon .beslotenVennootschap).herstelVerboden = true := rfl
  simp [Beroepsuitspraak.mogelijk, ho, Herstelveroordeling.voldoet, a, c, q, b]

/-- **De kantonrechter en de Hoge Raad zelf kunnen niets van dit alles; de rechter in hoger beroep en die na verwijzing kunnen hetzelfde.** -/
theorem art7_683_welkeRechter (u : Beroepsuitspraak) (o : Beroepsoordeel) (e : Dag) (g : Eindegeval) (w : Bestuurdersfunctie) : u.mogelijk .eersteAanleg o e g w = false ∧ u.mogelijk .cassatie o e g w = false ∧ u.mogelijk .naVerwijzing o e g w = u.mogelijk .hogerBeroep o e g w := ⟨rfl, rfl, rfl⟩

/-- **Had de werknemer niet terug gemogen of had de rechter moeten ontbinden, dan eindigt de overeenkomst alsnog, maar niet met terugwerkende kracht.** De rechter moet een dag noemen. Loopt de overeenkomst niet vanzelf af, dan kan dat elke latere dag zijn. -/
theorem art7_683_lid5_lid6 (o : Beroepsoordeel) (ho : o.lid = some 5 ∨ o.lid = some 6) (i : Ontslaginstantie) (e d : Dag) (h : Herstelveroordeling) (n : Nat) (g : Eindegeval) (hg : g.vaststaandEinde = none) : let m (i : Ontslaginstantie) (u : Beroepsuitspraak) := u.mogelijk i o e g
    m .hogerBeroep { beslist := d, eindigt := some (d + n) } = true ∧ m .naVerwijzing { beslist := d, eindigt := some d } = true ∧ m .hogerBeroep { beslist := d + 1, eindigt := some d } = false ∧ m .hogerBeroep { beslist := d } = false ∧
    m .hogerBeroep { beslist := d, eindigt := some d, herstel := some h } = false ∧ m .hogerBeroep { beslist := d, eindigt := some d, billijk := n + 1 } = false ∧ (m i { beslist := d, eindigt := some d } = true ↔ i = .hogerBeroep ∨ i = .naVerwijzing) := by
  rcases ho with ho | ho <;> cases i <;> simp [Beroepsuitspraak.mogelijk, ho, hg]

/-- **Is de overeenkomst op de dag van het hof al afgelopen, dan bepaalt het hof geen einde meer**, ook niet als de werknemer ten onrechte terug mocht komen; het hof kan dan wel uitspreken dat de eerdere beslissing onjuist was. Loopt zij nog tot een vaste dag, dan kiest het hof die dag of een eerdere, maar geen latere, en moet het een dag noemen. -/
theorem art7_683_lid5_lid6_afgelopen (o : Beroepsoordeel) (ho : o.lid = some 5 ∨ o.lid = some 6) (e d y x : Dag) (g : Eindegeval) (hg : g.vaststaandEinde = some x) (u : Beroepsuitspraak) : (x < u.beslist → u.mogelijk .hogerBeroep o e g = (u.herstel.isNone && u.billijk == 0 && u.eindigt.isNone)) ∧
    (d ≤ y → y ≤ x → ({ beslist := d, eindigt := some y } : Beroepsuitspraak).mogelijk .hogerBeroep o e g = true) ∧ (d ≤ x → ({ beslist := d, eindigt := some (x + 1) } : Beroepsuitspraak).mogelijk .hogerBeroep o e g = false ∧ ({ beslist := d } : Beroepsuitspraak).mogelijk .hogerBeroep o e g = false) := by
  have k : ¬ x + 1 ≤ x := Nat.not_succ_le_self x
  refine ⟨fun h => ?_, fun a b => ?_, fun a => ?_⟩
  · rcases ho with ho | ho <;> simp [Beroepsuitspraak.mogelijk, ho, hg, h]
  · have c : ¬ x < d := Nat.not_lt.2 (Nat.le_trans a b)
    rcases ho with ho | ho <;> simp [Beroepsuitspraak.mogelijk, ho, hg, a, b, c]
  · have c : ¬ x < d := Nat.not_lt.2 a
    rcases ho with ho | ho <;> simp [Beroepsuitspraak.mogelijk, ho, hg, k, c]

/-- **Een voorbeeld: de werknemer kwam terug in een jaarcontract over 2026 en het hof vindt dat ten onrechte.** Beslist het hof op 1 december 2026, dan kan het tot en met 31 december een dag kiezen; beslist het op 1 januari 2027, dan is het contract al voorbij en noemt het geen dag meer. -/
theorem art7_683_lid6_jaarcontract : let m (beslist eindigt : Datum) := ({ beslist := beslist.nr, eindigt := some eindigt.nr } : Beroepsuitspraak).mogelijk .hogerBeroep (.herstel true) 0 voorbeeldJaarcontract
    m ⟨2026, 12, 1⟩ ⟨2026, 12, 31⟩ = true ∧ m ⟨2026, 12, 1⟩ ⟨2027, 1, 1⟩ = false ∧ m ⟨2027, 1, 1⟩ ⟨2027, 1, 1⟩ = false ∧ m ⟨2026, 12, 31⟩ ⟨2026, 12, 31⟩ = true ∧
    ({ beslist := Datum.nr ⟨2027, 1, 1⟩ } : Beroepsuitspraak).mogelijk .hogerBeroep (.herstel true) 0 voorbeeldJaarcontract = true := by decide +kernel

/-- **Klopte de beslissing van de kantonrechter, dan verandert er in beroep niets**: geen herstel, geen vergoeding en geen ander einde. Ook op een ontbinding die de werknemer zelf vroeg, komt de rechter zo niet terug (lid 2). -/
theorem art7_683_geenLid (o : Beroepsoordeel) (ho : o.lid = none) (e d : Dag) (h : Herstelveroordeling) (n : Nat) (g : Eindegeval) : let m (u : Beroepsuitspraak) := u.mogelijk .hogerBeroep o e g
    m { beslist := d } = true ∧ m { beslist := d, herstel := some h } = false ∧ m { beslist := d, billijk := n + 1 } = false ∧ m { beslist := d, eindigt := some d } = false := by simp [Beroepsuitspraak.mogelijk, ho]

/-- Art. 7:671b lid 8, 9 onder c en 10: zijn de vergoedingen van deze uitspraak toegestaan, los van de dag van het einde? -/
@[artikel "7:683" 5, artikel "7:671b" 8, artikel "7:671b" 9, artikel "7:671b" 10]
def Werkgeversontbinding.vergoedingenMogelijk (v : Werkgeversontbinding) (u : Ontbindingsuitspraak) : Bool :=
  let vast := !v.zaak.dienst.tussentijdsOpzegbaar
  v.zaak.billijkMogelijk u.billijk && art7_671b_lid8_mogelijk v.grond v.transitievergoeding u.combinatie && (u.loonvergoeding == 0 || (vast && v.zaak.binnenRestloon u.eindigt u.loonvergoeding)) &&
    (u.aanWerkgever == 0 || (vast && v.zaak.verwijtWerknemer && v.zaak.binnenRestloon u.eindigt u.aanWerkgever && u.loonvergoeding == 0 && u.billijk == 0))

/-- Art. 7:671c lid 2, 3 en 4: zijn de vergoedingen van deze uitspraak toegestaan, los van de dag van het einde? -/
@[artikel "7:683" 5, artikel "7:671c" 2, artikel "7:671c" 3, artikel "7:671c" 4]
def Werknemersontbinding.vergoedingenMogelijk (v : Werknemersontbinding) (u : Ontbindingsuitspraak) : Bool :=
  v.zaak.billijkMogelijk u.billijk && u.combinatie == 0 && (u.loonvergoeding == 0 || (!v.zaak.dienst.tussentijdsOpzegbaar && v.billijkVoorWerknemer && v.zaak.binnenRestloon u.eindigt u.loonvergoeding)) && (u.aanWerkgever == 0 || v.aanWerkgeverMogelijk u)

/-- **De regels voor de vergoeding zijn in beroep dezelfde als bij de kantonrechter.** Wat art. 7:671b en 7:671c toestaan, is steeds: het verzoek kan worden ingewilligd, de dag klopt, en de vergoedingen kloppen. -/
theorem art7_683_lid5_zelfdeVergoeding (v : Werkgeversontbinding) (w : Werknemersontbinding) (u : Ontbindingsuitspraak) : v.uitspraakMogelijk u = (v.inwilligbaar && v.zaak.eindeOpVerzoekWerkgever u.eindigt && v.vergoedingenMogelijk u) ∧
    w.uitspraakMogelijk u = (w.moetSnelEindigen && w.zaak.eindeMogelijk u.eindigt && w.vergoedingenMogelijk u) := by
  simp only [Werkgeversontbinding.uitspraakMogelijk, Werkgeversontbinding.vergoedingenMogelijk, Werknemersontbinding.uitspraakMogelijk, Werknemersontbinding.vergoedingenMogelijk, Bool.and_assoc, and_self]

/-- De zaak zoals zij op de dag van de beslissing in beroep is: het contract en het resterende loon worden naar die dag beoordeeld. -/
@[artikel "7:683" 5]
def Ontbindingszaak.opDagBeroep (z : Ontbindingszaak) (beslist : Dag) : Ontbindingszaak := { z with dagtekening := beslist }

/-- Art. 7:683 lid 5: kan de rechter in beroep op dag `beslist` zo ontbinden, als de kantonrechter het verzoek van de werkgever ten onrechte afwees? Of dat zo is, wordt beoordeeld naar de dag van de eerdere beslissing (lezing 2). De dag van het einde kiest hij zelf, maar er moet dan nog een overeenkomst zijn (`Ontbindingszaak.looptNog`) en niet na een einde van rechtswege. -/
@[artikel "7:683" 5]
def Werkgeversontbinding.inBeroep (v : Werkgeversontbinding) (beslist : Dag) (u : Ontbindingsuitspraak) : Bool :=
  v.inwilligbaar && ({ beslist := beslist, eindigt := some u.eindigt } : Beroepsuitspraak).mogelijk .hogerBeroep (.ontbinding .werkgever false) beslist (v.zaak.opzegging.duurMetAow.geval beslist) &&
    (v.zaak.opDagBeroep beslist).eindeMogelijk u.eindigt && { v with zaak := v.zaak.opDagBeroep beslist }.vergoedingenMogelijk u

/-- Art. 7:683 lid 5: hetzelfde bij een verzoek van de werknemer. -/
@[artikel "7:683" 5]
def Werknemersontbinding.inBeroep (v : Werknemersontbinding) (beslist : Dag) (u : Ontbindingsuitspraak) : Bool :=
  v.moetSnelEindigen && ({ beslist := beslist, eindigt := some u.eindigt } : Beroepsuitspraak).mogelijk .hogerBeroep (.ontbinding .werknemer false) beslist (v.zaak.opzegging.duurMetAow.geval beslist) &&
    (v.zaak.opDagBeroep beslist).eindeMogelijk u.eindigt && { v with zaak := v.zaak.opDagBeroep beslist }.vergoedingenMogelijk u

/-- **Het hof hoeft geen opzegtermijn te rekenen**: loopt het contract nog en loopt het niet vanzelf af, dan kan het hof de dag van zijn beslissing kiezen of elke latere dag, en nooit een eerdere. Dat geldt voor beide verzoeken. -/
theorem art7_683_lid5_elkeDag (v : Werkgeversontbinding) (w : Werknemersontbinding) (b n : Nat) (u : Ontbindingsuitspraak) (hv : v.inwilligbaar = true) (hw : w.moetSnelEindigen = true) (lv : (v.zaak.opDagBeroep b).looptNog = true) (lw : (w.zaak.opDagBeroep b).looptNog = true)
    (ev : (v.zaak.opDagBeroep b).uiterlijkEinde = none) (ew : (w.zaak.opDagBeroep b).uiterlijkEinde = none) : v.inBeroep b { eindigt := b + n } = true ∧ w.inBeroep b { eindigt := b + n } = true ∧ (u.eindigt < b → v.inBeroep b u = false ∧ w.inBeroep b u = false) := by
  have gv : (v.zaak.opzegging.duurMetAow.geval b).vaststaandEinde = none := ev
  have gw : (w.zaak.opzegging.duurMetAow.geval b).vaststaandEinde = none := ew
  refine ⟨?_, ?_, fun h => ?_⟩
  · simp [Werkgeversontbinding.inBeroep, Werkgeversontbinding.vergoedingenMogelijk, Beroepsuitspraak.mogelijk, Beroepsoordeel.lid, Ontbindingszaak.eindeMogelijk, Ontbindingszaak.billijkMogelijk, art7_671b_lid8_mogelijk, hv, lv, ev, gv, show (v.zaak.opDagBeroep b).dagtekening = b from rfl]
  · simp [Werknemersontbinding.inBeroep, Werknemersontbinding.vergoedingenMogelijk, Beroepsuitspraak.mogelijk, Beroepsoordeel.lid, Ontbindingszaak.eindeMogelijk, Ontbindingszaak.billijkMogelijk, hw, lw, ew, gw, show (w.zaak.opDagBeroep b).dagtekening = b from rfl]
  · have k : ¬ b ≤ u.eindigt := Nat.not_le.2 h
    simp [Werkgeversontbinding.inBeroep, Werknemersontbinding.inBeroep, Beroepsuitspraak.mogelijk, Beroepsoordeel.lid, k]

/-- **Is het contract intussen afgelopen, dan kan het hof niet meer ontbinden**, om welke reden het ook eindigde. -/
theorem art7_683_lid5_alGeeindigd (v : Werkgeversontbinding) (w : Werknemersontbinding) (b : Dag) (u : Ontbindingsuitspraak) : ((v.zaak.opDagBeroep b).looptNog = false → v.inBeroep b u = false) ∧ ((w.zaak.opDagBeroep b).looptNog = false → w.inBeroep b u = false) ∧
    (let weg (e : Dag) := voorbeeldOntbinding (.verstoord true true) { voorbeeldVast with andersGeeindigd := some e }; let maart := Datum.nr ⟨2027, 3, 1⟩; (weg maart).inBeroep maart { eindigt := maart } = true ∧ (weg (maart - 1)).inBeroep maart { eindigt := maart } = false ∧
      (weg (maart - 1)).inwilligbaar = true ∧ ({ zaak := voorbeeldZaak { voorbeeldVast with andersGeeindigd := some (maart - 1) } } : Werknemersontbinding).inBeroep maart { eindigt := maart } = false) := by
  refine ⟨fun h => by simp [Werkgeversontbinding.inBeroep, Ontbindingszaak.eindeMogelijk, h], fun h => by simp [Werknemersontbinding.inBeroep, Ontbindingszaak.eindeMogelijk, h], by decide +kernel⟩

/-- **Een voorbeeld: de kantonrechter wees de ontbinding op 1 september 2026 af, het hof ontbindt op 1 maart 2027.** De kantonrechter had alleen 30 november 2026 kunnen kiezen. Een billijke vergoeding vraagt ook bij het hof ernstig verwijt van de werkgever, en zonder goede grond ontbindt het hof niet. Een tijdelijk contract kan niet na zijn laatste dag eindigen, en het resterende loon telt vanaf het einde dat het hof kiest.
Werd de werknemer pas na de afwijzing ziek, dan staat dat het hof niet in de weg. -/
theorem art7_683_lid5_hof : let v := voorbeeldOntbinding (.verstoord true true); let d := Datum.nr ⟨2027, 3, 1⟩; let fout := { v with zaak := { v.zaak with verwijtWerkgever := true } }; let w : Werknemersontbinding := { zaak := voorbeeldZaak voorbeeldVast }
    v.uitspraakMogelijk { eindigt := d } = false ∧ v.inBeroep d { eindigt := d } = true ∧ v.inBeroep d { eindigt := d, billijk := 1 } = false ∧ fout.inBeroep d { eindigt := d, billijk := 1 } = true ∧
    (voorbeeldOntbinding (.verstoord true false)).inBeroep d { eindigt := d } = false ∧ w.inBeroep d { eindigt := d } = true ∧ w.inBeroep d { eindigt := d, billijk := 1 } = false ∧ { w with moetSnelEindigen := false }.inBeroep d { eindigt := d } = false ∧
    { v with feiten := { ziekte := voorbeeldZiek ⟨2026, 10, 1⟩ }, geval := { v.geval with verband := [.lid 1] } }.inBeroep d { eindigt := d } = true ∧
    (let t := voorbeeldOntbinding (.verstoord true true) (voorbeeldTijdelijkContract []); let wt : Werknemersontbinding := { zaak := voorbeeldZaak (voorbeeldTijdelijkContract []), billijkVoorWerknemer := true }; let dec := Datum.nr ⟨2027, 12, 31⟩; let apr := Datum.nr ⟨2027, 3, 31⟩
      t.inBeroep d { eindigt := dec } = true ∧ t.inBeroep d { eindigt := dec + 1 } = false ∧ wt.inBeroep d { eindigt := dec } = true ∧ wt.inBeroep d { eindigt := dec + 1 } = false ∧
      t.inBeroep d { eindigt := apr, loonvergoeding := 2700000 } = true ∧ t.inBeroep d { eindigt := apr, loonvergoeding := 2700001 } = false ∧ wt.inBeroep d { eindigt := apr, loonvergoeding := 2700000 } = true ∧ wt.inBeroep d { eindigt := apr, loonvergoeding := 2700001 } = false) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
