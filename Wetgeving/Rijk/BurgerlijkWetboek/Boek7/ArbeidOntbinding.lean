import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidDeskundige
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidZiekteloon
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opzegtermijnen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: ontbinding door de kantonrechter (art. 7:671b en 7:671c)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De werkgever vraagt ontbinding om een redelijke grond (`Werkgeversontbinding`), de werknemer omdat de overeenkomst billijkheidshalve snel moet eindigen (`Werknemersontbinding`). Beide regels zeggen welke uitspraak de rechter *kan* doen; of hij dat doet en welk bedrag billijk is, is zijn oordeel.
Bedragen in centen.

**Lezingen.**
1. *De dag waarop wordt getoetst (7:671b lid 2).* De redelijke grond en de opzegverboden worden beoordeeld op de dag van de ontbindingsbeslissing. Andere lezing: op de dag van het verzoek.
2. *Opzegverboden (7:671b lid 2).* Alle verboden van art. 7:670, ook die van lid 5 tot en met 9, maar alleen voor zover zij na art. 7:670a nog gelden. Werd de werknemer ziek nadat het UWV of de commissie het verzoek om toestemming kreeg, dan gold het verbod al niet (art. 7:670 lid 1 onder b). Dat moet wel een verzoek voor dezelfde grond zijn, bij wie erover gaat. Andere lezing: elk eerder verzoek telt.
3. *Toch ontbinden (7:671b lid 6).* Of er verband is met de omstandigheden van een opzegverbod, wordt per verbod bekeken. Het lid geldt niet bij grond a, en niet voor een verbod wegens vakbondswerk, verlof, een overgang of een ander recht.
4. *De toestemming is geweigerd (7:671b lid 1 onder b).* Door wie erover ging, voor dezelfde grond, en voordat de rechter beslist. Een verzoek bij de verkeerde instantie telt niet.
5. *Van overeenkomstige toepassing (7:671b lid 3).* Art. 7:671a lid 5 gaat over een overeenkomst voor onbepaalde tijd. Bij een contract voor bepaalde tijd hoeft de werkgever dus ook hier niet eerst van anderen afscheid te nemen. Andere lezing: wel.
6. *De deskundige (7:671b lid 4 en 5).* Lid 4 geldt alleen bij grond c zelf en lid 5 alleen bij grond e zelf, niet bij een combinatie waarin c of e meetelt. Lid 5 geldt ook alleen als de werknemer een plicht uit art. 7:660a echt had en zonder deugdelijke grond niet nakwam. Of hij die plicht had, hangt af van de dag van de weigering: wie daarna de AOW-leeftijd bereikt, heeft haar toch geschonden. Bij het opzegverbod (art. 7:670a lid 1) telt de dag van de beslissing, omdat dat lid vraagt of hij nu weigert. "tenzij" in lid 5 hoort bij onderdeel b: zonder aanmaning of loonstop wordt het verzoek altijd afgewezen. De loonstop moet gaan over de geweigerde plicht en de dag van de weigering (`Herstelweigering.metLoonstop`).
   De verklaring moet gaan over de verhindering (lid 4) of over de nakoming van art. 7:660a (lid 5), en komen van een deskundige zoals art. 7:629a die aanwijst. Anders dan bij een looneis helpt het niet dat de werknemer niets betwist.
7. *Bij regelmatige opzegging (7:671b lid 9 onder a).* Alsof de werkgever op de dag van de ontbindingsbeslissing opzegde. De volgorde van termijn, aftrek en einde van de maand is die van art. 7:672 lid 6 (`Opzegtermijnen.lean`).
   Was de tijd al om, was opzegging nodig en hadden partijen de gevolgen van doorlopen geregeld (art. 7:668 lid 5), dan is het contract voor beiden opzegbaar en geldt lid 9, zoals art. 7:677 lid 3 onder a dan geldt. Zonder die regeling is het voortgezet voor bepaalde tijd en geldt lid 10 (`art7_671b_tijdOm`).
   Andere lezing: de duur gaat af van "het tijdstip waarop de arbeidsovereenkomst bij regelmatige opzegging zou zijn geëindigd", dus van de dag na het schuiven naar het einde van de maand, en de uitkomst schuift niet opnieuw. Vier maanden vanaf 1 september 2026 geven 31 januari 2027; min 49 dagen is dat 13 december 2026. De regel hier geeft 30 november (`art7_671b_lid9_andereLezing`).
8. *Het einde.* Er moet op de dag van de beslissing nog een overeenkomst zijn; anders is er niets te ontbinden. Staat haar einde al vast, bijvoorbeeld omdat zij is opgezegd tegen 30 september, dan kan de rechter haar niet langer laten duren. Is de dag van regelmatige opzegging later, dan is het bestaande einde de dag van lid 9 onder a. De rechter kan de overeenkomst niet laten eindigen voor de dag van zijn beslissing, en een contract dat van rechtswege eindigt niet na zijn laatste dag. Is voor het einde opzegging nodig (art. 7:667 lid 2 en 4), dan loopt het contract na die dag door en kan de rechter ook een latere dag bepalen. Een geschat einde, zoals dat van een project, bindt hem niet; het dient alleen voor de loonvergoeding.
9. *"of" in 7:671b lid 10 en 7:671c lid 3.* De billijke vergoeding komt naast of in plaats van de loonvergoeding. De vergoeding aan de werkgever (onder c) sluit beide vergoedingen aan de werknemer uit. Andere lezing: de rechter kan alle onderdelen naast elkaar toepassen.
10. *Zou zijn geëindigd.* Het loon loopt vanaf de dag na het einde door de ontbinding tot en met de afgesproken laatste dag. Is die dag geen kalenderdatum, dan schat de rechter haar. De afgesproken dag blijft de grens van de vergoeding, ook als opzegging nodig is: de tekst vraagt naar een einde van rechtswege dat er niet was.
11. *De helft van de transitievergoeding (7:671b lid 8)* komt boven op de transitievergoeding en naast een billijke vergoeding.

**Invoer.** De transitievergoeding volgens art. 7:673 lid 2. Of de verklaring van een deskundige van de werkgever is te vergen. Of er ernstig verwijtbaar is gehandeld. Welke functies de Minister aanwees (7:671c lid 4); naar die regeling is niet gezocht.
Dat de verzoeker zijn verzoek mag intrekken als hij de vergoeding hoort, staat in art. 7:686a lid 6.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat beide artikelen delen -/

/-- Art. 7:671b lid 9 en 10 en 7:671c lid 2 en 3: kan de overeenkomst tussentijds worden opgezegd, of is zij voor onbepaalde tijd? -/
@[artikel "7:671b" 1, artikel "7:671b" 9, artikel "7:671b" 10, artikel "7:671c" 2, artikel "7:671c" 3, artikel "7:667" 3]
def Arbeidscontract.tussentijdsOpzegbaar (d : Arbeidscontract) : Bool := !d.bepaaldeTijd || (d.tussentijds.contains .werkgever && d.tussentijds.contains .werknemer)

/-- **Tussentijds opzegbaar is een contract dat op elke dag kan worden opgezegd**, ook lang voor de laatste dag (art. 7:667 lid 3). -/
theorem Arbeidscontract.tussentijdsOpzegbaar_lid3 (d : Arbeidscontract) (t : Dag) (h : d.duur.laatste.any (· ≤ t) = false) : d.tussentijdsOpzegbaar = d.opzegbaarTegen t := by
  simp [Arbeidscontract.tussentijdsOpzegbaar, Arbeidscontract.opzegbaarTegen, h]

/-- Een verzoek om ontbinding waarop de rechter beslist. -/
@[artikel "7:671b" 9, artikel "7:671b" 10, artikel "7:671c" 2, artikel "7:671c" 3]
structure Ontbindingszaak where
  /-- "de datum van ontvangst van het verzoek om ontbinding" -/
  ontvangen : Dag
  /-- "de datum van dagtekening van de ontbindingsbeslissing" -/
  dagtekening : Dag
  /-- De overeenkomst en de afspraken over opzeggen. De dag, de opzegger en de toestemming worden hier niet gebruikt. -/
  opzegging : Opzegtermijngeval
  /-- De geschatte laatste dag van een contract dat niet op een kalenderdatum eindigt, voor de loonvergoeding. -/
  geschatEinde : Option Dag := none
  /-- Het loon per maand, per vorm, in centen. -/
  loon : List (Loonvorm × Nat) := []
  /-- De ontbinding is "het gevolg van ernstig verwijtbaar handelen of nalaten van de werkgever" (oordeel). -/
  verwijtWerkgever : Bool := false
  /-- Zij is het gevolg van zulk handelen of nalaten van de werknemer (oordeel). -/
  verwijtWerknemer : Bool := false
  deriving DecidableEq, Repr

/-- De overeenkomst op de dag van de beslissing. -/
@[artikel "7:671b" 9, artikel "7:671b" 10]
def Ontbindingszaak.dienst (z : Ontbindingszaak) : Arbeidscontract := (z.opzegging.duurMetAow.geval z.dagtekening).dienst

/-- De dag waarop zij "van rechtswege zou zijn geëindigd". -/
@[artikel "7:671b" 10, artikel "7:671c" 3]
def Ontbindingszaak.contracteinde (z : Ontbindingszaak) : Option Dag := if z.dienst.bepaaldeTijd then z.dienst.duur.laatste.or z.geschatEinde else none

/-- De laatste dag waarop de rechter de overeenkomst nog kan laten eindigen: daarna is zij al geëindigd, van rechtswege (art. 7:667 lid 1) of op een dag die al vaststond, zoals na een opzegging. `none`: er is geen grens, want zij is niet beëindigd en voor het einde is opzegging nodig (art. 7:667 lid 2, 4 en 6), of het einde is niet bekend. Een geschat einde is geen grens. Ook de rechter in hoger beroep is hieraan gebonden (art. 7:683 lid 5). -/
@[artikel "7:671b" 10, artikel "7:671c" 2, artikel "7:671c" 3, artikel "7:667" 1]
def Ontbindingszaak.uiterlijkEinde (z : Ontbindingszaak) : Option Dag := (z.opzegging.duurMetAow.geval z.dagtekening).vaststaandEinde

/-- Is er op de dag van de beslissing nog een overeenkomst om te ontbinden? Op haar laatste dag nog wel. -/
@[artikel "7:671b" 1, artikel "7:671c" 1, artikel "7:667" 1]
def Ontbindingszaak.looptNog (z : Ontbindingszaak) : Bool := z.uiterlijkEinde.all (z.dagtekening ≤ ·)

/-- Art. 7:671b lid 9 onder a: het tijdstip waarop de overeenkomst "bij regelmatige opzegging zou zijn geëindigd", min de duur van de procedure. Bij ernstig verwijtbaar handelen van de werkgever gaat er niets af. -/
@[artikel "7:671b" 9]
def Ontbindingszaak.regelmatigEinde (z : Ontbindingszaak) : Option Dag :=
  Opzegtermijngeval.regelmatigEindeNa { z.opzegging with op := z.dagtekening, door := .werkgever, toestemming := none } (if z.verwijtWerkgever then 0 else proceduredagen z.ontvangen z.dagtekening)

/-- Art. 7:671b lid 10 en 7:671c lid 3: is dit bedrag niet hoger dan "het in geld vastgestelde loon over de termijn dat de arbeidsovereenkomst geduurd zou hebben" na een einde op dag `eindigt`? -/
@[artikel "7:671b" 10, artikel "7:671c" 3]
def Ontbindingszaak.binnenRestloon (z : Ontbindingszaak) (eindigt : Dag) (bedrag : Nat) : Bool := z.contracteinde.any fun e => decide (bedrag * loonnoemer ≤ geldloonOver (inGeldVastgesteld z.loon) (eindigt + 1) e)

/-- Wat de rechter bij een ontbinding bepaalt. -/
@[artikel "7:671b" 8, artikel "7:671b" 9, artikel "7:671b" 10, artikel "7:671c" 2, artikel "7:671c" 3]
structure Ontbindingsuitspraak where
  /-- De laatste dag van de overeenkomst. -/
  eindigt : Dag
  /-- Art. 7:671b lid 10 onder a en 7:671c lid 3 onder a: aan de werknemer, naar het loon. -/
  loonvergoeding : Nat := 0
  /-- De "billijke vergoeding" aan de werknemer. -/
  billijk : Nat := 0
  /-- Art. 7:671b lid 8: aan de werknemer, bij een combinatie van gronden. -/
  combinatie : Nat := 0
  /-- Art. 7:671b lid 10 onder c en 7:671c lid 3 onder c: aan de werkgever. -/
  aanWerkgever : Nat := 0
  deriving DecidableEq, Repr

/-- Kan de overeenkomst op deze dag eindigen, als de rechter de dag zelf kiest? -/
@[artikel "7:671b" 10, artikel "7:671c" 2, artikel "7:671c" 3]
def Ontbindingszaak.eindeMogelijk (z : Ontbindingszaak) (eindigt : Dag) : Bool := z.looptNog && decide (z.dagtekening ≤ eindigt) && z.uiterlijkEinde.all (eindigt ≤ ·)

/-- Art. 7:671b lid 9 onder c en lid 10 onder b en 7:671c lid 2 en 3 onder b: kan deze billijke vergoeding worden toegekend? De wet noemt geen hoogste bedrag. -/
@[artikel "7:671b" 9, artikel "7:671b" 10, artikel "7:671c" 2, artikel "7:671c" 3]
def Ontbindingszaak.billijkMogelijk (z : Ontbindingszaak) (billijk : Nat) : Bool := billijk == 0 || z.verwijtWerkgever

/-! ## De weg naar de rechter (art. 7:671b lid 1) -/

/-- De onderdelen van art. 7:671b lid 1. -/
@[artikel "7:671b" 1]
inductive Ontbindingsweg where
  /-- a: grond c tot en met i. -/
  | rechterlijkeGrond
  /-- b: grond a of b, "indien de toestemming … is geweigerd". -/
  | naWeigering
  /-- c: grond a of b, bij een contract voor bepaalde tijd "die niet tussentijds kan worden opgezegd". -/
  | nietTussentijds
  deriving DecidableEq, Repr

/-- Of de werkgever over een verklaring van een deskundige beschikt. -/
@[artikel "7:671b" 4, artikel "7:671b" 5]
structure Deskundigenstuk where
  /-- Wie de deskundige aanwees, en de punten waarover de verklaring gaat. -/
  verklaring : Option (Deskundigenbenoeming × List Verklaringspunt) := none
  /-- Art. 7:629a lid 7: waarin is bepaald dat een ander dan het UWV de deskundige aanwijst. -/
  anderIn : Option Afspraakbron := none
  /-- Het overleggen ervan kan "in redelijkheid niet van de werkgever … worden gevergd" (oordeel). -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:671b lid 4 en lid 5 onder b: staat het ontbreken van een verklaring over dit punt niet in de weg? Dezelfde eisen aan de deskundige als bij een looneis waarin het punt wordt betwist (art. 7:629a lid 1, 2 en 7). -/
@[artikel "7:671b" 4, artikel "7:671b" 5, artikel "7:629a" 1, artikel "7:629a" 2, artikel "7:629a" 7]
def Deskundigenstuk.voldoende (s : Deskundigenstuk) (punt : Verklaringspunt) : Bool :=
  !({ verklaring := s.verklaring, betwist := [punt], anderIn := s.anderIn, nietTeVergen := s.nietTeVergen } : Werknemerseis).afwijzen [punt]

/-- Een verzoek van de werkgever om ontbinding. -/
@[artikel "7:671b" 1, artikel "7:671b" 2, artikel "7:671b" 3, artikel "7:671b" 4, artikel "7:671b" 5, artikel "7:671b" 6, artikel "7:671b" 7, artikel "7:671b" 8]
structure Werkgeversontbinding where
  zaak : Ontbindingszaak
  /-- De grond, met de mogelijkheid van herplaatsing. De ziekte komt uit `feiten`. -/
  grondgeval : Grondgeval
  /-- De beslissing van het UWV of de commissie. -/
  beslissing : Option Toestemmingsbeslissing := none
  /-- Lid 3: de anderen op de arbeidsplaatsen die vervallen. -/
  bezetters : List Plaatsbezetter := []
  /-- Een verzoek om toestemming telt alleen mee via `beslissing`; `verzoekOntvangen` wordt hier niet gebruikt. -/
  feiten : Opzegfeiten := {}
  /-- Wat art. 7:670a verder wil weten, en in `verband` de verboden waarvan de omstandigheden met het verzoek verband houden (lid 6 onder a). De dag en de grond worden hier ingevuld. -/
  geval : Opzeggeval := { op := zaak.dagtekening }
  /-- Lid 6 onder b: de overeenkomst behoort "in het belang van de werknemer" te eindigen (oordeel). -/
  belangWerknemer : Bool := false
  deskundige : Deskundigenstuk := {}
  /-- Lid 5: wat de zieke werknemer weigerde en op welke dag, als het verzoek daarop steunt. Steunt het op iets anders, zet de weigering dan in `feiten`. -/
  weigering : Option (Herstelweigering × Dag) := none
  /-- Lid 8: "de transitievergoeding, bedoeld in artikel 673, lid 2". -/
  transitievergoeding : Nat := 0
  deriving DecidableEq, Repr

/-- De grond van het verzoek. -/
@[artikel "7:671b" 1]
def Werkgeversontbinding.grond (v : Werkgeversontbinding) : RedelijkeOntslaggrond := v.grondgeval.omstandigheden.grond

/-- Art. 7:671b lid 1: langs welke weg kan de werkgever bij de rechter terecht? -/
@[artikel "7:671b" 1]
def Werkgeversontbinding.wegen (v : Werkgeversontbinding) : List Ontbindingsweg :=
  if v.grond != .a && v.grond != .b then [.rechterlijkeGrond]
  else (if v.beslissing.any fun b => !b.verleend && b.verzoek.bijBevoegde && b.verzoek.grond == v.grond && decide (b.dagtekening ≤ v.zaak.dagtekening) then [.naWeigering] else []) ++
    if v.zaak.dienst.tussentijdsOpzegbaar then [] else [.nietTussentijds]

/-! ## Opzegverboden bij ontbinding (art. 7:671b lid 2, 6 en 7) -/

/-- De feiten voor de opzegverboden. Een eerder verzoek om toestemming telt alleen als het voor deze grond was en bij wie erover gaat (art. 7:670 lid 1 onder b). Een weigering telt mee als het verzoek erop steunt en ook als zij alleen in de feiten staat; is er van beide een, dan is genoeg dat één ervan art. 7:670a lid 1 vervult. -/
@[artikel "7:671b" 2, artikel "7:670" 1, artikel "7:670a" 1]
def Werkgeversontbinding.verbodsfeiten (v : Werkgeversontbinding) : Opzegfeiten :=
  { v.feiten with
    verzoekOntvangen := (v.beslissing.filter fun b => b.verzoek.bijBevoegde && b.verzoek.grond == v.grond).map (·.verzoek.ontvangen)
    weigering := ((v.weigering.map (·.1)).filter fun w => art7_670a_lid1_vervalt (w.opDag v.feiten.ziekte v.zaak.dagtekening)).or v.feiten.weigering }

/-- Art. 7:671b lid 2: de opzegverboden die op de dag van de beslissing gelden, zonder dat van art. 7:670 lid 1 als de ziekte pas na de ontvangst van het verzoek begon (lid 7). -/
@[artikel "7:671b" 2, artikel "7:671b" 7]
def Werkgeversontbinding.verboden (v : Werkgeversontbinding) : List Opzegverbod :=
  (Opzeggeval.resterend { v.geval with op := v.zaak.dagtekening, grond := some v.grondgeval.omstandigheden } v.verbodsfeiten).filter fun x =>
    !(x == .lid 1 && v.feiten.ziekte.begonnenNa v.zaak.dagtekening (some v.zaak.ontvangen))

/-- Art. 7:671b lid 6: kan de rechter ondanks dit verbod ontbinden? -/
@[artikel "7:671b" 6]
def Werkgeversontbinding.opzijgezet (v : Werkgeversontbinding) (x : Opzegverbod) : Bool := v.grond != .a && x.gedurendeLid.isSome && (!v.geval.verband.contains x || v.belangWerknemer)

/-! ## Kan de rechter het verzoek inwilligen? (art. 7:671b lid 2 tot en met 7) -/

/-- Art. 7:671b lid 4: staat het ontbreken van een verklaring bij grond c niet in de weg? -/
@[artikel "7:671b" 4]
def art7_671b_lid4_voldaan (grond : RedelijkeOntslaggrond) (d : Deskundigenstuk) : Bool := grond != .c || d.voldoende .verhindering

/-- Art. 7:671b lid 5, aanhef: kwam de werknemer "zonder deugdelijke grond" een verplichting uit art. 7:660a niet na? -/
@[artikel "7:671b" 5, artikel "7:660a" 1]
def Herstelweigering.schendt660a (w : Herstelweigering) : Bool := art7_660a_verplicht w.geval w.vraag && !w.deugdelijkeGrond

/-- Art. 7:671b lid 5: heeft de werkgever bij grond e de zieke werknemer die zonder goede reden niet meewerkt, eerst schriftelijk gemaand of zijn loon gestaakt, én beschikt hij over een verklaring? Is geen plicht uit art. 7:660a geschonden, dan geldt dit lid niet. -/
@[artikel "7:671b" 5]
def art7_671b_lid5_voldaan (grond : RedelijkeOntslaggrond) (w : Option Herstelweigering) (d : Deskundigenstuk) : Bool :=
  grond != .e || w.all fun w => !w.schendt660a || (w.schriftelijkGemaand || (w.loonGestaakt && w.loonstopGemeld)) && d.voldoende .nakomingWerknemer

/-- De weigering van dag `dag` nadat de werkgever het loon stopte op grond `l` van art. 7:629 lid 3. Dat telt alleen als hij het "om die reden" deed: om juist wat de werknemer weigerde (`Herstelvraag.loonverlies`), en voor een tijd waarin die dag valt. Bij `belemmertGenezing` telt ook een loonstop omdat de werknemer met de weigering zijn genezing vertraagt. Verder geldt wat bij art. 7:670a lid 1 geldt (`Herstelweigering.naLoonstop`). -/
@[artikel "7:671b" 5, artikel "7:629" 3, artikel "7:629" 7]
def Herstelweigering.metLoonstop (w : Herstelweigering) (dag : Dag) (l : Loonverlies) (geenPlan : Bool) (belemmertGenezing : Bool := false) : Herstelweigering :=
  let n := w.naLoonstop l geenPlan belemmertGenezing
  { n with loonGestaakt := n.loonGestaakt && (l.grond == w.vraag.loonverlies true true w.deugdelijkeGrond || l.grond == .genezing true) && decide (l.van ≤ dag) && decide (dag ≤ l.totEnMet) }

/-- **Art. 7:671b lid 1 tot en met 7**: kan de kantonrechter het verzoek inwilligen? Alleen als er op de dag van de beslissing nog een overeenkomst is. -/
@[artikel "7:671b" 1, artikel "7:671b" 2, artikel "7:671b" 3, artikel "7:671b" 4, artikel "7:671b" 5, artikel "7:671b" 6]
def Werkgeversontbinding.inwilligbaar (v : Werkgeversontbinding) : Bool :=
  v.zaak.looptNog && !v.wegen.isEmpty && { v.grondgeval with ziekte := v.feiten.ziekte }.opzegbaar v.zaak.dagtekening && v.verboden.all v.opzijgezet &&
    art7_671a_lid5_voldaan v.grond (!v.zaak.dienst.bepaaldeTijd) v.bezetters && art7_671b_lid4_voldaan v.grond v.deskundige && art7_671b_lid5_voldaan v.grond (v.weigering.map fun (w, dag) => w.opDag v.feiten.ziekte dag) v.deskundige

/-- Een zaak over een contract, met een verzoek van 15 juli 2026 en een beslissing van 1 september, bij een loon van € 3.000. -/
def voorbeeldZaak (dienst : Arbeidscontract) : Ontbindingszaak :=
  { ontvangen := Datum.nr ⟨2026, 7, 15⟩, dagtekening := Datum.nr ⟨2026, 9, 1⟩, opzegging := { op := 0, door := .werknemer, duur := { einde := { dienst := dienst } } }, loon := [(.geld, 300000), (.diensten .kost true, 50000)] }

/-- Een vast contract sinds 1 januari 2011. -/
def voorbeeldVast : Arbeidscontract := { ingang := Datum.nr ⟨2011, 1, 1⟩ }

/-- Een contract van 1 januari 2026 tot en met 31 december 2027. -/
def voorbeeldTijdelijkContract (tussentijds : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩), tussentijds := tussentijds }

/-- Een verzoek van de werkgever om deze omstandigheden, zonder mogelijkheid van herplaatsing. -/
def voorbeeldOntbinding (o : Ontslagomstandigheden) (dienst : Arbeidscontract := voorbeeldVast) : Werkgeversontbinding := { zaak := voorbeeldZaak dienst, grondgeval := { omstandigheden := o, herplaatsing := { redelijkeTermijn := 30 } } }

/-- **Voor een reorganisatie of langdurige ziekte gaat de werkgever eerst naar het UWV, voor een conflict meteen naar de rechter.** Pas na een weigering kan hij met de eerste twee ook bij de rechter terecht, tenzij het contract niet tussentijds kan worden opgezegd: dan mag het meteen. Een weigering voor een andere grond, van de verkeerde instantie of van na de beslissing telt niet. -/
theorem art7_671b_lid1_wegen : let reorganisatie := voorbeeldVerzoek.grondgeval.omstandigheden; let nee : Toestemmingsbeslissing := { verzoek := voorbeeldVerzoek, verleend := false, dagtekening := Datum.nr ⟨2026, 9, 1⟩ }
    let w (b : Option Toestemmingsbeslissing) := { voorbeeldOntbinding reorganisatie with beslissing := b }.wegen; let ziek := Ontslagomstandigheden.langdurigZiek true ⟨26, 26⟩
    w none = [] ∧ w (some nee) = [.naWeigering] ∧ w (some { nee with verleend := true }) = [] ∧ w (some { nee with verzoek := { voorbeeldVerzoek with aan := .commissie } }) = [] ∧ w (some { nee with dagtekening := nee.dagtekening + 1 }) = [] ∧
    { voorbeeldOntbinding ziek with beslissing := some nee }.wegen = [] ∧ (voorbeeldOntbinding ziek).wegen = [] ∧ (voorbeeldOntbinding ziek (voorbeeldTijdelijkContract [])).wegen = [.nietTussentijds] ∧
    (voorbeeldOntbinding reorganisatie (voorbeeldTijdelijkContract [])).wegen = [.nietTussentijds] ∧ (voorbeeldOntbinding reorganisatie (voorbeeldTijdelijkContract [.werkgever])).wegen = [.nietTussentijds] ∧ (voorbeeldOntbinding reorganisatie (voorbeeldTijdelijkContract [.werknemer])).wegen = [.nietTussentijds] ∧
    (voorbeeldOntbinding reorganisatie (voorbeeldTijdelijkContract [.werkgever, .werknemer])).wegen = [] ∧ { voorbeeldOntbinding reorganisatie (voorbeeldTijdelijkContract []) with beslissing := some nee }.wegen = [.naWeigering, .nietTussentijds] := by decide +kernel

/-- **Waarvoor het UWV of de commissie toestemming kan geven, daarvoor is weg a naar de rechter dicht**, en voor elke andere grond staat juist alleen die open. Bij een reorganisatie of langdurige ziekte kan de werkgever nog wel naar de rechter na een weigering (b), en zonder die omweg als het contract niet tussentijds kan worden opgezegd (c). -/
theorem art7_671b_lid1_en_7_671a (v : Werkgeversontbinding) (c : Option Ontslagcommissie) : (.rechterlijkeGrond ∈ v.wegen ↔ art7_671a_instantie v.grond c = none) ∧
    (.nietTussentijds ∈ v.wegen ↔ (art7_671a_instantie v.grond c).isSome = true ∧ v.zaak.dienst.tussentijdsOpzegbaar = false) := by
  simp only [Werkgeversontbinding.wegen]
  cases v.grond <;> cases v.zaak.dienst.tussentijdsOpzegbaar <;> simp [art7_671a_instantie] <;> (repeat' split) <;> simp

/-- **De rechter ontbindt alleen als er een redelijke grond is en herplaatsing niet kan.** -/
theorem art7_671b_lid2_grond : let g := voorbeeldOntbinding (.verstoord true true)
    g.inwilligbaar = true ∧ (voorbeeldOntbinding (.verstoord true false)).inwilligbaar = false ∧ { g with grondgeval := { g.grondgeval with herplaatsing := { redelijkeTermijn := 30, zonderScholing := some 30 } } }.inwilligbaar = false ∧
    (voorbeeldOntbinding (.vervallen .eindeOnderneming)).inwilligbaar = false ∧ (voorbeeldOntbinding (.vervallen .eindeOnderneming) (voorbeeldTijdelijkContract [])).inwilligbaar = true := by decide +kernel

/-- **Ziek worden na het verzoek houdt de ontbinding niet tegen, ziek zijn op de dag van het verzoek wel.** Dan kan de rechter bij een reorganisatie niets doen, maar bij een conflict wel, als dat niets met de ziekte te maken heeft of als de werknemer er zelf beter van wordt. -/
theorem art7_671b_lid6_lid7 : let ziek (v : Werkgeversontbinding) (van : Datum) := { v with feiten := { ziekte := voorbeeldZiek van } }; let conflict := voorbeeldOntbinding (.verstoord true true)
    let reorganisatie := voorbeeldOntbinding (.vervallen (.maatregelen true true true 26)) (voorbeeldTijdelijkContract []); let verband (v : Werkgeversontbinding) := { v with geval := { v.geval with verband := [.lid 1] } }
    (ziek reorganisatie ⟨2026, 7, 16⟩).inwilligbaar = true ∧ (ziek reorganisatie ⟨2026, 7, 15⟩).inwilligbaar = false ∧ { ziek reorganisatie ⟨2026, 7, 15⟩ with belangWerknemer := true }.inwilligbaar = false ∧ (ziek reorganisatie ⟨2026, 7, 15⟩).verboden = [.lid 1] ∧
    (ziek conflict ⟨2026, 7, 15⟩).inwilligbaar = true ∧ (verband (ziek conflict ⟨2026, 7, 15⟩)).inwilligbaar = false ∧ { verband (ziek conflict ⟨2026, 7, 15⟩) with belangWerknemer := true }.inwilligbaar = true ∧ (verband (ziek conflict ⟨2026, 7, 16⟩)).inwilligbaar = true := by decide +kernel

/-- **Na een weigering door het UWV telt ziekte pas als zij begon voordat het UWV het verzoek kreeg.** Werd hij ziek tussen het verzoek aan het UWV en het verzoek aan de rechter, dan is er geen opzegverbod. -/
theorem art7_671b_lid2_naWeigering : let v (ziekVan : Datum) : Werkgeversontbinding :=
      { voorbeeldOntbinding voorbeeldVerzoek.grondgeval.omstandigheden with feiten := { ziekte := voorbeeldZiek ziekVan }, beslissing := some { verzoek := { voorbeeldVerzoek with ontvangen := Datum.nr ⟨2026, 4, 1⟩ }, verleend := false, dagtekening := Datum.nr ⟨2026, 6, 1⟩ } }
    (v ⟨2026, 4, 2⟩).inwilligbaar = true ∧ (v ⟨2026, 4, 1⟩).inwilligbaar = false := by decide +kernel

/-- **Een oud verzoek aan het UWV om een reorganisatie helpt de werkgever niet bij een ontslag om een conflict.** Werd de werknemer na dat verzoek ziek, dan geldt het opzegverbod gewoon. Ook een verzoek bij de verkeerde instantie telt niet. -/
theorem art7_671b_lid2_anderVerzoek : let b : Toestemmingsbeslissing := { verzoek := { voorbeeldVerzoek with ontvangen := Datum.nr ⟨2026, 4, 1⟩ }, verleend := false, dagtekening := Datum.nr ⟨2026, 6, 1⟩ }
    let v (o : Ontslagomstandigheden) (b : Toestemmingsbeslissing) : Werkgeversontbinding := { voorbeeldOntbinding o (voorbeeldTijdelijkContract []) with feiten := { ziekte := voorbeeldZiek ⟨2026, 4, 2⟩ }, beslissing := some b }
    let reorganisatie := voorbeeldVerzoek.grondgeval.omstandigheden
    (v reorganisatie b).verboden = [] ∧ (v (.verstoord true true) b).verboden = [.lid 1] ∧ (v reorganisatie { b with verzoek := { b.verzoek with aan := .commissie } }).verboden = [.lid 1] := by decide +kernel

/-- **Om vakbondswerk of ouderschapsverlof kan de rechter nooit ontbinden**, ook niet als de werknemer er beter van wordt. De verboden tijdens ziekte, zwangerschap, dienstplicht en medezeggenschap kan hij bij elke grond behalve een reorganisatie opzijzetten. -/
theorem art7_671b_lid6_welke (v : Werkgeversontbinding) (h : v.belangWerknemer = true) : voorbeeldVerboden.filter v.opzijgezet = if v.grond = .a then [] else voorbeeldGedurende [1, 2, 3, 4, 10] := by
  by_cases hg : v.grond = .a
  · simp [Werkgeversontbinding.opzijgezet, hg]
  · have n : (v.grond != .a) = true := by simp [hg]
    simp [voorbeeldVerboden, voorbeeldGedurende, Werkgeversontbinding.opzijgezet, h, hg, n, Opzegverbod.gedurendeLid, Eldersverbod.gedurendeAls, List.filter]

/-- **Ook de rechter kijkt of eerst de uitzendkrachten weg zijn**, maar niet bij een tijdelijk contract of een andere grond. -/
theorem art7_671b_lid3 : let met (v : Werkgeversontbinding) (weg : Bool) := { v with bezetters := [{ band := .ingeleend, beeindigd := weg }], beslissing := some { verzoek := voorbeeldVerzoek, verleend := false, dagtekening := Datum.nr ⟨2026, 8, 1⟩ } }.inwilligbaar
    let reorganisatie := voorbeeldVerzoek.grondgeval.omstandigheden
    met (voorbeeldOntbinding reorganisatie) false = false ∧ met (voorbeeldOntbinding reorganisatie) true = true ∧ met (voorbeeldOntbinding reorganisatie (voorbeeldTijdelijkContract [])) false = true ∧ met (voorbeeldOntbinding (.verstoord true true)) false = true := by decide +kernel

/-- **Wie een werknemer om steeds terugkerende ziekte wil ontslaan, heeft een verklaring van een deskundige nodig.** Die komt van het UWV, of als een cao een ander aanwijst van diens deskundige, en niet van de eigen bedrijfsarts. Zij moet gaan over de vraag of hij kan werken. Alleen als het niet van de werkgever is te vergen, kan het zonder. -/
theorem art7_671b_lid4 (grond : RedelijkeOntslaggrond) (h : grond ≠ .c) : let v (d : Deskundigenstuk) := { voorbeeldOntbinding (.regelmatigZiek true true false ⟨26, 26⟩) with deskundige := d }.inwilligbaar
    let s (door : Deskundigenbenoeming) (bron : Option Afspraakbron) := v { verklaring := some (door, [.verhindering]), anderIn := bron }
    v {} = false ∧ (s .uwv none = true ∧ s .genoemdeAnder (some .cao) = true ∧ s .uwv (some .cao) = false ∧ s .genoemdeAnder (some .schriftelijk) = false ∧ s .overig none = false ∧ v { verklaring := some (.uwv, [.nakomingWerknemer]) } = false) ∧ v { nietTeVergen := true } = true ∧ art7_671b_lid4_voldaan grond {} = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp [art7_671b_lid4_voldaan, h]

/-- Een zieke werknemer die passend werk weigert. -/
def voorbeeldWeigeraar : Herstelweigering := { geval := { ziekVoorEigenWerk := true }, vraag := .arbeid true false true }

/-- **Werkt een zieke werknemer niet mee, dan moet de werkgever hem eerst schriftelijk manen of zijn loon stoppen, en een verklaring hebben.** Dat hij de verklaring niet hoeft te halen, maakt de aanmaning niet overbodig. Een loonstop die niet is gemeld, telt niet. Bij ander verwijtbaar gedrag geldt dit niet. -/
theorem art7_671b_lid5 : let v (w : Option Herstelweigering) (d : Deskundigenstuk) := { voorbeeldOntbinding (.verwijtbaar true true) with weigering := w.map (·, Datum.nr ⟨2026, 6, 1⟩), deskundige := d, feiten := { ziekte := voorbeeldZiek ⟨2026, 1, 1⟩ } }.inwilligbaar
    let w := voorbeeldWeigeraar; let uwv : Deskundigenstuk := { verklaring := some (.uwv, [.nakomingWerknemer]) }; let vrij : Deskundigenstuk := { nietTeVergen := true }
    v (some w) uwv = false ∧ v (some w) vrij = false ∧ v (some { w with schriftelijkGemaand := true }) uwv = true ∧ v (some { w with schriftelijkGemaand := true }) vrij = true ∧ v (some { w with schriftelijkGemaand := true }) {} = false ∧ v (some { w with schriftelijkGemaand := true }) { verklaring := some (.uwv, [.verhindering]) } = false ∧
    v (some { w with loonGestaakt := true }) uwv = true ∧ v (some { w with loonGestaakt := true, loonstopGemeld := false }) uwv = false ∧ v none {} = true ∧ art7_671b_lid5_voldaan .g (some w) {} = true := by decide +kernel

/-- **Wie een goede reden had om te weigeren of de plicht niet had, valt buiten lid 5.** De werkgever hoeft dan niet te manen en geen verklaring te halen; of er nog verwijtbaar gedrag is, oordeelt de rechter. Zo hoeft iemand met de AOW-leeftijd niet mee te werken aan een plan van aanpak. De dag van de weigering beslist: weigerde hij op 15 augustus 2026 en bereikte hij die leeftijd op 1 september, dan had hij de plicht nog, ook als de rechter pas daarna beslist. -/
theorem art7_671b_lid5_alleen660a : let w := voorbeeldWeigeraar; let plan := { w with vraag := .planVanAanpak .evalueren }
    let aug := Datum.nr ⟨2026, 8, 15⟩; let v (w : Herstelweigering) (aow : Option Dag) := { voorbeeldOntbinding (.verwijtbaar true true) with weigering := some (w, aug), feiten := { ziekte := { voorbeeldZiek ⟨2026, 8, 1⟩ with aow := aow } } }
    art7_671b_lid5_voldaan .e (some w) {} = false ∧ art7_671b_lid5_voldaan .e (some { w with deugdelijkeGrond := true }) {} = true ∧ art7_671b_lid5_voldaan .e (some { w with vraag := .arbeid false false true }) {} = true ∧
    (v plan none).inwilligbaar = false ∧ (v plan (some (Datum.nr ⟨2026, 9, 1⟩))).inwilligbaar = false ∧ (v plan (some (aug + 1))).inwilligbaar = false ∧ (v plan (some aug)).inwilligbaar = true ∧
    { v { plan with schriftelijkGemaand := true } (some (Datum.nr ⟨2026, 9, 1⟩)) with deskundige := { verklaring := some (.uwv, [.nakomingWerknemer]) } }.inwilligbaar = true := by decide +kernel

/-- **Wie het loon volgens art. 7:629 lid 3 mocht stoppen omdat de werknemer niet meewerkte, hoeft hem niet ook nog te manen.** De kennisgeving van lid 7 van dat artikel is dan al gedaan. Meldde hij de loonstop niet, stopte hij het loon om een andere plicht dan de geweigerde, of gaat de loonstop over een andere tijd, dan telt zij hier niet. -/
theorem art7_671b_lid5_en_7_629 (w : Herstelweigering) (l : Loonverlies) (geenPlan : Bool) (dag : Dag) (d : Deskundigenstuk) (hl : l.treft geenPlan dag = true) (hg : l.grond = w.vraag.loonverlies true true w.deugdelijkeGrond) (hd : d.voldoende .nakomingWerknemer = true) :
    art7_671b_lid5_voldaan .e (some (w.metLoonstop dag l geenPlan)) d = true ∧
    (let v (dag : Dag) (l : Loonverlies) := art7_671b_lid5_voldaan .e (some (voorbeeldWeigeraar.metLoonstop dag l false)) { nietTeVergen := true }; let l : Loonverlies := { grond := .passendeArbeid true true false true false, van := 10, totEnMet := 12 }
      [9, 10, 12, 13].map (v · l) = [false, true, true, false] ∧ v 10 { l with onverwijldGemeld := false } = false ∧ [Loonverliesgrond.lateAanvraag false, .voorschriften true true false, .planVanAanpak false, .genezing true, .passendeArbeid true true false false false].map (fun g => v 10 { l with grond := g }) = List.replicate 5 false ∧
      (let rust : Herstelweigering := { voorbeeldWeigeraar with vraag := .voorschrift .aangewezenDeskundige true }; [false, true].map (fun b => (rust.metLoonstop 10 { l with grond := .genezing true } false b).loonGestaakt) = [false, true])) := by
  refine ⟨?_, by decide⟩
  have z : w.vraag.zelfdePlicht false l.grond = true := by rw [hg]; cases w.vraag <;> rfl
  simp only [Loonverlies.treft, Bool.and_eq_true, decide_eq_true_eq] at hl
  simp [art7_671b_lid5_voldaan, Herstelweigering.metLoonstop, Herstelweigering.naLoonstop, z, ← hg, hd, hl.1.1.1.1, hl.1.1.1.2, hl.1.2, hl.2]

/-- **Weigert een zieke werknemer mee te werken, dan vervalt zijn bescherming ook als het ontslag om iets anders gaat.** De werkgever moet hem wel schriftelijk hebben gemaand. Steunt het verzoek op een andere weigering die niet genoeg is, dan telt die uit de feiten nog steeds. -/
theorem art7_671b_lid2_weigeringInFeiten : let gemaand := { voorbeeldWeigeraar with schriftelijkGemaand := true }
    let v (feit verzoek : Option Herstelweigering) := Werkgeversontbinding.verboden { voorbeeldOntbinding (.verstoord true true) with feiten := { ziekte := voorbeeldZiek ⟨2026, 7, 1⟩, weigering := feit }, weigering := verzoek.map (·, Datum.nr ⟨2026, 7, 10⟩) }
    v none none = [.lid 1] ∧ v (some voorbeeldWeigeraar) none = [.lid 1] ∧ v (some gemaand) none = [] ∧ v none (some gemaand) = [] ∧ v (some gemaand) (some voorbeeldWeigeraar) = [] ∧ v (some voorbeeldWeigeraar) (some gemaand) = [] := by decide +kernel

/-- **Wie aan lid 5 voldoet, heeft meestal ook geen last van het opzegverbod bij ziekte.** Art. 7:670a lid 1 vraagt dezelfde aanmaning of loonstop, als de werknemer zonder goede reden een echte plicht weigerde. Andersom is niet genoeg: voor de ontbinding is ook een verklaring nodig. -/
theorem art7_671b_lid5_en_7_670a (w : Herstelweigering) (d : Deskundigenstuk) (h : art7_671b_lid5_voldaan .e (some w) d = true) (p : art7_660a_verplicht w.geval w.vraag = true) (g : w.deugdelijkeGrond = false) :
    art7_670a_lid1_vervalt w = true ∧ art7_670a_lid1_vervalt { voorbeeldWeigeraar with schriftelijkGemaand := true } = true ∧ art7_671b_lid5_voldaan .e (some { voorbeeldWeigeraar with schriftelijkGemaand := true }) {} = false := by
  refine ⟨?_, by decide, by decide⟩
  simp only [art7_671b_lid5_voldaan, Herstelweigering.schendt660a, p, g, bne_self_eq_false, Bool.false_or, Option.all_some, Bool.not_false, Bool.and_self, Bool.not_true, Bool.and_eq_true] at h
  simp [art7_670a_lid1_vervalt, p, g, h.1]

/-! ## De uitspraak op verzoek van de werkgever (art. 7:671b lid 8 tot en met 10) -/

/-- Art. 7:671b lid 8: kan deze extra vergoeding worden toegekend? Alleen bij grond i, en "ten hoogste de helft van de transitievergoeding". -/
@[artikel "7:671b" 8]
def art7_671b_lid8_mogelijk (grond : RedelijkeOntslaggrond) (transitievergoeding bedrag : Nat) : Bool := bedrag == 0 || (grond == .i && decide (2 * bedrag ≤ transitievergoeding))

/-- Art. 7:671b lid 9 onder a en b en lid 10, aanhef: kan de overeenkomst op deze dag eindigen? Zij moet op de dag van de beslissing nog lopen. Is zij tussentijds opzegbaar, dan ligt de dag vast: die van regelmatige opzegging, of een eerder einde dat al vaststond. Nog eerder kan alleen bij ernstig verwijtbaar handelen van de werknemer. -/
@[artikel "7:671b" 9, artikel "7:671b" 10]
def Ontbindingszaak.eindeOpVerzoekWerkgever (z : Ontbindingszaak) (eindigt : Dag) : Bool :=
  if z.dienst.tussentijdsOpzegbaar then z.looptNog && ((z.regelmatigEinde.toList ++ z.uiterlijkEinde.toList).min?).any fun e => eindigt == e || (z.verwijtWerknemer && decide (z.dagtekening ≤ eindigt) && decide (eindigt < e))
  else z.eindeMogelijk eindigt

/-- **Art. 7:671b**: kan de rechter op verzoek van de werkgever deze uitspraak doen? -/
@[artikel "7:671b" 1, artikel "7:671b" 8, artikel "7:671b" 9, artikel "7:671b" 10]
def Werkgeversontbinding.uitspraakMogelijk (v : Werkgeversontbinding) (u : Ontbindingsuitspraak) : Bool :=
  let vast := !v.zaak.dienst.tussentijdsOpzegbaar
  v.inwilligbaar && v.zaak.eindeOpVerzoekWerkgever u.eindigt && v.zaak.billijkMogelijk u.billijk && art7_671b_lid8_mogelijk v.grond v.transitievergoeding u.combinatie &&
    (u.loonvergoeding == 0 || (vast && v.zaak.binnenRestloon u.eindigt u.loonvergoeding)) &&
    (u.aanWerkgever == 0 || (vast && v.zaak.verwijtWerknemer && v.zaak.binnenRestloon u.eindigt u.aanWerkgever && u.loonvergoeding == 0 && u.billijk == 0))

/-- **Een contract dat gisteren afliep, kan de rechter niet meer ontbinden**, voor geen van beide partijen en ook niet als het tussentijds opzegbaar was. Op de laatste dag kan het nog. Hetzelfde geldt als het al anders was geëindigd. Moest het worden opgezegd en is dat niet gebeurd, dan loopt het nog. -/
theorem art7_671b_looptNog : let aug := Datum.nr ⟨2026, 8, 31⟩; let c (tot : Dag) (t : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet tot, tussentijds := t }; let beide : List Arbeidspartij := [.werkgever, .werknemer]
    let wg (z : Ontbindingszaak) (e : Dag) := z.eindeOpVerzoekWerkgever e; let nodig := voorbeeldZaak voorbeeldVast
    wg (voorbeeldZaak (c aug beide)) aug = false ∧ wg (voorbeeldZaak (c (aug + 1) beide)) (aug + 1) = true ∧ wg (voorbeeldZaak (c aug [])) aug = false ∧ wg (voorbeeldZaak (c (aug + 1) [])) (aug + 1) = true ∧
    (voorbeeldZaak (c aug [])).eindeMogelijk (aug + 1) = false ∧ (voorbeeldZaak (c (aug + 1) [])).eindeMogelijk (aug + 1) = true ∧ nodig.looptNog = true ∧
    (voorbeeldZaak { voorbeeldVast with andersGeeindigd := some aug }).looptNog = false ∧ (voorbeeldZaak { voorbeeldVast with andersGeeindigd := some (aug + 1) }).looptNog = true ∧ wg (voorbeeldZaak { voorbeeldVast with andersGeeindigd := some aug }) (Datum.nr ⟨2026, 11, 30⟩) = false ∧
    (voorbeeldZaak { voorbeeldVast with andersGeeindigd := some aug }).eindeMogelijk (aug + 1) = false ∧
    ({ nodig with opzegging := { nodig.opzegging with duur := { einde := { dienst := c aug [], vereiste := { schriftelijkBepaald := true } } } } } : Ontbindingszaak).looptNog = true := by decide +kernel

/-- **Is een werknemer al ontslagen tegen 30 september, dan kan de rechter hem niet tot december in dienst houden.** Dat geldt voor beide verzoeken en voor vaste en tijdelijke contracten. Eerder dan 30 september kan de rechter wel kiezen als de werknemer het vraagt, als het contract niet tussentijds opzegbaar is, of als de werknemer zich ernstig misdroeg. -/
theorem art7_671b_en_7_671c_alOpgezegd : let sep := Datum.nr ⟨2026, 9, 30⟩; let z (d : Arbeidscontract) := voorbeeldZaak (d.beeindigd (.tegen sep)); let vast := z voorbeeldVast; let tijdelijk := z (voorbeeldTijdelijkContract []); let dec := Datum.nr ⟨2026, 12, 31⟩
    vast.uiterlijkEinde = some sep ∧ tijdelijk.uiterlijkEinde = some sep ∧ (vast.eindeMogelijk sep = true ∧ vast.eindeMogelijk (sep + 1) = false ∧ vast.eindeMogelijk (sep - 1) = true) ∧ (tijdelijk.eindeMogelijk sep = true ∧ tijdelijk.eindeMogelijk dec = false) ∧
    (vast.eindeOpVerzoekWerkgever sep = true ∧ vast.eindeOpVerzoekWerkgever (Datum.nr ⟨2026, 11, 30⟩) = false ∧ vast.eindeOpVerzoekWerkgever (sep - 1) = false ∧ ({ vast with verwijtWerknemer := true } : Ontbindingszaak).eindeOpVerzoekWerkgever (sep - 1) = true) ∧
    tijdelijk.eindeOpVerzoekWerkgever (sep - 1) = true ∧ tijdelijk.eindeOpVerzoekWerkgever dec = false ∧ (voorbeeldZaak (voorbeeldVast.beeindigd (.tegen dec))).eindeOpVerzoekWerkgever (Datum.nr ⟨2026, 11, 30⟩) = true := by decide +kernel

/-- **Liep een contract met opzegvereiste door na zijn laatste dag, dan hangt het van de afspraken af hoe de rechter het einde bepaalt.** Het liep af op 30 juni 2026 en er was niets opgezegd. Hadden partijen de gevolgen geregeld, dan is het opzegbaar als elk ander contract: het eindigt op 31 oktober, en een loonvergoeding is er niet. Anders is het tot en met 31 december voortgezet: dan kiest de rechter de dag en kan hij het resterende loon toekennen. -/
theorem art7_671b_tijdOm : let z (geregeld : Bool) : Ontbindingszaak := { voorbeeldZaak voorbeeldVast with opzegging := { op := 0, door := .werknemer, duur := { einde := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩) }, vereiste := { schriftelijkBepaald := true } }, gevolgenGeregeld := geregeld } } }
    let v (geregeld : Bool) (u : Ontbindingsuitspraak) := { voorbeeldOntbinding (.verstoord true true) with zaak := z geregeld }.uitspraakMogelijk u; let okt := Datum.nr ⟨2026, 10, 31⟩; let nov := Datum.nr ⟨2026, 11, 30⟩
    (z true).dienst.tussentijdsOpzegbaar = true ∧ (z false).dienst.tussentijdsOpzegbaar = false ∧ v true { eindigt := okt } = true ∧ v true { eindigt := nov } = false ∧ v true { eindigt := okt, loonvergoeding := 1 } = false ∧
    v false { eindigt := okt } = true ∧ v false { eindigt := nov, loonvergoeding := 300000 } = true ∧ v false { eindigt := nov, loonvergoeding := 300001 } = false := by decide +kernel

/-- **Een verzoek over een contract dat al voorbij is, kan de rechter niet inwilligen**, hoe goed de grond ook is. Loopt het op de dag van de beslissing af, dan kan het nog. -/
theorem art7_671b_lid1_afgelopen : let aug := Datum.nr ⟨2026, 8, 31⟩; let v (tot : Dag) := (voorbeeldOntbinding (.verstoord true true) { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet tot }).inwilligbaar; let op (tegen : Dag) := (voorbeeldOntbinding (.verstoord true true) (voorbeeldVast.beeindigd (.tegen tegen))).inwilligbaar
    v aug = false ∧ v (aug + 1) = true ∧ op aug = false ∧ op (aug + 1) = true := by decide +kernel

/-- **Passen verschillende halve gronden samen, dan kan de werknemer tot anderhalf keer de transitievergoeding krijgen.** Bij elke andere grond is er geen extra. -/
theorem art7_671b_lid8 (grond : RedelijkeOntslaggrond) (h : grond ≠ .i) (b : Nat) : art7_671b_lid8_mogelijk .i 1001 500 = true ∧ art7_671b_lid8_mogelijk .i 1000 500 = true ∧ art7_671b_lid8_mogelijk .i 1000 501 = false ∧
    (art7_671b_lid8_mogelijk grond 1000 b = true ↔ b = 0) ∧ art7_671b_lid8_mogelijk .i 0 0 = true := by
  simp [art7_671b_lid8_mogelijk, h]

/-- **De rechter rekent met de opzegtermijn en trekt zijn eigen tijd eraf.** Na vijftien jaar is de termijn vier maanden. Het verzoek kwam op 15 juli binnen en de beslissing is van 1 september: 49 dagen eraf. De overeenkomst eindigt op 30 november 2026. Is de werkgever ernstig tekortgeschoten, dan gaat er niets af en wordt het 31 januari 2027. Duurde de zaak langer dan de termijn, dan blijft een maand over. -/
theorem art7_671b_lid9_a : let z := voorbeeldZaak voorbeeldVast; let e (z : Ontbindingszaak) := z.regelmatigEinde.map Kalender.datumVan
    proceduredagen z.ontvangen z.dagtekening = 49 ∧ e z = some ⟨2026, 11, 30⟩ ∧ e { z with verwijtWerkgever := true } = some ⟨2027, 1, 31⟩ ∧ e { z with verwijtWerknemer := true } = some ⟨2026, 11, 30⟩ ∧ e { z with ontvangen := Datum.nr ⟨2026, 1, 1⟩ } = some ⟨2026, 10, 31⟩ := by decide +kernel

/-- **Trekt men de proceduretijd af van de laatste dag van de maand in plaats van de termijn, dan eindigt dezelfde overeenkomst op 13 december in plaats van 30 november.** Zo verschilt de andere lezing van lid 9 onder a (lezing 7). -/
theorem art7_671b_lid9_andereLezing : let z := voorbeeldZaak voorbeeldVast; let zonderAftrek := ({ z with verwijtWerkgever := true } : Ontbindingszaak).regelmatigEinde
    z.regelmatigEinde = some (Datum.nr ⟨2026, 11, 30⟩) ∧ zonderAftrek = some (Datum.nr ⟨2027, 1, 31⟩) ∧ zonderAftrek.map (termijnNaAftrek z.dagtekening · (proceduredagen z.ontvangen z.dagtekening)) = some (Datum.nr ⟨2026, 12, 13⟩) := by decide +kernel

/-- **De werkgever die opzegt met toestemming en de werkgever die laat ontbinden, zijn op dezelfde dag klaar**, als de beslissing van het UWV en die van de rechter van dezelfde dag zijn, de verzoeken ook, en hij op die dag opzegt. -/
theorem art7_671b_lid9_en_7_672 (z : Ontbindingszaak) (b : Toestemmingsbeslissing) (hw : z.verwijtWerkgever = false) (h : b.draagt z.dagtekening (some b.verzoek.grond) = true) (hv : b.verzoek.volledigOntvangen = z.ontvangen) (hd : b.dagtekening = z.dagtekening) :
    z.regelmatigEinde = Opzegtermijngeval.regelmatigEinde { z.opzegging with op := z.dagtekening, door := .werkgever, toestemming := some b, grond := some b.verzoek.grond } := by
  simp only [Ontbindingszaak.regelmatigEinde, hw, Opzegtermijngeval.regelmatigEinde, Opzegtermijngeval.aftrek, h, hv, hd, ite_true]
  rfl

/-- **Alleen wie zich ernstig misdroeg, kan eerder op straat staan.** Anders ligt de dag vast. Een billijke vergoeding is er alleen als de werkgever ernstig tekortschoot. Een vergoeding naar het resterende loon bestaat bij een vast contract niet, ook niet voor de werkgever. -/
theorem art7_671b_lid9_uitspraak : let v := voorbeeldOntbinding (.verstoord true true); let nov := Datum.nr ⟨2026, 11, 30⟩; let sep := Datum.nr ⟨2026, 9, 1⟩; let schuldig (v : Werkgeversontbinding) := { v with zaak := { v.zaak with verwijtWerknemer := true } }
    let fout := { v with zaak := { v.zaak with verwijtWerkgever := true } }; let jan := Datum.nr ⟨2027, 1, 31⟩
    v.uitspraakMogelijk { eindigt := nov } = true ∧ v.uitspraakMogelijk { eindigt := nov - 1 } = false ∧ v.uitspraakMogelijk { eindigt := nov + 1 } = false ∧ (schuldig v).uitspraakMogelijk { eindigt := sep } = true ∧ (schuldig v).uitspraakMogelijk { eindigt := sep - 1 } = false ∧
    (schuldig v).uitspraakMogelijk { eindigt := nov } = true ∧ (schuldig v).uitspraakMogelijk { eindigt := nov + 1 } = false ∧ v.uitspraakMogelijk { eindigt := nov, billijk := 1 } = false ∧ fout.uitspraakMogelijk { eindigt := jan, billijk := 5000000 } = true ∧ fout.uitspraakMogelijk { eindigt := nov } = false ∧
    v.uitspraakMogelijk { eindigt := nov, loonvergoeding := 1 } = false ∧ (schuldig v).uitspraakMogelijk { eindigt := nov, aanWerkgever := 1 } = false ∧ (voorbeeldOntbinding (.verstoord true false)).uitspraakMogelijk { eindigt := nov } = false ∧
    { voorbeeldOntbinding (.combinatie [.d, .g] true) with transitievergoeding := 1000 }.uitspraakMogelijk { eindigt := nov, combinatie := 500 } = true ∧ { v with transitievergoeding := 1000 }.uitspraakMogelijk { eindigt := nov, combinatie := 500 } = false := by decide +kernel

/-- **Bij een contract dat niet tussentijds kan worden opgezegd, kiest de rechter de dag en kan hij het resterende loon toekennen.** Eindigt het op 30 september 2026, dan is dat hoogstens vijftien maanden loon in geld, hier € 45.000. Schoot de werkgever ernstig tekort, dan kan er een billijke vergoeding naast. Misdroeg de werknemer zich ernstig, dan kan de werkgever hetzelfde bedrag krijgen, maar niet samen met een vergoeding voor de werknemer. -/
theorem art7_671b_lid10 : let v := voorbeeldOntbinding (.verstoord true true) (voorbeeldTijdelijkContract []); let sep := Datum.nr ⟨2026, 9, 30⟩; let m (werkgever werknemer : Bool) (u : Ontbindingsuitspraak) := { v with zaak := { v.zaak with verwijtWerkgever := werkgever, verwijtWerknemer := werknemer } }.uitspraakMogelijk u
    m false false { eindigt := sep, loonvergoeding := 4500000 } = true ∧ m false false { eindigt := sep, loonvergoeding := 4500001 } = false ∧ m false false { eindigt := sep, billijk := 1 } = false ∧ m true false { eindigt := sep, loonvergoeding := 4500000, billijk := 9000000 } = true ∧ m true false { eindigt := sep, billijk := 1 } = true ∧
    m false false { eindigt := sep, aanWerkgever := 1 } = false ∧ m false true { eindigt := sep, aanWerkgever := 4500000 } = true ∧ m false true { eindigt := sep, aanWerkgever := 4500001 } = false ∧ m false true { eindigt := sep, aanWerkgever := 1, loonvergoeding := 1 } = false ∧ m true true { eindigt := sep, aanWerkgever := 1, billijk := 1 } = false ∧
    m false false { eindigt := Datum.nr ⟨2026, 9, 1⟩ } = true ∧ m false false { eindigt := Datum.nr ⟨2026, 8, 31⟩ } = false ∧ m false false { eindigt := Datum.nr ⟨2027, 12, 31⟩ } = true ∧ m false false { eindigt := Datum.nr ⟨2028, 1, 1⟩ } = false := by decide +kernel

/-- **Loopt een contract tot het einde van een project, dan schat de rechter wanneer dat zou zijn.** Zonder schatting is er geen loon om mee te rekenen. Voor een vast contract bestaat zo'n dag niet. -/
theorem Ontbindingszaak.project : let z : Ontbindingszaak := voorbeeldZaak { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .nietKalender true none }; let sep := Datum.nr ⟨2026, 9, 30⟩; let okt := some (Datum.nr ⟨2026, 10, 31⟩)
    z.binnenRestloon sep 1 = false ∧ { z with geschatEinde := okt }.binnenRestloon sep 300000 = true ∧ { z with geschatEinde := okt }.binnenRestloon sep 300001 = false ∧ { voorbeeldZaak voorbeeldVast with geschatEinde := okt }.contracteinde = none ∧
    { voorbeeldZaak (voorbeeldTijdelijkContract []) with geschatEinde := okt }.contracteinde = some (Datum.nr ⟨2027, 12, 31⟩) := by decide +kernel

/-! ## Ontbinding op verzoek van de werknemer (art. 7:671c) -/

/-- Wees de Minister de functie aan volgens art. 7:668a lid 8? -/
@[artikel "7:671c" 4, artikel "7:668a" 8]
def Ketenuitsluitingsgrond.doorMinister : Ketenuitsluitingsgrond → Bool
  | .functie aangewezen .. => aangewezen
  | .educatie .. => false

/-- Art. 7:671c lid 4: kan de rechter voor deze functie boven het loon uitgaan? `aangewezen`: zij staat in de regeling van lid 4. Dat kan "uitsluitend" met functies uit de regeling van art. 7:668a lid 8 (`keten`). Art. 7:677 lid 6 zegt hetzelfde voor een andere vergoeding. -/
@[artikel "7:671c" 4, artikel "7:677" 6]
def hogereVergoedingMogelijk (aangewezen : Bool) (keten : Ketenuitsluitingsgrond) : Bool := aangewezen && keten.doorMinister

/-- Een verzoek van de werknemer om ontbinding. -/
@[artikel "7:671c" 1, artikel "7:671c" 2, artikel "7:671c" 3, artikel "7:671c" 4]
structure Werknemersontbinding where
  zaak : Ontbindingszaak
  /-- Lid 1: er zijn omstandigheden "van dien aard … dat de arbeidsovereenkomst billijkheidshalve dadelijk of na korte tijd behoort te eindigen" (oordeel). -/
  moetSnelEindigen : Bool := true
  /-- Lid 3 onder a: een vergoeding aan de werknemer komt de rechter "met het oog op de omstandigheden billijk voor". -/
  billijkVoorWerknemer : Bool := false
  /-- Lid 3 onder c: een vergoeding aan de werkgever komt hem billijk voor. -/
  billijkVoorWerkgever : Bool := false
  /-- Lid 4: de functie is aangewezen, met haar aanwijzing volgens art. 7:668a lid 8. -/
  functie : Option (Bool × Ketenuitsluitingsgrond) := none
  deriving DecidableEq, Repr

/-- Art. 7:671c lid 3 onder c en lid 4: kan de werknemer zoveel aan de werkgever moeten betalen? -/
@[artikel "7:671c" 3, artikel "7:671c" 4]
def Werknemersontbinding.aanWerkgeverMogelijk (v : Werknemersontbinding) (u : Ontbindingsuitspraak) : Bool :=
  !v.zaak.dienst.tussentijdsOpzegbaar && (v.billijkVoorWerkgever || v.zaak.verwijtWerknemer) && (v.zaak.binnenRestloon u.eindigt u.aanWerkgever || v.functie.any fun (a, k) => hogereVergoedingMogelijk a k) &&
    u.loonvergoeding == 0 && u.billijk == 0

/-- **Art. 7:671c**: kan de rechter op verzoek van de werknemer deze uitspraak doen? De dag van het einde kiest hij altijd zelf. -/
@[artikel "7:671c" 1, artikel "7:671c" 2, artikel "7:671c" 3, artikel "7:671c" 4]
def Werknemersontbinding.uitspraakMogelijk (v : Werknemersontbinding) (u : Ontbindingsuitspraak) : Bool :=
  v.moetSnelEindigen && v.zaak.eindeMogelijk u.eindigt && v.zaak.billijkMogelijk u.billijk && u.combinatie == 0 &&
    (u.loonvergoeding == 0 || (!v.zaak.dienst.tussentijdsOpzegbaar && v.billijkVoorWerknemer && v.zaak.binnenRestloon u.eindigt u.loonvergoeding)) && (u.aanWerkgever == 0 || v.aanWerkgeverMogelijk u)

/-- **Wil de werknemer zelf weg, dan telt geen opzegtermijn**: de rechter kiest de dag, vanaf die van zijn beslissing. Een billijke vergoeding krijgt hij alleen als de werkgever ernstig tekortschoot, en bij een vast contract is dat alles. Hoeft het niet snel te eindigen, dan wijst de rechter het verzoek af. -/
theorem art7_671c_lid1_lid2 : let v : Werknemersontbinding := { zaak := voorbeeldZaak voorbeeldVast, billijkVoorWerknemer := true, billijkVoorWerkgever := true }; let fout := { v with zaak := { v.zaak with verwijtWerkgever := true } }; let sep := Datum.nr ⟨2026, 9, 1⟩
    v.uitspraakMogelijk { eindigt := sep } = true ∧ v.uitspraakMogelijk { eindigt := sep + 400 } = true ∧ v.uitspraakMogelijk { eindigt := sep - 1 } = false ∧ { v with moetSnelEindigen := false }.uitspraakMogelijk { eindigt := sep } = false ∧
    v.uitspraakMogelijk { eindigt := sep, billijk := 1 } = false ∧ fout.uitspraakMogelijk { eindigt := sep, billijk := 1000000 } = true ∧ fout.uitspraakMogelijk { eindigt := sep, loonvergoeding := 1 } = false ∧
    fout.uitspraakMogelijk { eindigt := sep, aanWerkgever := 1 } = false ∧ fout.uitspraakMogelijk { eindigt := sep, combinatie := 1 } = false := by decide +kernel

/-- **Bij een contract dat niet tussentijds kan worden opgezegd, kan de werknemer die weg wil, zelf moeten betalen**, als de rechter dat billijk vindt of als hij zich ernstig misdroeg. Hij kan ook geld krijgen, maar niet allebei. De grens is in beide gevallen het resterende loon in geld. -/
theorem art7_671c_lid3 : let m (werknemer werkgever foutWerkgever foutWerknemer : Bool) (u : Ontbindingsuitspraak) :=
      Werknemersontbinding.uitspraakMogelijk { zaak := { voorbeeldZaak (voorbeeldTijdelijkContract []) with verwijtWerkgever := foutWerkgever, verwijtWerknemer := foutWerknemer }, billijkVoorWerknemer := werknemer, billijkVoorWerkgever := werkgever } u
    let sep := Datum.nr ⟨2026, 9, 30⟩; let krijgt (n : Nat) : Ontbindingsuitspraak := { eindigt := sep, loonvergoeding := n }; let betaalt (n : Nat) : Ontbindingsuitspraak := { eindigt := sep, aanWerkgever := n }
    m false false false false { eindigt := sep } = true ∧ m true false false false (krijgt 4500000) = true ∧ m true false false false (krijgt 4500001) = false ∧ m false true true true (krijgt 1) = false ∧ m false true false false (betaalt 4500000) = true ∧ m false false false true (betaalt 4500000) = true ∧
    m false true false true (betaalt 4500001) = false ∧ m true false true false (betaalt 1) = false ∧ m true false true false { krijgt 1 with billijk := 1 } = true ∧ m false false true false { eindigt := sep, billijk := 1 } = true ∧ m true false false false { eindigt := sep, billijk := 1 } = false ∧
    m true true true true { krijgt 1 with aanWerkgever := 1 } = false ∧ m true true true true { betaalt 1 with billijk := 1 } = false ∧ m false false false false { eindigt := Datum.nr ⟨2028, 1, 1⟩ } = false := by decide +kernel

/-- **Loopt een tijdelijk contract niet vanzelf af, dan kan de rechter het ook na de afgesproken dag laten eindigen.** Dat is zo na een vast contract dat partijen samen beëindigden, en als in het contract staat dat moet worden opgezegd. Het geldt voor beide verzoeken. De loonvergoeding blijft begrensd door de afgesproken dag. Loopt het wel vanzelf af, dan kan het niet langer duren. De geschatte dag van een project bindt de rechter niet. -/
theorem art7_671b_en_7_671c_opzeggingNodig : let na (e : OnbepaaldEinde) := voorbeeldVastDanTijdelijk e ⟨2026, 2, 1⟩ 0 []; let maart := Datum.nr ⟨2027, 3, 31⟩; let sep := Datum.nr ⟨2026, 9, 30⟩
    let z (e : Eindegeval) : Ontbindingszaak := { voorbeeldZaak voorbeeldVast with opzegging := { op := 0, door := .werknemer, duur := { einde := e } } }
    let wg (e : Eindegeval) (u : Ontbindingsuitspraak) := { voorbeeldOntbinding (.verstoord true true) with zaak := z e }.uitspraakMogelijk u; let wn (e : Eindegeval) (u : Ontbindingsuitspraak) := Werknemersontbinding.uitspraakMogelijk { zaak := z e, billijkVoorWerknemer := true } u
    let bepaald : Eindegeval := { na .ontbonden with vereiste := { schriftelijkBepaald := true } }; let project := voorbeeldZaak { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .nietKalender true none }
    wg (na .wederzijdsGoedvinden) { eindigt := maart } = true ∧ wn (na .wederzijdsGoedvinden) { eindigt := maart } = true ∧ wg bepaald { eindigt := maart } = true ∧ wn bepaald { eindigt := maart } = true ∧ wg (na .ontbonden) { eindigt := maart } = false ∧ wn (na .ontbonden) { eindigt := maart } = false ∧
    wg (na .wederzijdsGoedvinden) { eindigt := sep, loonvergoeding := 900000 } = true ∧ wg (na .wederzijdsGoedvinden) { eindigt := sep, loonvergoeding := 900001 } = false ∧ wn (na .wederzijdsGoedvinden) { eindigt := maart, loonvergoeding := 1 } = false ∧
    project.eindeMogelijk maart = true ∧ { project with geschatEinde := some sep }.eindeMogelijk maart = true ∧ { project with geschatEinde := some sep }.binnenRestloon maart 1 = false := by decide +kernel

/-- **De werkgever kan de werknemer alleen bij ernstig wangedrag laten betalen, de rechter kan dat op verzoek van de werknemer ook als het billijk is.** Andersom hoeft een vergoeding aan de werknemer alleen billijk te worden gevonden als hij het verzoek zelf deed; bij een verzoek van de werkgever noemt de wet die voorwaarde niet. -/
theorem art7_671b_en_7_671c (b : Bool) : let z := voorbeeldZaak (voorbeeldTijdelijkContract []); let sep := Datum.nr ⟨2026, 9, 30⟩; let werkgever : Werkgeversontbinding := { voorbeeldOntbinding (.verstoord true true) (voorbeeldTijdelijkContract []) with zaak := z }
    werkgever.uitspraakMogelijk { eindigt := sep, aanWerkgever := 1 } = false ∧ Werknemersontbinding.uitspraakMogelijk { zaak := z, billijkVoorWerkgever := b } { eindigt := sep, aanWerkgever := 1 } = b ∧
    werkgever.uitspraakMogelijk { eindigt := sep, loonvergoeding := 1 } = true ∧ Werknemersontbinding.uitspraakMogelijk { zaak := z, billijkVoorWerknemer := b } { eindigt := sep, loonvergoeding := 1 } = b := by
  cases b <;> decide +kernel

/-- **Voor een functie die de Minister in beide regelingen aanwees, geldt geen hoogste bedrag**, zoals bij een profvoetballer die zijn contract wil breken. Dat werkt alleen voor wat de werknemer betaalt, niet voor wat hij krijgt, en het moet nog steeds billijk of verwijtbaar zijn. Een functie die volgens art. 7:668a lid 8 van de ketenregeling is uitgezonderd, is altijd door de Minister aangewezen. -/
theorem art7_671c_lid4 (k : Ketenuitsluitingsgrond) (s : Schakelsoort) (h : k.toegelaten s = true) (hf : ∀ doel delen, k ≠ .educatie doel delen) : k.doorMinister = true ∧ hogereVergoedingMogelijk true k = true ∧ hogereVergoedingMogelijk false k = false ∧ hogereVergoedingMogelijk true (.educatie true []) = false ∧
    (let v (billijk : Bool) : Werknemersontbinding := { zaak := voorbeeldZaak (voorbeeldTijdelijkContract []), billijkVoorWerknemer := true, billijkVoorWerkgever := billijk, functie := some (true, k) }; let sep := Datum.nr ⟨2026, 9, 30⟩
      (v true).uitspraakMogelijk { eindigt := sep, aanWerkgever := 4500001 } = true ∧ (v false).uitspraakMogelijk { eindigt := sep, aanWerkgever := 1 } = false ∧ (v true).uitspraakMogelijk { eindigt := sep, loonvergoeding := 4500001 } = false ∧
      { v true with zaak := voorbeeldZaak voorbeeldVast }.uitspraakMogelijk { eindigt := sep, aanWerkgever := 1 } = false) := by
  have d : k.doorMinister = true := by cases k <;> simp_all [Ketenuitsluitingsgrond.toegelaten, Ketenuitsluitingsgrond.doorMinister]
  have m : hogereVergoedingMogelijk true k = true := by simp [hogereVergoedingMogelijk, d]
  refine ⟨d, m, by simp [hogereVergoedingMogelijk], rfl, ?_, ?_, ?_, ?_⟩
  · simp only [Werknemersontbinding.uitspraakMogelijk, Werknemersontbinding.aanWerkgeverMogelijk, Option.any_some, m, Bool.or_true]; decide +kernel
  · simp only [Werknemersontbinding.uitspraakMogelijk, Werknemersontbinding.aanWerkgeverMogelijk, Option.any_some, m, Bool.or_true]; decide +kernel
  · simp only [Werknemersontbinding.uitspraakMogelijk, Werknemersontbinding.aanWerkgeverMogelijk, Option.any_some, m, Bool.or_true]; decide +kernel
  · simp only [Werknemersontbinding.uitspraakMogelijk, Werknemersontbinding.aanWerkgeverMogelijk, Option.any_some, m, Bool.or_true]; decide +kernel

/-! ## Bedingen (art. 7:671b lid 11 en 7:671c lid 5) -/

/-- Een beding over de mogelijkheid van een partij om de rechter ontbinding te vragen. -/
@[artikel "7:671b" 11, artikel "7:671c" 5]
inductive Ontbindingsbeding where
  /-- Hij kan geen ontbinding vragen. -/
  | uitsluiting
  /-- Hij kan dat pas vanaf deze dag. -/
  | pasVanaf (dag : Dag)
  /-- De werkgever kan dat alleen om deze gronden. -/
  | alleenOm (gronden : List RedelijkeOntslaggrond)
  deriving DecidableEq, Repr

/-- Laat het beding, als het zou gelden, een verzoek op dag `op` toe? `grond`: de grond van de werkgever; `none`: de werknemer vraagt het. -/
@[artikel "7:671b" 11, artikel "7:671c" 5]
def Ontbindingsbeding.laatToe (b : Ontbindingsbeding) (grond : Option RedelijkeOntslaggrond) (op : Dag) : Bool := match b with
  | .uitsluiting => false
  | .pasVanaf dag => decide (dag ≤ op)
  | .alleenOm gronden => grond.all gronden.contains

/-- Art. 7:671b lid 11 en 7:671c lid 5: elk beding dat de mogelijkheid "uitsluit of beperkt", is nietig, waar het ook in staat. Een lijst waarin alle gronden van de wet staan, beperkt niets. -/
@[artikel "7:671b" 11, artikel "7:671c" 5]
def Ontbindingsbeding.geldigheid (b : Ontbindingsbeding) (bron : Afspraakbron) : Geldigheid := (Arbeidsdwang.tenNadeleAlleen [] (some .nietig)).beding bron (match b with
  | .uitsluiting | .pasVanaf _ => true
  | .alleenOm gronden => ![RedelijkeOntslaggrond.a, .b, .c, .d, .e, .f, .g, .h, .i].all gronden.contains)

/-- Art. 7:671b lid 11 en 7:671c lid 5: staat de weg naar de rechter ondanks het beding open? -/
@[artikel "7:671b" 11, artikel "7:671c" 5]
def Ontbindingsbeding.verzoekMogelijk (b : Ontbindingsbeding) (bron : Afspraakbron) (grond : Option RedelijkeOntslaggrond) (op : Dag) : Bool := b.geldigheid bron != .geldig || b.laatToe grond op

/-- **Geen afspraak kan de weg naar de rechter versperren**, niet voor de werkgever en niet voor de werknemer, op geen dag en om geen grond, ook niet in een cao. Elk beding dat een verzoek zou tegenhouden, is nietig. -/
theorem art7_671b_lid11_en_7_671c_lid5 (b : Ontbindingsbeding) (bron : Afspraakbron) (grond : Option RedelijkeOntslaggrond) (op : Dag) : b.verzoekMogelijk bron grond op = true ∧ (b.laatToe grond op = false → b.geldigheid bron = .nietig) := by
  have n : (Arbeidsdwang.tenNadeleAlleen [] (some .nietig)).beding bron true = .nietig := by cases bron <;> decide
  cases b with
  | uitsluiting => simp [Ontbindingsbeding.verzoekMogelijk, Ontbindingsbeding.geldigheid, n]
  | pasVanaf dag => simp [Ontbindingsbeding.verzoekMogelijk, Ontbindingsbeding.geldigheid, n]
  | alleenOm l =>
    cases h : [RedelijkeOntslaggrond.a, .b, .c, .d, .e, .f, .g, .h, .i].all l.contains
    · simp only [Ontbindingsbeding.verzoekMogelijk, Ontbindingsbeding.geldigheid, h, Bool.not_false, n]; simp
    · have k : (Ontbindingsbeding.alleenOm l).laatToe grond op = true := by
        simp only [List.all_eq_true] at h
        cases grond with
        | none => rfl
        | some x => exact h x (by cases x <;> decide)
      simp [Ontbindingsbeding.verzoekMogelijk, k]

/-- **Een beding dat de werkgever alle gronden laat, is geldig; laat het er één weg, dan is het nietig.** -/
theorem Ontbindingsbeding.grenzen (bron : Afspraakbron) (x : RedelijkeOntslaggrond) : let alle : List RedelijkeOntslaggrond := [.a, .b, .c, .d, .e, .f, .g, .h, .i]
    (Ontbindingsbeding.alleenOm alle).geldigheid bron = .geldig ∧ (Ontbindingsbeding.alleenOm (alle.filter (· != x))).geldigheid bron = .nietig ∧ (Ontbindingsbeding.alleenOm (alle.filter (· != x))).laatToe (some x) 0 = false ∧
    (Ontbindingsbeding.pasVanaf 10).laatToe none 9 = false ∧ (Ontbindingsbeding.pasVanaf 10).laatToe none 10 = true ∧ Ontbindingsbeding.uitsluiting.laatToe none 0 = false := by
  cases bron <;> cases x <;> decide

end Wetgeving.BurgerlijkWetboek
