import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvVergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Herstructurering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVermogen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsvergadering
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Bewijs

/-!
# Burgerlijk Wetboek Boek 2, titel 7: wat fusie, splitsing en omzetting delen (2): verzet, besluit, akte en vernietiging

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vervolg op `Herstructurering.lean`. De regels dragen het nummer van het fusieartikel; afdeling 4 (splitsing) en de grensoverschrijdende varianten zeggen vaak
hetzelfde. Wat daar afwijkt, is een argument: de verzettermijn in maanden, en een plafond voor de meerderheid die de statuten eisen.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:316 lid 2 en 2:317 lid 2: de maand eindigt op dezelfde datum een maand later, en op een zaterdag, zondag of feestdag schuift die dag door (art. 1 lid 1
  Algemene termijnenwet). Op de laatste dag kan nog verzet worden gedaan; de dag erna kan het besluit worden genomen.
- Art. 2:317 lid 3, eerste zin: "op dezelfde wijze" omvat ook de oproeping en de inzage (art. 2:42, 2:123 en 2:233). Andere lezing: alleen de stemming.
- Art. 2:317 lid 3, tweede zin: alleen de instemming van aandeelhouders telt. Vraagt de wet die van "alle vergadergerechtigden" (art. 2:226 lid 2), dan is bij een fusie die van alle aandeelhouders genoeg, met of zonder stem. Het vergaderrecht van art. 2:227 lid 4 is van certificaathouders, vruchtgebruikers en pandhouders; hun instemming is
  voor een fusie niet nodig. Andere lezing: de eerste zin ("op dezelfde wijze") haalt ook die instemming binnen. Art. 2:226 lid 2 telt wel, want art. 2:330 lid 2 zet het alleen voor art. 2:333h opzij.
- Art. 2:317 lid 3, vierde zin: "alle stemgerechtigde leden of aandeelhouders": ieder moet voor stemmen; wie wegblijft of zich onthoudt, houdt het besluit tegen.
  Andere lezing: algemene stemmen in een voltallige vergadering, zoals bij de statutenwijziging zelf (art. 2:43 lid 2 en 2:121 lid 1). Een stichting heeft geen
  leden; daar geldt alleen lid 5.
- Art. 2:317 lid 3 bij een stichting: art. 2:293 laat alles aan de statuten over. Wat zij aan stemmen eisen, geldt, ook als dat minder is dan de helft. Zwijgen zij, dan is meer dan de helft
  genoeg. Andere lezing: dan is er geen eis, want de wet noemt er voor een stichting geen.
- Art. 2:317 lid 4: "voor zover": wat de statuten voor fusiebesluiten zelf regelen (oproeping, meerderheid, quorum, instemming, goedkeuring), vervangt alleen dat deel
  van lid 3. Bij een nv of bv blijven de volstrekte meerderheid (art. 2:120 en 2:230) en de gewone oproepingstermijn (art. 2:115 en 2:225) gelden: die zijn er voor elk besluit van de algemene vergadering, niet
  alleen door lid 3. De inzage van art. 2:123 en 2:233 kan wel vervallen. Bij een vereniging geldt dat ook voor de zeven dagen van art. 2:42, want die termijn is er alleen voor een statutenwijziging; een algemene
  termijn kent de wet daar niet.
- Art. 2:317 lid 5: de rechtbank mag ook al goedkeuren voordat de stichting besluit; het lid noemt geen volgorde. Andere lezing: "Een besluit tot fusie … behoeft de goedkeuring", dus er moet eerst een besluit zijn.
- Art. 2:318 lid 1, tweede zin: de zes maanden lopen vanaf de laatste aankondiging, net als bij art. 2:316 en 2:317. Andere lezing: vanaf de eerste.
- Art. 2:318 lid 1, tweede zin: de extra maand geldt alleen als het verzet pas na die zes maanden uit de weg is. Andere lezing: ook bij verzet dat eerder is
  ingetrokken; dat kan de termijn dan korter of langer maken.
- Art. 2:318 lid 4: "binnen een maand" loopt vanaf de dag waarop de fusie van kracht wordt. Art. 2:334n lid 4 zegt "binnen een maand na de splitsing". Andere
  lezing: vanaf de akte, zoals in lid 3.
- Art. 2:323 lid 1 onder c: nam een partij het vereiste besluit helemaal niet, dan is er ook een grond: een besluit dat er niet is, is niet "van kracht". Anders was juist het ergste gebrek onaantastbaar. Andere lezing: lid 1 is een gesloten
  lijst ("alleen") en vraagt een besluit waar iets aan mankeert; zonder besluit is er dan hooguit een onjuiste verklaring van de notaris (onder b).
- Art. 2:323 lid 1 onder c: "een voor de fusie vereist besluit" is het besluit waarop de fusie rust: het laatste dat het vereiste orgaan voor of op de dag van de akte nam. Is een gebrekkig besluit voor de akte foutloos overgedaan, dan is er geen
  grond; een besluit van na de akte kan het verzuim alleen nog herstellen (lid 3 en 4). Andere lezing: elk gebrekkig besluit is een grond, ook als er daarna een goed besluit kwam.
- Art. 2:323 lid 1 onder b met 2:316 lid 4: hebben niet alle partijen aangekondigd, dan liep de verzettermijn nooit af. Elk verzet is dan op tijd, en een akte terwijl dat nog loopt is een grond. Is er geen verzet, dan is het ontbreken van de
  aankondiging zelf geen grond.
- Art. 2:323 lid 2: een fusie is pas vernietigd als de uitspraak onherroepelijk is; lid 8 maakt alleen die bindend voor ieder. Andere lezing: al met de uitspraak zelf, tenzij er beroep loopt.
- Art. 2:323 lid 5: schadevergoeding is er alleen voor wie de vordering tot vernietiging kon instellen: een belanghebbende, op tijd, tegen de rechtspersoon en bij de rechter van lid 2. Het lid gaat
  over "de eiser tot vernietiging" en over een verzuim dat "tot vernietiging had kunnen leiden", dus het verzuim moet er echt zijn (`Titel7Totstandkoming.gronden`); na zes maanden of na herstel (lid 3) kan dat niet meer, en zonder die grens zou de eis tot schadevergoeding
  nooit verlopen. Andere lezing: wie te laat is, kan toch nog geld krijgen, want het verzuim had eerder tot vernietiging kunnen leiden.
- Art. 2:322 lid 2: zijn er registers in meer dan een woonplaats, dan telt de laatste nederlegging.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Waarborg en verzet (art. 2:316) -/

/-- Art. 2:316 lid 1: een partij moet een schuldeiser "die dit verlangt" zekerheid of een andere waarborg geven, maar niet "indien de schuldeiser voldoende
waarborgen heeft of de vermogenstoestand … na de fusie niet minder waarborg zal bieden … dan er voordien is". -/
@[artikel "2:316" 1]
def titel7WaarborgNodig (verlangd heeftVoldoendeWaarborgen vermogenstoestandNietMinder : Bool) : Bool :=
  verlangd && !(heeftVoldoendeWaarborgen || vermogenstoestandNietMinder)

/-- Hoe een verzet ervoor staat. -/
@[artikel "2:316" 4]
inductive Titel7Verzetstand where
  /-- Nog niet beslist, of gegrond verklaard. -/
  | loopt
  | ingetrokken (op : Dag)
  /-- Opgeheven; `uitvoerbaarOp`: vanaf die dag is de opheffing uitvoerbaar. -/
  | opgeheven (uitvoerbaarOp : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:316 lid 4: vanaf deze dag staat het verzet de akte niet meer in de weg. -/
@[artikel "2:316" 4]
def Titel7Verzetstand.vrijOp : Titel7Verzetstand → Option Dag
  | .loopt => none
  | .ingetrokken d | .opgeheven d => some d

/-- Een verzet tegen het voorstel. -/
@[artikel "2:316" 2]
structure Titel7Verzet where
  ingediend : Dag
  /-- Door een schuldeiser van een van de partijen. -/
  doorSchuldeiser : Bool := true
  /-- "door het indienen van een verzoek bij de rechtbank". -/
  bijRechtbank : Bool := true
  /-- "met vermelding van de waarborg die wordt verlangd". -/
  waarborgVermeld : Bool := true
  stand : Titel7Verzetstand := .loopt
  deriving DecidableEq, Repr

/-- Art. 2:316 lid 2, eerste zin: de laatste dag voor verzet: "Tot een maand nadat alle" partijen hebben aangekondigd (`titel7Aangekondigd`). `maanden`: bij een
grensoverschrijdende fusie, splitsing of omzetting drie. -/
@[artikel "2:316" 2]
def titel7VerzetTotEnMet (aangekondigd : Dag) (maanden : Nat := 1) : Option Dag := AlgemeneTermijnenwet.einddag aangekondigd (.maanden maanden)

/-- Art. 2:316 lid 2, eerste zin: het verzet is tijdig gedaan. Zolang niet alle partijen hebben aangekondigd (`none`), loopt de termijn nog niet af. -/
@[artikel "2:316" 2, artikel "2:316" 4]
def Titel7Verzet.tijdig (v : Titel7Verzet) (aangekondigd : Option Dag) (maanden : Nat := 1) : Bool :=
  v.doorSchuldeiser && v.bijRechtbank && aangekondigd.all fun a => (titel7VerzetTotEnMet a maanden).any (v.ingediend ≤ ·)

/-- Wat de rechter bij het verzet vaststelt. -/
@[artikel "2:316" 2, artikel "2:316" 3]
structure Titel7Verzetbeslissing where
  /-- De verzoeker maakte aannemelijk "dat de vermogenstoestand van de verkrijgende rechtspersoon na de fusie minder waarborg zal bieden". -/
  minderWaarborgAannemelijk : Bool
  /-- En "dat van de rechtspersoon niet voldoende waarborgen zijn verkregen". -/
  onvoldoendeVerkregenAannemelijk : Bool
  beslistOp : Dag
  /-- Lid 3: de rechter gaf de partijen tot en met deze dag de gelegenheid een door hem omschreven waarborg te geven. -/
  gelegenheidTot : Option Dag := none
  /-- De waarborgen die partijen alsnog gaven: de dag, en of het de omschreven waarborg is. Een partij is genoeg. -/
  gegeven : List (Dag × Bool) := []
  deriving DecidableEq, Repr

/-- Art. 2:316 lid 1 en 3: er is alsnog een waarborg gegeven, "Voordat de rechter beslist"; stelde hij een termijn, dan ook binnen die termijn en zoals hij haar omschreef. -/
@[artikel "2:316" 1, artikel "2:316" 3]
def Titel7Verzetbeslissing.alsnogGegeven (b : Titel7Verzetbeslissing) : Bool :=
  b.gegeven.any fun (op, omschreven) => decide (op ≤ b.beslistOp) && b.gelegenheidTot.all fun tot => omschreven && decide (op ≤ tot)

/-- Art. 2:316 lid 1 en 2: het verzet is gegrond. De rechtbank wijst het af als de verzoeker een van beide punten niet aannemelijk maakt. -/
@[artikel "2:316" 1, artikel "2:316" 2]
def Titel7Verzet.gegrond (v : Titel7Verzet) (aangekondigd : Option Dag) (b : Titel7Verzetbeslissing) (maanden : Nat := 1) : Bool :=
  v.tijdig aangekondigd maanden && titel7WaarborgNodig v.waarborgVermeld (!b.onvoldoendeVerkregenAannemelijk) (!b.minderWaarborgAannemelijk) && !b.alsnogGegeven

/-- Art. 2:316 lid 5: is de akte al verleden, dan kan de rechter "op een ingesteld rechtsmiddel" een waarborg bevelen. Uitkomst: (bevel kan, dwangsom kan). -/
@[artikel "2:316" 5]
def titel7WaarborgNaAkte (akteVerleden rechtsmiddelIngesteld : Bool) : Bool × Bool := (akteVerleden && rechtsmiddelIngesteld, akteVerleden && rechtsmiddelIngesteld)

/-- **Een bank met een hypotheek krijgt niets extra's, en een schuldeiser die niets vraagt ook niet.** Wordt de verkrijger niet minder solide, dan hoeft het ook
niet. Bij verzet moet de schuldeiser beide punten aannemelijk maken. -/
theorem art2_316_lid1_2_bewijs : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Titel7Verzet := { ingediend := d + 10 }; let g (a b : Bool) := v.gegrond (some d) ⟨a, b, d + 60, none, []⟩
    titel7WaarborgNodig true false false = true ∧ titel7WaarborgNodig false false false = false ∧ titel7WaarborgNodig true true false = false ∧ titel7WaarborgNodig true false true = false ∧
    g true true = true ∧ g true false = false ∧ g false true = false ∧
    { v with waarborgVermeld := false }.gegrond (some d) ⟨true, true, d + 60, none, []⟩ = false := by decide +kernel

/-- **Kondigt de laatste partij aan op 1 september 2026, dan kan verzet tot en met 1 oktober.** Valt de laatste dag op een zondag, zoals 1 november 2026, dan kan
het maandag 2 november nog. Na 31 januari 2028 is de laatste dag 29 februari. Bij een grensoverschrijdende fusie is het drie maanden. -/
theorem art2_316_lid2_termijn : let d := Datum.nr ⟨2026, 9, 1⟩; let v (op : Dag) : Titel7Verzet := { ingediend := op }
    (v (Datum.nr ⟨2026, 10, 1⟩)).tijdig (some d) = true ∧ (v (Datum.nr ⟨2026, 10, 2⟩)).tijdig (some d) = false ∧ (v (Datum.nr ⟨2028, 1, 1⟩)).tijdig none = true ∧
    (v (Datum.nr ⟨2026, 11, 2⟩)).tijdig (some (Datum.nr ⟨2026, 9, 30⟩)) = false ∧ titel7VerzetTotEnMet (Datum.nr ⟨2026, 9, 30⟩) = some (Datum.nr ⟨2026, 10, 30⟩) ∧
    titel7VerzetTotEnMet (Datum.nr ⟨2026, 10, 1⟩) = some (Datum.nr ⟨2026, 11, 2⟩) ∧ titel7VerzetTotEnMet (Datum.nr ⟨2028, 1, 31⟩) = some (Datum.nr ⟨2028, 2, 29⟩) ∧
    (v (Datum.nr ⟨2026, 12, 1⟩)).tijdig (some d) 3 = true ∧ (v (Datum.nr ⟨2026, 12, 2⟩)).tijdig (some d) 3 = false ∧
    { v d with doorSchuldeiser := false }.tijdig (some d) = false ∧ { v d with bijRechtbank := false }.tijdig (some d) = false := by decide +kernel

/-- **De partijen kunnen het verzet tijdens de procedure nog stoppen met een waarborg.** Gaf de rechter een termijn, dan telt alleen de waarborg die hij omschreef,
op tijd. Na de beslissing helpt een waarborg niet meer, ook niet als de termijn nog liep. Een te laat verzet is nooit gegrond. -/
theorem art2_316_lid3_gelegenheid : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Titel7Verzet := { ingediend := d + 10 }; let b : Titel7Verzetbeslissing := ⟨true, true, d + 60, none, []⟩
    let g (b : Titel7Verzetbeslissing) := v.gegrond (some d) b
    g { b with gegeven := [(d + 60, false)] } = false ∧ g { b with gegeven := [(d + 61, false)] } = true ∧
    g { b with gelegenheidTot := some (d + 50), gegeven := [(d + 50, true)] } = false ∧ g { b with gelegenheidTot := some (d + 50), gegeven := [(d + 51, true)] } = true ∧
    g { b with gelegenheidTot := some (d + 50), gegeven := [(d + 50, false)] } = true ∧ g { b with gegeven := [(d + 61, false), (d + 20, true)] } = false ∧
    g { b with gelegenheidTot := some (d + 70), gegeven := [(d + 65, true)] } = true ∧ g { b with gelegenheidTot := some (d + 70), gegeven := [(d + 60, true)] } = false ∧
    { v with ingediend := d + 40 }.gegrond (some d) b = false ∧ { v with ingediend := d + 40 }.gegrond (some d) b 3 = true := by decide +kernel

/-- **Is de akte al verleden, dan kan de rechter de fusie niet meer tegenhouden maar wel een waarborg afdwingen**, net als wanneer een nv haar kapitaal al heeft
verminderd (art. 2:100 lid 4). -/
theorem art2_316_lid5_naAkte (a r : Bool) : titel7WaarborgNaAkte a r = (art2_100_lid4_bevelWaarborg r a, art2_100_lid4_bevelWaarborg r a) ∧
    titel7WaarborgNaAkte true true = (true, true) := by cases a <;> cases r <;> decide

/-! ## Het besluit (art. 2:317) -/

/-- Art. 2:317 lid 1, eerste zin: wie besluit: de algemene vergadering, en bij een stichting "degene die de statuten mag wijzigen of, als geen ander dat mag, …
het bestuur". -/
@[artikel "2:317" 1]
def titel7Beslisser (vorm : Rechtsvorm) (magStatutenWijzigen : Option Ontbindingsorgaan) : Ontbindingsorgaan :=
  if vorm == .stichting then magStatutenWijzigen.getD .bestuur else .algemeneVergadering

/-- Art. 2:317 lid 2: vanaf wanneer een besluit kan: "na verloop van een maand na de dag waarop alle" partijen hebben aangekondigd. -/
@[artikel "2:317" 2]
def titel7BesluitKan (aangekondigd : Option Dag) (op : Dag) : Bool := aangekondigd.any fun a => (titel7VerzetTotEnMet a).any (· < op)

/-- **Zolang een schuldeiser nog in verzet kan komen, kan niemand tot de fusie besluiten, en daarna wel.** De maand van art. 2:316 en die van art. 2:317 sluiten op
elkaar aan. Bij drie maanden verzet, over de grens, kan het besluit al vallen terwijl een schuldeiser nog in verzet kan komen. -/
theorem art2_317_lid2_naVerzettermijn (a op : Dag) : titel7BesluitKan (some a) op = !({ ingediend := op } : Titel7Verzet).tijdig (some a) ∧ titel7BesluitKan none op = false ∧
    titel7BesluitKan (some (Datum.nr ⟨2026, 9, 1⟩)) (Datum.nr ⟨2026, 10, 1⟩) = false ∧ titel7BesluitKan (some (Datum.nr ⟨2026, 9, 1⟩)) (Datum.nr ⟨2026, 10, 2⟩) = true ∧
    titel7BesluitKan (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 2, 29⟩) = false ∧ titel7BesluitKan (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 3, 1⟩) = true ∧
    ({ ingediend := Datum.nr ⟨2026, 10, 2⟩ } : Titel7Verzet).tijdig (some (Datum.nr ⟨2026, 9, 1⟩)) 3 = true := by
  refine ⟨?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [titel7BesluitKan, Titel7Verzet.tijdig, titel7VerzetTotEnMet, AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag, Option.any_some, Option.all_some,
    Option.map_some, Bool.true_and]
  rw [← decide_not]
  exact decide_eq_decide.2 Nat.not_le.symm

/-- Een meerderheid van ten minste `teller`/`noemer` van de uitgebrachte stemmen, of van meer dan dat deel (`meerDan`). -/
@[artikel "2:317" 3, artikel "2:317" 6]
structure Titel7Meerderheid where
  teller : Nat
  noemer : Nat
  /-- "meer dan": precies dat deel is niet genoeg, zoals bij de volstrekte meerderheid. -/
  meerDan : Bool := false
  deriving DecidableEq, Repr

/-- De meerderheid is gehaald. `plafond`: de statuten mogen niet meer eisen dan dit deel (art. 2:317 lid 6: drie vierden; afdeling 3A en 6: negentig procent). -/
@[artikel "2:317" 3, artikel "2:317" 6]
def Titel7Meerderheid.gehaald (m : Titel7Meerderheid) (plafond : Option Titel7Meerderheid) (s : Stemming) : Bool :=
  (m :: plafond.toList).any fun m => decide (0 < s.uitgebracht) &&
    if m.meerDan then decide (m.teller * s.uitgebracht < m.noemer * s.voor) else decide (m.teller * s.uitgebracht ≤ m.noemer * s.voor)

/-- **Vijf van de tien stemmen is wel de helft, maar geen volstrekte meerderheid.** Eisen de statuten "meer dan de helft", dan zijn er zes nodig. Dat is dezelfde eis als de volstrekte meerderheid van
art. 2:120 lid 1 en 2:230 lid 1. -/
theorem art2_317_lid3_meerDanDeHelft (s : Stemming) (h : 0 < s.uitgebracht) : (Titel7Meerderheid.mk 1 2 true).gehaald none s = s.volstrekt ∧
    (Titel7Meerderheid.mk 1 2 true).gehaald none { voor := 5, uitgebracht := 10 } = false ∧ (Titel7Meerderheid.mk 1 2 false).gehaald none { voor := 5, uitgebracht := 10 } = true ∧
    (Titel7Meerderheid.mk 1 2 true).gehaald none { voor := 6, uitgebracht := 10 } = true := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [Titel7Meerderheid.gehaald, Stemming.volstrekt, h]

/-- Wat de statuten eisen om een afzonderlijke bepaling te wijzigen (art. 2:317 lid 3, vierde zin). -/
@[artikel "2:317" 3]
structure Titel7Statutenbepaling where
  /-- De bijzondere meerderheid; `none`: de statuten sluiten wijziging van deze bepaling uit. -/
  meerderheid : Option Titel7Meerderheid
  /-- De bepaling zal "na de fusie onverminderd … gelden". -/
  blijftGelden : Bool := false
  deriving DecidableEq, Repr

/-- De oproeping en inzage bij een vereniging, coöperatie of onderlinge (art. 2:42). De dagen tellen voor de vergadering. -/
@[artikel "2:317" 3]
structure Titel7Ledenoproep where
  voorstelVermeld : Bool := false
  /-- De vereniging heeft afdelingen of afgevaardigden: dan geldt de langere termijn van art. 2:42 lid 2, tweede zin. `none`: niet opgegeven, en dan moet de oproeping in beide gevallen goed zijn. -/
  metAfdelingenOfAfgevaardigden : Option Bool := none
  afschriftWoordelijk : Bool := false
  geschiktePlaats : Bool := false
  inzageTotNaDag : Bool := false
  dagenOproep : Nat := 0
  dagenInzageOfKennis : Nat := 0
  deriving DecidableEq, Repr

/-- De oproeping van de aandeelhouders van een nv of bv (art. 2:115 en 2:225). -/
@[artikel "2:317" 3]
structure Titel7Aandeelhoudersoproep where
  /-- Zoveel dagen voor de vergadering is er opgeroepen; `none`: niet. -/
  dagen : Option Nat := none
  notering : Notering
  /-- Een machtiging van de voorzieningenrechter (art. 2:111 en 2:221). -/
  machtiging : Option Oproepmachtiging := none
  deriving DecidableEq, Repr

/-- Er is niets ter inzage gelegd. -/
def titel7GeenInzage : Wijzigingsvoorstel :=
  { gemeld := false, tegelijkNeergelegd := false, woordelijk := false, inzageTotAfloop := false, inzageAnderen := false, gratisAfschrift := false, gratisAfschriftAnderen := false }

/-- **Wie niets ter inzage legt, mist elk van de zeven eisen van art. 2:123 en 2:233, en elk daarvan is al genoeg voor een fout.** Ontbreken alleen de gratis afschriften (lid 3), dan kan er nog wel worden besloten; ontbreekt er iets anders,
dan niet. -/
theorem art2_123_elkeEis (s : Stemming) (h : s.eenstemmigVoltallig = false) : let g := titel7GeenInzage
    let inzage : List Wijzigingsvoorstel := [{ gemeld := g.gemeld }, { tegelijkNeergelegd := g.tegelijkNeergelegd }, { woordelijk := g.woordelijk }, { inzageTotAfloop := g.inzageTotAfloop }, { inzageAnderen := g.inzageAnderen }]
    let afschrift : List Wijzigingsvoorstel := [{ gratisAfschrift := g.gratisAfschrift }, { gratisAfschriftAnderen := g.gratisAfschriftAnderen }]
    (inzage ++ afschrift).all (!·.inOrde) = true ∧ inzage.all (fun v => !art2_123_kanBesluiten v s && !art2_233_kanBesluiten v false false) = true ∧
    afschrift.all (fun v => art2_123_kanBesluiten v s && art2_233_kanBesluiten v false false) = true := by
  simp [titel7GeenInzage, Wijzigingsvoorstel.inOrde, Wijzigingsvoorstel.terInzage, art2_123_kanBesluiten, art2_233_kanBesluiten, h]

/-- Een quorum voor een statutenwijziging (art. 2:43 lid 1, 2:120 lid 2 en 3 en 2:230 lid 2 en 3). -/
@[artikel "2:317" 3]
structure Titel7Quorum where
  /-- Hoeveel er volgens de statuten ten minste moet zijn vertegenwoordigd: kapitaal, of bij leden het aantal leden. `none`: zij eisen niets. -/
  statutair : Option Nat
  /-- Dit is een tweede vergadering, omdat het quorum er in de eerste niet was. -/
  tweedeVergadering : Bool := false
  /-- De oproeping daarvoor meldt "dat en waarom een besluit kan worden genomen" zonder quorum. -/
  oproepingMeldtDat : Bool := false
  /-- Wat de statuten zeggen over een tweede vergadering zonder quorum: die kan, of die kan niet. `none`: niets. -/
  statutenOverTweede : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:317 lid 3, eerste zin: het quorum is er. Alleen bij een nv of bv geeft de wet zelf een tweede vergadering zonder quorum (art. 2:120 lid 3 en 2:230 lid 3); bij leden en bij een stichting
kan die alleen als de statuten dat zeggen. -/
@[artikel "2:317" 3]
def Titel7Quorum.gehaald (q : Titel7Quorum) (vorm : Rechtsvorm) (s : Stemming) : Bool :=
  let nvOfBv := (Titel7Vennootschap.nederlands vorm).nvOfBv
  art2_120_quorum q.statutair s.vertegenwoordigd q.tweedeVergadering (q.oproepingMeldtDat || !nvOfBv) (!q.statutenOverTweede.getD nvOfBv)

/-- Art. 2:317 lid 3, tweede zin: "de instemming van alle aandeelhouders of bepaalde aandeelhouders" die de wet voor dit onderwerp vraagt, is er. Instemming van anderen telt niet: niet het vergaderrecht van art. 2:227 lid 4, en bij een
plaats buiten Nederland (art. 2:226 lid 2) alleen die van de aandeelhouders (`alleAandeelhouders`) en niet die van elke vergadergerechtigde. -/
@[artikel "2:317" 3]
def Wijzigingsonderwerp.inOrdeBijTitel7 (w : Wijzigingsonderwerp) (s : Stemming) (alleAandeelhouders : Bool) : Bool := match w with
  | .vergaderrecht _ _ => true
  | .plaatsBuitenNederland allen => art2_226_buitenland s (allen || alleAandeelhouders)
  | .stemrecht | .andereInstemming _ => w.inOrde s

/-- Art. 2:317 lid 4: wat de statuten zelf over besluiten tot fusie regelen. `none`: niets, dan geldt dat deel van lid 3. -/
@[artikel "2:317" 4]
structure Titel7EigenRegeling where
  meerderheid : Option Titel7Meerderheid := none
  quorum : Option Titel7Quorum := none
  /-- Een eigen regel voor de oproeping, en of die is gevolgd. -/
  voorbereiding : Option Bool := none
  /-- Eigen regels over instemming en goedkeuring, en of elk daarvan er is. -/
  instemming : Option (List Bool) := none
  goedkeuring : Option (List Bool) := none
  deriving DecidableEq, Repr

/-- Een besluit tot fusie of splitsing van één partij. -/
@[artikel "2:317" 1, artikel "2:317" 3]
structure Titel7Besluit where
  vorm : Rechtsvorm
  op : Dag
  door : Ontbindingsorgaan
  /-- Bij een stichting: wie volgens de statuten die statuten mag wijzigen. `none`: niemand. -/
  magStatutenWijzigen : Option Ontbindingsorgaan
  /-- De inhoud van het voorstel waarover is gestemd, en van het besluit. Dat het voor alle partijen hetzelfde voorstel is, vraagt `Fusietraject.besloten`. -/
  voorstel : List String
  inhoud : List String
  /-- Bij leden is `vertegenwoordigd` het aantal leden dat er is of is vertegenwoordigd, en `geplaatst` het aantal leden. -/
  stemming : Stemming
  /-- De stemmen die alle stemgerechtigde leden of aandeelhouders samen hebben. -/
  alleStemmen : Nat
  /-- De meerderheid die de statuten in het algemeen voor een statutenwijziging eisen. `none`: zij zwijgen daarover. -/
  algemeneEis : Option Titel7Meerderheid
  quorum : Titel7Quorum
  ledenoproep : Titel7Ledenoproep := {}
  /-- Nv en bv: wanneer er is opgeroepen. -/
  oproep : Titel7Aandeelhoudersoproep := { notering := .geen }
  /-- Nv en bv: de inzage van art. 2:123 en 2:233; bij een bv ook of alle vergadergerechtigden instemden en bestuurders en commissarissen konden adviseren. -/
  aandeelhoudersoproep : Wijzigingsvoorstel := titel7GeenInzage
  allenStemmenIn : Bool := false
  adviesMogelijk : Bool := false
  /-- Tweede zin: onderwerpen waarvoor de wet bij statutenwijziging instemming vraagt. Alleen die van aandeelhouders telt (`Wijzigingsonderwerp.inOrdeBijTitel7`), en art. 2:231 lid 4 telt bij fusie
  niet mee (art. 2:330 lid 2). -/
  instemmingen : List Wijzigingsonderwerp
  /-- Alle aandeelhouders, ook die zonder stemrecht, stemden in met een statutaire vergaderplaats buiten Nederland (art. 2:226 lid 2). -/
  alleAandeelhoudersStemmenIn : Bool := false
  /-- Derde zin: elke goedkeuring die de statuten voor een statutenwijziging eisen, en of zij er is. -/
  goedkeuringen : List Bool
  bepalingen : List Titel7Statutenbepaling
  /-- Wat de statuten zelf over fusiebesluiten regelen. -/
  eigen : Titel7EigenRegeling
  deriving DecidableEq, Repr

/-- Art. 2:317 lid 3, eerste zin, en lid 4: "op dezelfde wijze als een besluit tot wijziging van de statuten": art. 2:42 en 2:43 voor een vereniging, coöperatie en
onderlinge (art. 2:53a), art. 2:115, 2:120, 2:121 en 2:123 voor een nv, art. 2:225, 2:230, 2:231 en 2:233 voor een bv, en de statuten voor een stichting (art. 2:293). Een eigen
regeling (lid 4) vervangt de inzage van art. 2:123 en 2:233, maar niet de oproepingstermijn van art. 2:115 en 2:225, die voor elk besluit geldt. -/
@[artikel "2:317" 3, artikel "2:317" 4]
def Titel7Besluit.zoalsStatutenwijziging (b : Titel7Besluit) (plafond : Option Titel7Meerderheid) : Bool :=
  let s := b.stemming
  let eis := (b.eigen.meerderheid.or b.algemeneEis).map (·.gehaald plafond s)
  let o := b.ledenoproep; let a := b.oproep
  let voltallig := decide (s.geplaatst ≤ s.vertegenwoordigd)
  let aangenomen := Statutenwijziging.aangenomen { beperking := eis, stemming := s }
  (b.eigen.quorum.getD b.quorum).gehaald b.vorm s && match b.vorm with
  | .vereniging | .cooperatie | .onderlingeWaarborgmaatschappij =>
    b.eigen.voorbereiding.getD ((o.metAfdelingenOfAfgevaardigden.elim [true, false] ([·])).all fun afdelingen => art2_42_voorbereiding o.voorstelVermeld voltallig (s.voor == s.uitgebracht) afdelingen o.afschriftWoordelijk
      o.geschiktePlaats o.inzageTotNaDag o.dagenOproep o.dagenInzageOfKennis) && art2_43_besluit s.voor s.uitgebracht voltallig eis
  | .naamlozeVennootschap => b.eigen.voorbereiding.getD (art2_123_kanBesluiten b.aandeelhoudersoproep s) &&
      Vergaderbesluit.wettig { opgeroepen := a.dagen.map (b.op - ·), vergadering := b.op, machtiging := a.machtiging, notering := a.notering, stemming := s } && aangenomen
  | .beslotenVennootschap => b.eigen.voorbereiding.getD (art2_233_kanBesluiten b.aandeelhoudersoproep b.allenStemmenIn b.adviesMogelijk) &&
      VergaderbesluitBv.wettig { opgeroepen := a.dagen.map (b.op - ·), vergadering := b.op, machtiging := a.machtiging, notering := a.notering, allenStemmenIn := b.allenStemmenIn, adviesMogelijk := b.adviesMogelijk, stemming := s } && aangenomen
  | .stichting => b.eigen.voorbereiding.getD true && eis.getD s.volstrekt
  | .personenvennootschap | .natuurlijkPersoon => false

/-- Art. 2:317 lid 3, vierde zin: eisen de statuten per bepaling een andere meerderheid, dan "is … de grootste daarvan vereist"; sluiten zij wijziging uit, dan "de
stemmen van alle stemgerechtigde leden of aandeelhouders"; "tenzij die bepalingen na de fusie onverminderd zullen gelden". Wie elke meerderheid haalt, haalt de grootste. -/
@[artikel "2:317" 3]
def Titel7Besluit.bijzondereBepalingen (b : Titel7Besluit) (plafond : Option Titel7Meerderheid) : Bool :=
  (b.bepalingen.filter (!·.blijftGelden)).all fun p => match p.meerderheid with
    | some m => m.gehaald plafond b.stemming
    | none => b.vorm == .stichting || decide (0 < b.alleStemmen ∧ b.alleStemmen ≤ b.stemming.voor) || plafond.any (·.gehaald none b.stemming)

/-- Art. 2:317 lid 3, derde zin, en lid 4: elke goedkeuring die het besluit volgens de statuten nodig heeft, en of zij er is. Een eigen regeling voor fusies gaat voor. -/
@[artikel "2:317" 3, artikel "2:317" 4]
def Titel7Besluit.vereisteGoedkeuringen (b : Titel7Besluit) : List Bool := b.eigen.goedkeuring.getD b.goedkeuringen

/-- Art. 2:317 lid 3 en 4: het besluit is op de juiste wijze genomen. Een eigen meerderheid voor fusies vervangt ook de vierde zin. -/
@[artikel "2:317" 3, artikel "2:317" 4, artikel "2:317" 6]
def Titel7Besluit.genomen (b : Titel7Besluit) (plafond : Option Titel7Meerderheid := none) : Bool :=
  b.zoalsStatutenwijziging plafond && (b.eigen.instemming.getD (b.instemmingen.map (·.inOrdeBijTitel7 b.stemming b.alleAandeelhoudersStemmenIn))).all id &&
    b.vereisteGoedkeuringen.all id && (b.eigen.meerderheid.isSome || b.bijzondereBepalingen plafond)

/-- Art. 2:317 lid 1–4: er is een goed besluit: door het juiste orgaan, na de maand, over een voorstel met inhoud, zonder daarvan af te wijken, en op de juiste wijze genomen. -/
@[artikel "2:317" 1, artikel "2:317" 2, artikel "2:317" 3]
def Titel7Besluit.inOrde (b : Titel7Besluit) (aangekondigd : Option Dag) (plafond : Option Titel7Meerderheid := none) : Bool :=
  b.door == titel7Beslisser b.vorm b.magStatutenWijzigen && titel7BesluitKan aangekondigd b.op && !b.voorstel.isEmpty && b.inhoud == b.voorstel && b.genomen plafond

/-- Art. 2:317 lid 5, eerste zin: het besluit van een stichting "behoeft de goedkeuring van de rechtbank, tenzij de statuten het mogelijk maken alle bepalingen
daarvan te wijzigen". -/
@[artikel "2:317" 5]
def titel7RechtbankNodig (vorm : Rechtsvorm) (alleBepalingenWijzigbaar : Bool) : Bool := vorm == .stichting && !alleBepalingenWijzigbaar

/-- Art. 2:317 lid 5, tweede zin: de rechtbank keurt het op verzoek goed, maar niet bij "gegronde redenen … om aan te nemen dat de fusie strijdig is met het belang
van de stichting". -/
@[artikel "2:317" 5]
def titel7RechtbankKeurtGoed (verzocht gegrondeRedenenStrijdMetBelang : Bool) : Bool := verzocht && !gegrondeRedenenStrijdMetBelang

/-- Een verzoek aan de rechtbank om het besluit van een stichting goed te keuren. -/
@[artikel "2:317" 5]
structure Titel7Goedkeuringsverzoek where
  gegrondeRedenenStrijdMetBelang : Bool := false
  /-- De dag waarop de rechtbank besliste; `none`: nog niet. -/
  beslistOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:317 lid 5: de dag waarop de rechtbank het besluit goedkeurde. `none`: er is niets verzocht, nog niet beslist, of het verzoek is afgewezen. -/
@[artikel "2:317" 5]
def titel7GoedgekeurdOp (v : Option Titel7Goedkeuringsverzoek) : Option Dag :=
  v.bind fun v => if titel7RechtbankKeurtGoed true v.gegrondeRedenenStrijdMetBelang then v.beslistOp else none

/-- **Een verzoek is nog geen goedkeuring.** Pas de dag waarop de rechtbank ja zegt, telt. -/
theorem art2_317_lid5_beslissing (d : Dag) : titel7GoedgekeurdOp none = none ∧ titel7GoedgekeurdOp (some {}) = none ∧ titel7GoedgekeurdOp (some { beslistOp := some d }) = some d ∧
    titel7GoedgekeurdOp (some { beslistOp := some d, gegrondeRedenenStrijdMetBelang := true }) = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Een vereniging met 10 leden die allemaal één stem hebben; 9 zijn er, 6 stemmen voor en 3 tegen. Zij riep goed op, en haar statuten eisen niets extra's. De oproeping van aandeelhouders is er voor de voorbeelden met een nv of bv. -/
def titel7Ledenbesluit : Titel7Besluit :=
  { vorm := .vereniging, op := Datum.nr ⟨2026, 10, 2⟩, door := .algemeneVergadering, magStatutenWijzigen := none, voorstel := ["fusie"], inhoud := ["fusie"]
    stemming := { voor := 6, uitgebracht := 9, vertegenwoordigd := 9, geplaatst := 10 }, alleStemmen := 10, algemeneEis := none, quorum := { statutair := none }
    ledenoproep := { voorstelVermeld := true, metAfdelingenOfAfgevaardigden := some false, afschriftWoordelijk := true, geschiktePlaats := true, inzageTotNaDag := true, dagenOproep := 7, dagenInzageOfKennis := 5 }
    oproep := { dagen := some 15, notering := .geen }, aandeelhoudersoproep := {}, instemmingen := [], goedkeuringen := [], bepalingen := [], eigen := {} }

/-- **De vereniging uit het voorbeeld riep precies op tijd op, en één lid ontbrak.** Een dag korter oproepen of ter inzage leggen is te kort, en voor een nv zou 14 dagen te kort zijn. Zijn de negen leden het eens, dan is de vergadering nog niet voltallig en helpt dat
niet tegen een te korte oproeping; met het tiende lid erbij wel. Sluiten de statuten wijziging van een bepaling uit, dan zijn de stemmen van alle tien nodig en genoeg. -/
theorem art2_42_voorbeeldOpDeGrens : let l := titel7Ledenbesluit; let o := l.ledenoproep; let eens (voor er : Nat) : Titel7Besluit := { l with stemming := { l.stemming with voor, uitgebracht := voor, vertegenwoordigd := er } }; let kort (b : Titel7Besluit) : Titel7Besluit := { b with ledenoproep := { o with dagenOproep := o.dagenOproep - 1 } }
    let nv (dagen : Option Nat) : Titel7Besluit := { l with vorm := .naamlozeVennootschap, oproep := { l.oproep with dagen } }; let uitgesloten (b : Titel7Besluit) : Titel7Besluit := { b with bepalingen := [⟨none, false⟩] }
    l.genomen = true ∧ (kort l).genomen = false ∧ { l with ledenoproep := { o with dagenInzageOfKennis := o.dagenInzageOfKennis - 1 } }.genomen = false ∧ (nv l.oproep.dagen).genomen = true ∧ (nv (l.oproep.dagen.map (· - 1))).genomen = false ∧
    (kort (eens 9 l.stemming.vertegenwoordigd)).genomen = false ∧ (kort (eens 10 10)).genomen = true ∧ (uitgesloten (eens 10 10)).genomen = true ∧ (uitgesloten (eens 9 10)).genomen = false := by decide +kernel

/-- **Wie niets over de oproeping opgeeft, heeft niet opgeroepen.** Een vereniging, nv of bv die alleen de stemmen noemt, heeft geen besluit; een stichting heeft geen vergadering die moet worden opgeroepen. Ook een besluit over een leeg
voorstel telt niet. Vergeet een vereniging één ding van haar oproeping te noemen, zoals de zeven dagen of de inzage, dan is zij ook niet goed. -/
theorem art2_317_lid3_nietOpgegeven : let b (v : Rechtsvorm) : Titel7Besluit := { vorm := v, op := Datum.nr ⟨2026, 10, 2⟩, door := .algemeneVergadering, magStatutenWijzigen := none, voorstel := ["fusie"], inhoud := ["fusie"], stemming := titel7Ledenbesluit.stemming, alleStemmen := 10, algemeneEis := none, quorum := { statutair := none }, instemmingen := [], goedkeuringen := [], bepalingen := [], eigen := {} }
    let d := some (Datum.nr ⟨2026, 9, 1⟩); let g (v : Rechtsvorm) (x : Titel7Besluit) : Titel7Besluit := { x with vorm := v, ledenoproep := titel7Ledenbesluit.ledenoproep }; let o := titel7Ledenbesluit.oproep
    [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .naamlozeVennootschap, .beslotenVennootschap].all (fun v => !(b v).genomen) = true ∧ (b .stichting).genomen = true ∧
    (g .vereniging (b .vereniging)).genomen = true ∧
    (let z : Titel7Ledenoproep := { metAfdelingenOfAfgevaardigden := some false };
      [({ z with afschriftWoordelijk := true, geschiktePlaats := true, inzageTotNaDag := true, dagenOproep := 7, dagenInzageOfKennis := 5 } : Titel7Ledenoproep),
      { z with voorstelVermeld := true, geschiktePlaats := true, inzageTotNaDag := true, dagenOproep := 7, dagenInzageOfKennis := 5 }, { z with voorstelVermeld := true, afschriftWoordelijk := true, inzageTotNaDag := true, dagenOproep := 7, dagenInzageOfKennis := 5 },
      { z with voorstelVermeld := true, afschriftWoordelijk := true, geschiktePlaats := true, dagenOproep := 7, dagenInzageOfKennis := 5 }, { z with voorstelVermeld := true, afschriftWoordelijk := true, geschiktePlaats := true, inzageTotNaDag := true, dagenInzageOfKennis := 5 },
      { z with voorstelVermeld := true, afschriftWoordelijk := true, geschiktePlaats := true, inzageTotNaDag := true, dagenOproep := 7 }]).all (fun o => !{ b .vereniging with ledenoproep := o }.genomen) = true ∧
    [Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap].all (fun v => !{ b v with oproep := o }.genomen && !{ b v with aandeelhoudersoproep := {} }.genomen && { b v with oproep := o, aandeelhoudersoproep := {} }.genomen) = true ∧
    titel7Ledenbesluit.inOrde d = true ∧ { titel7Ledenbesluit with voorstel := [], inhoud := [] }.inOrde d = false := by decide +kernel

/-- **Wie niet zegt of de vereniging afdelingen heeft, moet het voorstel veertien dagen vooraf bekendmaken én ter inzage leggen.** Voor afdelingen en afgevaardigden geldt veertien dagen en geen inzage, voor gewone leden vijf dagen inzage (art. 2:42 lid 2).
Is het onbekend, dan moet de oproeping in beide gevallen goed zijn. Is iedereen er en is het besluit unaniem, dan maakt het niet uit. -/
theorem art2_42_lid2_afdelingen : let l := titel7Ledenbesluit; let vol : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 10 }
    let b (afdelingen : Option Bool) (dagen : Nat) (inzage : Bool) : Titel7Besluit := { l with ledenoproep := { l.ledenoproep with metAfdelingenOfAfgevaardigden := afdelingen, dagenInzageOfKennis := dagen, afschriftWoordelijk := inzage } }
    (b (some false) 5 true).genomen = true ∧ (b none 5 true).genomen = false ∧ (b none 13 true).genomen = false ∧ (b none 14 true).genomen = true ∧ (b none 14 false).genomen = false ∧
    (b (some true) 14 false).genomen = true ∧ (b (some true) 13 true).genomen = false ∧ { b none 5 true with stemming := vol }.genomen = true := by decide +kernel

/-- **Een vereniging heeft twee derde nodig, een bv of nv meer dan de helft.** De statuten van een vereniging kunnen meer of minder eisen (art. 2:43 lid 1), die van een nv of bv alleen meer. Is het
voorstel van een vereniging of nv niet goed ter inzage gelegd, dan telt alleen een voltallige vergadering die het unaniem eens is. Bij een bv helpt dat niet: daar moeten alle vergadergerechtigden instemmen en
moeten bestuurders en commissarissen kunnen adviseren (art. 2:224 lid 2). Een vennootschap onder firma kan dit besluit niet nemen. -/
theorem art2_317_lid3_perRechtsvorm : let l := titel7Ledenbesluit; let s (voor uit : Nat) : Stemming := { voor, uitgebracht := uit, vertegenwoordigd := 9, geplaatst := 10 }
    let nv : Titel7Besluit := { l with vorm := .naamlozeVennootschap, stemming := s 5 9 }; let bv : Titel7Besluit := { nv with vorm := .beslotenVennootschap }
    let st : Titel7Besluit := { nv with vorm := .stichting }; let vol : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 10 }
    l.genomen = true ∧ { l with stemming := s 5 9 }.genomen = false ∧ { l with vorm := .cooperatie }.genomen = true ∧ { l with vorm := .onderlingeWaarborgmaatschappij }.genomen = true ∧
    nv.genomen = true ∧ bv.genomen = true ∧ st.genomen = true ∧ { nv with stemming := s 4 8 }.genomen = false ∧ { bv with stemming := s 4 8 }.genomen = false ∧ { st with stemming := s 4 8 }.genomen = false ∧
    { l with vorm := .personenvennootschap }.genomen = false ∧ { l with vorm := .natuurlijkPersoon }.genomen = false ∧
    { nv with algemeneEis := some ⟨2, 3, false⟩ }.genomen = false ∧ { bv with algemeneEis := some ⟨2, 3, false⟩ }.genomen = false ∧ { st with algemeneEis := some ⟨2, 3, false⟩ }.genomen = false ∧
    { l with algemeneEis := some ⟨3, 4, false⟩ }.genomen = false ∧ { l with algemeneEis := some ⟨1, 2, false⟩, stemming := s 5 9 }.genomen = true ∧ { l with algemeneEis := some ⟨2, 3, false⟩ }.genomen = true ∧
    { l with ledenoproep := { l.ledenoproep with dagenOproep := 6 } }.genomen = false ∧ { l with ledenoproep := { l.ledenoproep with dagenInzageOfKennis := 4 } }.genomen = false ∧
    { l with ledenoproep := { l.ledenoproep with voorstelVermeld := false } }.genomen = false ∧ { l with ledenoproep := { l.ledenoproep with afschriftWoordelijk := false } }.genomen = false ∧
    { l with ledenoproep := { l.ledenoproep with geschiktePlaats := false } }.genomen = false ∧ { l with ledenoproep := { l.ledenoproep with inzageTotNaDag := false } }.genomen = false ∧
    { l with ledenoproep := { l.ledenoproep with metAfdelingenOfAfgevaardigden := some true } }.genomen = false ∧ { l with ledenoproep := { l.ledenoproep with dagenOproep := 6 }, stemming := vol }.genomen = true ∧
    { l with ledenoproep := { l.ledenoproep with dagenOproep := 6 }, stemming := { vol with voor := 9 } }.genomen = false ∧ { l with ledenoproep := { l.ledenoproep with dagenOproep := 6 }, stemming := { vol with vertegenwoordigd := 9, voor := 9, uitgebracht := 9 } }.genomen = false ∧
    { nv with aandeelhoudersoproep := { tegelijkNeergelegd := false } }.genomen = false ∧ { nv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, stemming := vol }.genomen = true ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, stemming := vol }.genomen = false ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, allenStemmenIn := true, adviesMogelijk := true }.genomen = true ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, adviesMogelijk := true }.genomen = false ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, allenStemmenIn := true }.genomen = false := by decide +kernel

/-- **Komen er te weinig mensen, dan is er geen besluit als de statuten een quorum eisen.** Moet de helft van de 100 leden er zijn en zijn er 10, dan helpt het niet dat zij het eens zijn. Een nv of bv kan een
tweede vergadering houden waarvoor het quorum niet geldt, als de oproeping dat zegt en de statuten het niet verbieden; een vereniging alleen als haar statuten dat toestaan. Een eigen quorum voor fusies gaat voor. -/
theorem art2_317_lid3_quorum : let s : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 100 }; let q : Titel7Quorum := { statutair := some 50 }
    let g (v : Rechtsvorm) (q : Titel7Quorum) := { titel7Ledenbesluit with vorm := v, stemming := s, quorum := q }.genomen; let tweede : Titel7Quorum := { q with tweedeVergadering := true, oproepingMeldtDat := true }
    g .vereniging { statutair := none } = true ∧ [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .stichting, .naamlozeVennootschap, .beslotenVennootschap].all (fun v => !g v q && g v { statutair := some 10 }) = true ∧
    g .vereniging { statutair := some 11 } = false ∧ g .naamlozeVennootschap tweede = true ∧ g .beslotenVennootschap tweede = true ∧ g .beslotenVennootschap { tweede with oproepingMeldtDat := false } = false ∧
    g .beslotenVennootschap { tweede with statutenOverTweede := some false } = false ∧ g .vereniging tweede = false ∧ g .stichting tweede = false ∧ g .vereniging { tweede with statutenOverTweede := some true } = true ∧
    { titel7Ledenbesluit with stemming := s, quorum := q, eigen := { quorum := some { statutair := none } } }.genomen = true ∧ { titel7Ledenbesluit with stemming := s, eigen := { quorum := some q } }.genomen = false := by decide +kernel

/-- **Een nv roept vijftien dagen vooraf op, een bv acht, en met een beursnotering is het 42.** Was het korter, dan helpt bij een nv alleen een unanieme en voltallige vergadering (art. 2:115 lid 1), en bij een
bv alleen de instemming van alle vergadergerechtigden na advies (art. 2:225). De rechter kan een kortere termijn geven. -/
theorem art2_317_lid3_oproep : let vol : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 10 }
    let b (v : Rechtsvorm) (o : Titel7Aandeelhoudersoproep) : Titel7Besluit := { titel7Ledenbesluit with vorm := v, oproep := o }; let nv := b .naamlozeVennootschap; let bv := b .beslotenVennootschap
    (nv { dagen := some 15, notering := .geen }).genomen = true ∧ (nv { dagen := some 14, notering := .geen }).genomen = false ∧ (nv { dagen := none, notering := .geen }).genomen = false ∧ { nv { dagen := some 14, notering := .geen } with stemming := vol }.genomen = true ∧
    (bv { dagen := some 8, notering := .geen }).genomen = true ∧ (bv { dagen := some 7, notering := .geen }).genomen = false ∧ (bv { dagen := none, notering := .geen }).genomen = false ∧ { bv { dagen := some 7, notering := .geen } with stemming := vol }.genomen = false ∧
    { bv { dagen := some 7, notering := .geen } with allenStemmenIn := true, adviesMogelijk := true }.genomen = true ∧ { bv { dagen := some 7, notering := .geen } with allenStemmenIn := true }.genomen = false ∧
    (nv { dagen := some 42, notering := .gereglementeerdeMarkt }).genomen = true ∧ (nv { dagen := some 41, notering := .gereglementeerdeMarkt }).genomen = false ∧ (bv { dagen := some 41, notering := .gereglementeerdeMarkt }).genomen = false ∧
    (nv { dagen := some 5, notering := .geen, machtiging := some { termijn := 5 } }).genomen = true ∧ (bv { dagen := some 4, notering := .geen, machtiging := some { termijn := 5 } }).genomen = false := by decide +kernel

/-- **Bij een stichting bepalen de statuten wat genoeg is**, ook als dat minder is dan de helft van de stemmen. Zwijgen zij, dan is meer dan de helft nodig. Bij een bv kunnen de statuten niet lager gaan. -/
theorem art2_317_lid3_stichting : let b (v : Rechtsvorm) (eis : Option Titel7Meerderheid) : Titel7Besluit := { titel7Ledenbesluit with vorm := v, stemming := { voor := 4, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 10 }, algemeneEis := eis }
    (b .stichting (some ⟨2, 5, false⟩)).genomen = true ∧ (b .stichting (some ⟨2, 5, true⟩)).genomen = false ∧ (b .stichting none).genomen = false ∧ (b .beslotenVennootschap (some ⟨2, 5, false⟩)).genomen = false := by decide +kernel

/-- **Beschermen de statuten één artikel met drie vierden en een ander met vier vijfden, dan is voor de fusie vier vijfden nodig.** Sluiten zij wijziging van een
artikel uit, dan moeten alle leden voor stemmen, ook wie er niet is; bij een gewone statutenwijziging is een unanieme voltallige vergadering genoeg. Blijft
het artikel na de fusie gelden, dan telt het niet. In een vereniging met één lid is zijn stem genoeg. -/
theorem art2_317_lid3_grootste : let l := titel7Ledenbesluit; let v (voor : Nat) : Stemming := { voor, uitgebracht := 20, vertegenwoordigd := 9, geplaatst := 10 }
    let b (voor : Nat) (ps : List Titel7Statutenbepaling) : Titel7Besluit := { l with stemming := v voor, alleStemmen := 20, bepalingen := ps }
    (b 15 [⟨some ⟨3, 4, false⟩, false⟩]).genomen = true ∧ (b 14 [⟨some ⟨3, 4, false⟩, false⟩]).genomen = false ∧ (b 15 [⟨some ⟨3, 4, false⟩, false⟩, ⟨some ⟨4, 5, false⟩, false⟩]).genomen = false ∧
    (b 16 [⟨some ⟨3, 4, false⟩, false⟩, ⟨some ⟨4, 5, false⟩, false⟩]).genomen = true ∧ (b 15 [⟨some ⟨3, 4, false⟩, false⟩, ⟨some ⟨4, 5, false⟩, true⟩]).genomen = true ∧
    (b 20 [⟨none, false⟩]).genomen = true ∧ (b 19 [⟨none, false⟩]).genomen = false ∧ { b 20 [⟨none, false⟩] with alleStemmen := 21 }.genomen = false ∧ (b 14 [⟨none, true⟩]).genomen = true ∧
    { b 20 [⟨none, false⟩] with vorm := .stichting, alleStemmen := 21 }.genomen = true ∧ { b 15 [⟨some ⟨4, 5, false⟩, false⟩] with vorm := .stichting }.genomen = false ∧
    { b 20 [⟨none, false⟩] with alleStemmen := 0 }.genomen = false ∧ { b 1 [⟨none, false⟩] with alleStemmen := 1, stemming := { voor := 1, uitgebracht := 1, vertegenwoordigd := 1, geplaatst := 1 } }.genomen = true ∧
    { b 20 [⟨none, false⟩] with alleStemmen := 21, stemming := { voor := 20, uitgebracht := 20, vertegenwoordigd := 10, geplaatst := 10 } }.genomen = false ∧
    art2_43_besluit 20 20 true none .uitgesloten = true := by decide +kernel

/-- **Wat de statuten of de wet bij een statutenwijziging aan instemming en goedkeuring vragen, geldt ook bij een fusie.** Zegt de wet dat alle houders van
stemrechtloze aandelen moeten instemmen en doet een van hen dat niet, dan is er geen besluit; hetzelfde geldt als de federatie moet goedkeuren en nee zegt. -/
theorem art2_317_lid3_goedkeuring : let l := titel7Ledenbesluit; let bv : Titel7Besluit := { l with vorm := .beslotenVennootschap }
    { bv with instemmingen := [.andereInstemming true] }.genomen = true ∧ { bv with instemmingen := [.andereInstemming true, .andereInstemming false] }.genomen = false ∧
    { bv with instemmingen := [.stemrecht] }.genomen = false ∧ { l with goedkeuringen := [true] }.genomen = true ∧ { l with goedkeuringen := [true, false] }.genomen = false := by decide +kernel

/-- **Een certificaathouder met vergaderrecht kan de fusie niet tegenhouden, een aandeelhouder die moet instemmen wel.** Wie met een statutenwijziging zijn vergaderrecht kwijtraakt, moet daar zelf mee instemmen (art. 2:227
lid 4), en met een vergaderplaats buiten Nederland moet elke vergadergerechtigde instemmen (art. 2:226 lid 2), maar art. 2:317 lid 3 noemt alleen aandeelhouders. Zijn die het allemaal eens, ook die zonder stem, dan helpt een nee van een
certificaathouder niet. -/
theorem art2_317_lid3_alleenAandeelhouders (i v : Bool) : let b (o : Wijzigingsonderwerp) : Titel7Besluit := { titel7Ledenbesluit with vorm := .beslotenVennootschap, instemmingen := [o] }
    let vol : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 10 }; let buiten := Wijzigingsonderwerp.plaatsBuitenNederland false; let eens : Titel7Besluit := { b buiten with stemming := vol, alleAandeelhoudersStemmenIn := true }
    (b (.vergaderrecht i v)).genomen = true ∧ (Wijzigingsonderwerp.vergaderrecht false false).inOrde (b (.vergaderrecht i v)).stemming = false ∧
    (b (.andereInstemming false)).genomen = false ∧ (b buiten).genomen = false ∧
    eens.genomen = true ∧ buiten.inOrde vol = false ∧ { eens with alleAandeelhoudersStemmenIn := false }.genomen = false ∧ { eens with stemming := { vol with voor := 9 } }.genomen = false := by cases i <;> cases v <;> decide +kernel

/-- **Regelen de statuten de fusie zelf, dan gaat dat voor, maar alleen voor dat punt.** Een eigen gewone meerderheid vervangt de twee derden en de strengere eisen
per artikel; een goedkeuring die zij voor statutenwijziging eisen, blijft dan nodig. Een nv kan niet onder de volstrekte meerderheid. -/
theorem art2_317_lid4_eigenRegeling : let l := titel7Ledenbesluit; let s (voor : Nat) : Stemming := { voor, uitgebracht := 9, vertegenwoordigd := 9, geplaatst := 10 }
    let e : Titel7Besluit := { l with stemming := s 5, algemeneEis := some ⟨4, 5, false⟩, bepalingen := [⟨none, false⟩], eigen := { meerderheid := some ⟨1, 2, false⟩ } }
    e.genomen = true ∧ { e with eigen := {} }.genomen = false ∧ { e with stemming := s 4 }.genomen = false ∧ { e with goedkeuringen := [false] }.genomen = false ∧
    { e with goedkeuringen := [false], eigen := { e.eigen with goedkeuring := some [] } }.genomen = true ∧ { e with eigen := { e.eigen with goedkeuring := some [false] } }.genomen = false ∧
    { l with vorm := .beslotenVennootschap, instemmingen := [.andereInstemming false], eigen := { instemming := some [true] } }.genomen = true ∧
    { l with eigen := { instemming := some [false] } }.genomen = false ∧
    { l with ledenoproep := { l.ledenoproep with dagenOproep := 6 }, eigen := { voorbereiding := some true } }.genomen = true ∧ { l with eigen := { voorbereiding := some false } }.genomen = false ∧
    { l with vorm := .naamlozeVennootschap, eigen := { voorbereiding := some false } }.genomen = false ∧ { l with vorm := .beslotenVennootschap, eigen := { voorbereiding := some false } }.genomen = false ∧
    { l with vorm := .stichting, eigen := { voorbereiding := some false } }.genomen = false ∧
    { l with vorm := .naamlozeVennootschap, stemming := s 4, eigen := { meerderheid := some ⟨1, 3, false⟩ } }.genomen = false := by decide +kernel

/-- **Met een eigen regeling voor fusies kan een nv of bv niet onder de oproepingstermijn uit.** Die geldt voor elke vergadering. Roept een nv 14 dagen vooraf op of een bv 7, dan is er geen besluit, ook al zijn de statutaire regels gevolgd. De
inzage van het voorstel geldt alleen via art. 2:317 lid 3, en kan dus wel vervallen. Een vereniging mag ook korter oproepen als haar statuten dat voor een fusie regelen. -/
theorem art2_317_lid4_oproepingstermijn : let b (v : Rechtsvorm) (dagen : Option Nat) : Titel7Besluit := { titel7Ledenbesluit with vorm := v, oproep := { dagen, notering := .geen }, aandeelhoudersoproep := titel7GeenInzage, eigen := { voorbereiding := some true } }
    let nv := b .naamlozeVennootschap; let bv := b .beslotenVennootschap
    (nv (some 15)).genomen = true ∧ (nv (some 14)).genomen = false ∧ (nv none).genomen = false ∧ (bv (some 8)).genomen = true ∧ (bv (some 7)).genomen = false ∧ (bv none).genomen = false ∧
    { nv (some 15) with eigen := {} }.genomen = false ∧ { bv (some 8) with eigen := {} }.genomen = false ∧
    { b .vereniging none with ledenoproep := {} }.genomen = true ∧ { b .vereniging none with ledenoproep := {}, eigen := {} }.genomen = false := by decide +kernel

/-- **Een beleggingsfonds kan zijn fusie niet achter vier vijfden van de stemmen verschansen**: drie vierden is genoeg, ook als de statuten alle stemmen eisen.
Eisen zij minder, dan telt dat. Het deel geldt van de uitgebrachte stemmen. -/
theorem art2_317_lid6_beleggingsfonds : let v (voor : Nat) : Stemming := { voor, uitgebracht := 20, vertegenwoordigd := 9, geplaatst := 10 }; let p := some (Titel7Meerderheid.mk 3 4 false)
    let b (voor : Nat) (ps : List Titel7Statutenbepaling) : Titel7Besluit := { titel7Ledenbesluit with vorm := .naamlozeVennootschap, stemming := v voor, alleStemmen := 30, bepalingen := ps }
    (b 15 [⟨some ⟨4, 5, false⟩, false⟩]).genomen = false ∧ (b 15 [⟨some ⟨4, 5, false⟩, false⟩]).genomen p = true ∧ (b 14 [⟨some ⟨4, 5, false⟩, false⟩]).genomen p = false ∧
    (b 15 [⟨none, false⟩]).genomen p = true ∧ (b 14 [⟨none, false⟩]).genomen p = false ∧ (b 14 [⟨some ⟨2, 3, false⟩, false⟩]).genomen p = true ∧
    { b 15 [] with algemeneEis := some ⟨4, 5, false⟩ }.genomen p = true ∧ { b 15 [] with algemeneEis := some ⟨4, 5, false⟩ }.genomen = false ∧
    (Titel7Meerderheid.mk 0 1 false).gehaald none { voor := 0, uitgebracht := 0 } = false := by decide +kernel

/-- **Het besluit mag niets aan het voorstel veranderen en niet te vroeg komen.** In een vereniging kan het bestuur het niet nemen. In een stichting doet dat wie de
statuten mag wijzigen, en het bestuur alleen als niemand dat mag. -/
theorem art2_317_lid1_2_besluit : let d := some (Datum.nr ⟨2026, 9, 1⟩); let l := titel7Ledenbesluit
    let st : Titel7Besluit := { l with vorm := .stichting, door := .bestuur }
    l.inOrde d = true ∧ { l with op := Datum.nr ⟨2026, 10, 1⟩ }.inOrde d = false ∧ l.inOrde none = false ∧ { l with voorstel := ["artikel 1"], inhoud := ["artikel 2"] }.inOrde d = false ∧
    { l with stemming := { l.stemming with voor := 5 } }.inOrde d = false ∧
    { l with door := .bestuur }.inOrde d = false ∧ st.inOrde d = true ∧ { st with magStatutenWijzigen := some .ander }.inOrde d = false ∧
    { st with magStatutenWijzigen := some .ander, door := .ander }.inOrde d = true ∧ { st with door := .algemeneVergadering }.inOrde d = false ∧
    { l with bepalingen := [⟨none, false⟩] }.inOrde d = false ∧ { l with bepalingen := [⟨none, false⟩] }.inOrde d (some ⟨2, 3, false⟩) = true := by decide +kernel

/-- **Een stichting die haar doel niet mag wijzigen, moet voor een fusie naar de rechter.** Die houdt haar tegen als de fusie tegen haar belang is. Een vereniging
hoeft nooit. -/
theorem art2_317_lid5_rechter (b : Bool) : titel7RechtbankNodig .stichting false = true ∧ titel7RechtbankNodig .stichting true = false ∧ titel7RechtbankNodig .vereniging b = false ∧
    titel7RechtbankKeurtGoed true false = true ∧ titel7RechtbankKeurtGoed true true = false ∧ titel7RechtbankKeurtGoed false b = false := by cases b <;> decide

/-! ## De akte (art. 2:316 lid 4 en 2:318) -/

/-- Art. 2:316 lid 4: "Indien tijdig verzet is gedaan", de dag vanaf wanneer alle verzet is ingetrokken of uitvoerbaar is opgeheven: de laatste telt. Dag 0: er is
geen tijdig verzet. `none`: er loopt er nog een. Hebben nog niet alle partijen aangekondigd (`aangekondigd` is `none`), dan is elk verzet tijdig. -/
@[artikel "2:316" 4]
def titel7VerzetVoorbij (aangekondigd : Option Dag) (verzetten : List Titel7Verzet) (maanden : Nat := 1) : Option Dag :=
  ((verzetten.filter (·.tijdig aangekondigd maanden)).map (·.stand.vrijOp)).foldr (fun v m => v.bind fun v => m.map (max v)) (some 0)

/-- Art. 2:318 lid 1, tweede zin: de laatste dag voor de akte: "binnen zes maanden na de aankondiging … of, indien dit als gevolg van gedaan verzet niet mag, binnen
een maand na intrekking of nadat de opheffing van het verzet uitvoerbaar is geworden". Zes maanden schuiven niet door bij een weekend (art. 4 Algemene termijnenwet). -/
@[artikel "2:318" 1]
def titel7AkteUiterlijk (aangekondigd : Dag) (verzetten : List Titel7Verzet) (maanden : Nat := 1) : Option Dag :=
  (titel7VerzetVoorbij (some aangekondigd) verzetten maanden).bind fun voorbij => (AlgemeneTermijnenwet.einddag aangekondigd (.maanden 6)).bind fun zes =>
    if zes < voorbij then AlgemeneTermijnenwet.einddag voorbij (.maanden 1) else some zes

/-- Art. 2:316 lid 4 en 2:318 lid 1, tweede zin: de akte mag op dag `op` worden verleden: "na de aankondiging", als tijdig verzet voorbij is, en niet te laat. `maanden`: de verzettermijn. Dat er eerst een besluit moet zijn, staat in `Titel7Besluit.inOrde`. -/
@[artikel "2:316" 4, artikel "2:318" 1]
def titel7AkteMag (aangekondigd : Option Dag) (verzetten : List Titel7Verzet) (op : Dag) (maanden : Nat := 1) : Bool :=
  aangekondigd.any fun a => decide (a ≤ op) && (titel7VerzetVoorbij (some a) verzetten maanden).any (· ≤ op) && (titel7AkteUiterlijk a verzetten maanden).any (op ≤ ·)

/-- Art. 2:318 lid 1, eerste zin: de fusie "wordt van kracht met ingang van de dag na die waarop de akte is verleden". -/
@[artikel "2:318" 1]
def titel7VanKracht (akteOp : Dag) : Dag := akteOp + 1

/-- **Na de aankondiging van 1 september 2026 kan de akte tot en met 1 maart 2027.** Loopt er nog verzet, dan kan zij niet. Wordt dat op 10 maart ingetrokken, dan
kan zij vanaf die dag tot en met 12 april (10 april is een zaterdag). Zonder verzet is er geen dag om op te wachten (dag 0). Verzet dat eerder is ingetrokken, geeft geen extra tijd, en te laat verzet houdt niets tegen. -/
theorem art2_318_lid1_zesMaanden : let a := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2027, 3, 1⟩; let v (s : Titel7Verzetstand) : Titel7Verzet := { ingediend := a + 10, stand := s }
    let tien := Datum.nr ⟨2027, 3, 10⟩
    titel7AkteMag (some a) [] eind = true ∧ titel7AkteMag (some a) [] (eind + 1) = false ∧ titel7AkteMag none [] eind = false ∧ titel7AkteMag (some a) [v .loopt] eind = false ∧ titel7VerzetVoorbij (some a) [] = some 0 ∧
    titel7AkteMag (some a) [v (.ingetrokken tien)] (tien - 1) = false ∧ titel7AkteMag (some a) [v (.ingetrokken tien)] tien = true ∧
    titel7AkteMag (some a) [v (.ingetrokken tien)] (Datum.nr ⟨2027, 4, 12⟩) = true ∧ titel7AkteMag (some a) [v (.ingetrokken tien)] (Datum.nr ⟨2027, 4, 13⟩) = false ∧
    titel7AkteMag (some a) [v (.opgeheven tien)] tien = true ∧ titel7AkteMag (some a) [v (.ingetrokken tien), v .loopt] tien = false ∧ titel7AkteMag (some a) [v .loopt, v (.ingetrokken tien)] tien = false ∧
    titel7AkteMag (some a) [v (.ingetrokken (a + 40)), v (.opgeheven tien)] (tien - 1) = false ∧
    titel7AkteMag (some a) [v (.ingetrokken eind)] eind = true ∧ titel7AkteMag (some a) [v (.ingetrokken eind)] (eind + 1) = false ∧
    titel7AkteMag (some a) [{ v .loopt with ingediend := a + 40 }] eind = true ∧ titel7VerzetVoorbij (some a) [{ v .loopt with ingediend := a + 40 }] 3 = none ∧
    titel7AkteUiterlijk (Datum.nr ⟨2027, 8, 31⟩) [] = some (Datum.nr ⟨2028, 2, 29⟩) ∧ titel7VanKracht (Datum.nr ⟨2026, 12, 31⟩) = Datum.nr ⟨2027, 1, 1⟩ := by decide +kernel

/-- **Over de grens houdt ook verzet uit de derde maand de akte tegen.** Bij een gewone fusie is dat verzet te laat; bij drie maanden (art. 2:333ha) moet het eerst van tafel. Een akte van voor de
aankondiging kan nooit. -/
theorem art2_318_lid1_maandenEnOndergrens : let a := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2027, 3, 1⟩; let v (s : Titel7Verzetstand) : List Titel7Verzet := [{ ingediend := Datum.nr ⟨2026, 11, 20⟩, stand := s }]
    titel7AkteMag (some a) (v .loopt) eind = true ∧ titel7AkteMag (some a) (v .loopt) eind 3 = false ∧ titel7AkteMag (some a) (v (.ingetrokken (eind + 9))) (eind + 9) = false ∧
    titel7AkteMag (some a) (v (.ingetrokken (eind + 9))) (eind + 9) 3 = true ∧ titel7AkteUiterlijk a (v (.ingetrokken (eind + 9))) 3 = some (Datum.nr ⟨2027, 4, 12⟩) ∧
    titel7AkteMag (some a) [] (a - 1) = false ∧ titel7AkteMag (some a) [] a = true := by decide +kernel

/-- De verklaring van de notaris bij de akte. -/
@[artikel "2:318" 2]
structure Titel7Notarisverklaring where
  aanDeVoetVanDeAkte : Bool := false
  /-- "dat hem is gebleken dat de vormvoorschriften in acht zijn genomen voor alle besluiten" die de wet en de statuten eisen. -/
  vormvoorschriftenBesluiten : Bool := false
  /-- "en dat voor het overige de … gegeven voorschriften zijn nageleefd". -/
  overigeVoorschriften : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:318 lid 2: de verklaring staat aan de voet van de akte en bevat beide delen. -/
@[artikel "2:318" 2]
def Titel7Notarisverklaring.volledig (v : Titel7Notarisverklaring) : Bool := v.aanDeVoetVanDeAkte && v.vormvoorschriftenBesluiten && v.overigeVoorschriften

/-- De inschrijving van de fusie in het handelsregister. -/
@[artikel "2:318" 3]
structure Titel7Inschrijving where
  /-- De rechtspersoon die de fusie liet inschrijven. -/
  door : Nat
  /-- `none`: nog niet ingeschreven. -/
  op : Option Dag
  afschriftAkte : Bool := false
  metVerklaring : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:318 lid 3: "De verkrijgende rechtspersoon" liet de fusie "binnen acht dagen na het verlijden" in het handelsregister inschrijven, en "Daarbij" is een afschrift van de akte met de
verklaring van de notaris neergelegd. -/
@[artikel "2:318" 3]
def titel7Ingeschreven (verkrijger : Nat) (akteOp : Dag) (i : Titel7Inschrijving) : Bool :=
  i.door == verkrijger && binnenTermijn akteOp (.dagen 8) i.op && i.afschriftAkte && i.metVerklaring

/-- Een ander openbaar register dan het handelsregister. -/
@[artikel "2:318" 4]
structure Titel7Register where
  overgangInschrijfbaar : Bool
  fusieInschrijfbaar : Bool
  deriving DecidableEq, Repr

/-- Wat er na de fusie bij een ander register moet gebeuren. -/
@[artikel "2:318" 4]
structure Titel7Registerplicht where
  /-- Wie het moet doen. -/
  door : Nat
  /-- "opgave van de fusie aan de beheerders". -/
  opgave : Bool
  /-- "de voor de inschrijving van de fusie vereiste stukken aan te bieden" aan de bewaarder. -/
  stukkenAanbieden : Bool
  uiterlijk : Option Dag
  deriving DecidableEq, Repr

/-- Art. 2:318 lid 4: wat "De verkrijgende rechtspersoon … binnen een maand" moet: opgave aan elk ander register "waarin overgang van rechten of de fusie kan worden ingeschreven", en bij een
registergoed (art. 3:10) de stukken aanbieden aan de bewaarder. -/
@[artikel "2:318" 4]
def titel7AndereRegisters (verkrijger : Nat) (r : Titel7Register) (overgegaan : List Goed) (akteOp : Dag) : Titel7Registerplicht :=
  { door := verkrijger, opgave := r.overgangInschrijfbaar || r.fusieInschrijfbaar, stukkenAanbieden := overgegaan.any (·.registergoed)
    uiterlijk := AlgemeneTermijnenwet.einddag (titel7VanKracht akteOp) (.maanden 1) }

/-- **De verkrijger van een bedrijfspand meldt de fusie op tijd bij het handelsregister en het Kadaster.** Na een akte van 1 september 2026 kan de inschrijving tot en
met 9 september, met een afschrift; het pand moet voor 3 oktober worden aangeboden, dat is uiterlijk op 2 oktober. Zonder registergoed hoeft dat laatste niet. Het is de taak van de
verkrijger; dat een ander inschrijft, is niet genoeg. -/
theorem art2_318_lid3_4_registers : let d := Datum.nr ⟨2026, 9, 1⟩; let pand := Goed.zaak { gebouwOfWerk := true, duurzaamRechtstreeksVerenigd := true } false; let i : Titel7Inschrijving := { door := 1, op := some (Datum.nr ⟨2026, 9, 9⟩), afschriftAkte := true, metVerklaring := true }
    titel7Ingeschreven 1 d i = true ∧ titel7Ingeschreven 1 d { i with op := some (Datum.nr ⟨2026, 9, 10⟩) } = false ∧ titel7Ingeschreven 1 d { i with op := none } = false ∧
    titel7Ingeschreven 1 d { i with afschriftAkte := false } = false ∧ titel7Ingeschreven 1 d { i with metVerklaring := false } = false ∧ titel7Ingeschreven 1 d { i with door := 2 } = false ∧
    titel7AndereRegisters 1 ⟨true, false⟩ [.vordering .opNaam, pand] d = ⟨1, true, true, some (Datum.nr ⟨2026, 10, 2⟩)⟩ ∧
    (titel7AndereRegisters 1 ⟨false, true⟩ [.vordering .opNaam] d).opgave = true ∧ (titel7AndereRegisters 1 ⟨false, false⟩ [.vordering .opNaam] d).opgave = false ∧
    (titel7AndereRegisters 1 ⟨false, false⟩ [.vordering .opNaam, .zaak {} false] d).stukkenAanbieden = false ∧ (titel7AndereRegisters 1 ⟨false, false⟩ [.zaak {} true] d).stukkenAanbieden = true := by decide +kernel

/-! ## Gevolgen voor cijfers en contracten (art. 2:321 lid 3 en 4 en 2:322) -/

/-- Art. 2:321 lid 3: activa en passiva waarvan de waarde in de eerste verantwoording van de verkrijger verschilt van die in de laatste van de verdwijnende
rechtspersoon, moeten worden toegelicht. Per post: naam, laatste waarde en eerste waarde. -/
@[artikel "2:321" 3]
def titel7ToeTeLichtenVerschillen (posten : List (String × Int × Int)) : List String := (posten.filter fun (_, laatste, eerste) => laatste != eerste).map (·.1)

/-- Een wettelijke reserve die een verdwijnende rechtspersoon moest aanhouden. -/
@[artikel "2:321" 4]
structure Titel7WettelijkeReserve where
  /-- Waarvoor zij is, bijvoorbeeld voor herwaardering. -/
  soort : String
  bedrag : Nat
  /-- "de wettelijke grond voor het aanhouden daarvan is vervallen". -/
  grondVervallen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:321 lid 4: de wettelijke reserves die de verkrijger moet vormen, per soort: "op de zelfde wijze als waarop de verdwijnende rechtspersonen wettelijke reserves moesten aanhouden", tenzij de
grond is vervallen. -/
@[artikel "2:321" 4]
def titel7WettelijkeReserves (reserves : List Titel7WettelijkeReserve) : List (String × Nat) :=
  let blijft := reserves.filter (!·.grondVervallen)
  (blijft.map (·.soort)).eraseDups.map fun s => (s, ((blijft.filter (·.soort == s)).map (·.bedrag)).sum)

/-- Art. 2:321 lid 4: de verkrijger vormde van elke soort genoeg. Te veel in de ene reserve maakt te weinig in de andere niet goed. -/
@[artikel "2:321" 4]
def titel7ReservesGevormd (reserves : List Titel7WettelijkeReserve) (gevormd : List (String × Nat)) : Bool :=
  (titel7WettelijkeReserves reserves).all fun (s, bedrag) => (gevormd.lookup s).any (bedrag ≤ ·)

/-- **Een hogere én een lagere waarde vragen uitleg, een gelijke niet. Een reserve verdwijnt niet door de fusie**, maar wel als haar grond wegvalt. Reserves van dezelfde soort tellen op, en elke soort
moet apart terugkomen: 50 op één hoop is niet hetzelfde als 40 voor herwaardering en 10 voor ontwikkeling. -/
theorem art2_321_lid3_4_cijfers : let rs : List Titel7WettelijkeReserve := [⟨"herwaardering", 30, false⟩, ⟨"deelnemingen", 25, true⟩, ⟨"ontwikkeling", 10, false⟩, ⟨"herwaardering", 10, false⟩]
    titel7ToeTeLichtenVerschillen [("pand", 100, 120), ("voorraad", 50, 50), ("machines", 30, 20)] = ["pand", "machines"] ∧
    titel7WettelijkeReserves rs = [("herwaardering", 40), ("ontwikkeling", 10)] ∧ titel7ReservesGevormd rs [("herwaardering", 40), ("ontwikkeling", 10)] = true ∧
    titel7ReservesGevormd rs [("herwaardering", 50)] = false ∧ titel7ReservesGevormd rs [("herwaardering", 41), ("ontwikkeling", 9)] = false := by decide +kernel

/-- Een overeenkomst van een partij bij de fusie, en een vordering om haar te wijzigen of te ontbinden. -/
@[artikel "2:322" 1, artikel "2:322" 2]
structure Titel7Overeenkomst where
  /-- De overeenkomst is van "een fuserende rechtspersoon". -/
  vanPartij : Bool
  /-- Zij behoort "ten gevolge van de fusie … naar maatstaven van redelijkheid en billijkheid niet ongewijzigd in stand" te blijven (oordeel). -/
  nietOngewijzigd : Bool
  doorFusie : Bool
  /-- De vordering is van een partij bij de overeenkomst. -/
  doorContractpartij : Bool
  gevorderdOp : Dag
  /-- Per woonplaats: de dag waarop de akte bij het register is neergelegd. -/
  akteNeergelegd : List (Option Dag)
  deriving DecidableEq, Repr

/-- Art. 2:322 lid 2 en 2:323 lid 3: er zijn zes maanden verlopen sinds de akte bij alle registers is neergelegd. -/
@[artikel "2:322" 2, artikel "2:323" 3]
def titel7ZesMaandenVerlopen (neergelegd : List (Option Dag)) (op : Dag) : Bool :=
  !neergelegd.isEmpty && neergelegd.all fun n => n.any fun d => (AlgemeneTermijnenwet.einddag d (.maanden 6)).any (· < op)

/-- Art. 2:322 lid 1 en 2: de rechter "wijzigt of ontbindt … de overeenkomst op vordering van een der partijen". -/
@[artikel "2:322" 1, artikel "2:322" 2]
def Titel7Overeenkomst.toewijsbaar (o : Titel7Overeenkomst) : Bool :=
  o.vanPartij && o.doorFusie && o.nietOngewijzigd && o.doorContractpartij && !titel7ZesMaandenVerlopen o.akteNeergelegd o.gevorderdOp

/-- Art. 2:322 lid 1, tweede zin, en lid 3: vanaf wanneer de wijziging werkt (de rechter kan haar laten terugwerken tot `terugTot`), en de schade van de wederpartij die
de rechtspersoon vergoedt. `none`: er wordt niets gewijzigd. -/
@[artikel "2:322" 1, artikel "2:322" 3]
def Titel7Overeenkomst.gevolg (o : Titel7Overeenkomst) (uitspraak : Dag) (terugTot : Option Dag) (schadeWederpartij : Nat) : Option (Dag × Nat) :=
  if o.toewijsbaar then some (terugTot.elim uitspraak (min uitspraak), schadeWederpartij) else none

/-- **Wie na een fusie van zijn contract af wil, heeft zes maanden.** Na de nederlegging op 31 augustus 2027 is 29 februari 2028 de laatste dag; bij twee registers telt
het laatste. Zolang de akte niet overal ligt, loopt de termijn niet af. De rechter kan terugwerken, en de ander krijgt zijn schade vergoed. -/
theorem art2_322_zesMaanden : let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let o : Titel7Overeenkomst := { vanPartij := true, doorFusie := true, doorContractpartij := true, nietOngewijzigd := true, gevorderdOp := e, akteNeergelegd := [some d] }
    o.toewijsbaar = true ∧ { o with gevorderdOp := e + 1 }.toewijsbaar = false ∧ { o with gevorderdOp := e + 1, akteNeergelegd := [some d, some (d + 30)] }.toewijsbaar = true ∧
    { o with gevorderdOp := e + 1, akteNeergelegd := [some d, none] }.toewijsbaar = true ∧ { o with gevorderdOp := e + 1, akteNeergelegd := [] }.toewijsbaar = true ∧
    { o with nietOngewijzigd := false }.toewijsbaar = false ∧ { o with vanPartij := false }.toewijsbaar = false ∧ { o with doorFusie := false }.toewijsbaar = false ∧
    { o with doorContractpartij := false }.toewijsbaar = false ∧
    o.gevolg (e + 90) none 500 = some (e + 90, 500) ∧ o.gevolg (e + 90) (some d) 500 = some (d, 500) ∧ { o with nietOngewijzigd := false }.gevolg (e + 90) none 500 = none := by decide +kernel

/-! ## Vernietiging (art. 2:323) -/

/-- De gronden waarop de rechter de fusie "alleen" kan vernietigen. -/
@[artikel "2:323" 1]
inductive Titel7Vernietigingsgrond where
  /-- a: "de door een notaris ondertekende akte" is "geen authentiek geschrift". -/
  | geenAuthentiekeAkte
  /-- b: art. 2:310 lid 5. -/
  | uitgekeerdNaOntbinding
  /-- b: art. 2:310 lid 6. -/
  | insolventie
  /-- b: art. 2:316 lid 4. -/
  | akteTijdensVerzet
  /-- b: art. 2:318 lid 2. -/
  | geenNotarisverklaring
  /-- c. -/
  | besluitgebrek
  /-- d: art. 2:317 lid 5. -/
  | geenRechtbankgoedkeuring
  deriving DecidableEq, Repr

/-- Een voor de fusie vereist besluit, zoals de rechter het beoordeelt. -/
@[artikel "2:323" 1]
structure Titel7BeoordeeldBesluit where
  /-- De rechtspersoon die besloot (`Titel7Gefuseerde.nummer`). -/
  van : Nat
  door : Ontbindingsorgaan
  gebreken : Besluitgebreken
  /-- Er ontbreekt iets waardoor het besluit nog niet werkt, zoals een vereiste goedkeuring. -/
  nogNietVanKracht : Bool
  /-- De dag van het besluit. -/
  op : Dag

/-- Art. 2:323 lid 1 onder c: "nietigheid, het niet van kracht zijn of een grond tot vernietiging" (art. 2:14 en 2:15) van dit besluit. -/
@[artikel "2:323" 1]
def Titel7BeoordeeldBesluit.gebrekkig (b : Titel7BeoordeeldBesluit) : Bool := b.gebreken.geldigheid != .geldig || b.nogNietVanKracht

/-- Een rechtspersoon die fuseerde, voor de vraag of de fusie te vernietigen is. -/
@[artikel "2:323" 1]
structure Titel7Gefuseerde where
  nummer : Nat
  vorm : Rechtsvorm
  toestand : Titel7Toestand
  /-- Wie bij deze rechtspersoon het besluit moest nemen (`titel7Beslisser`), of het bestuur als dat bij een nv of bv volgens art. 2:331 zelf mocht besluiten. -/
  beslisser : Ontbindingsorgaan
  /-- Bij een stichting: kunnen alle bepalingen van haar statuten worden gewijzigd, en wanneer keurde de rechtbank het besluit goed (`titel7GoedgekeurdOp`)? -/
  alleBepalingenWijzigbaar : Bool := false
  rechtbankGoedgekeurdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:323 lid 1 onder c: het lid gaat over een "besluit van de algemene vergadering of, in een stichting, van het bestuur". Een ander orgaan noemt de tekst niet. -/
@[artikel "2:323" 1]
def Titel7Gefuseerde.orgaanTelt (p : Titel7Gefuseerde) (door : Ontbindingsorgaan) : Bool := door == .algemeneVergadering || (p.vorm == .stichting && door == .bestuur)

/-- Art. 2:323 lid 1 onder c: het besluit van deze rechtspersoon waarop de fusie rust: het laatste van het orgaan dat moest besluiten, voor of op de dag van de akte. Bij twee op een dag telt het besluit dat later in de lijst staat. `none`: dat is er niet. -/
@[artikel "2:323" 1]
def Titel7Gefuseerde.rustOp (p : Titel7Gefuseerde) (besluiten : List Titel7BeoordeeldBesluit) (akteOp : Dag) : Option Titel7BeoordeeldBesluit :=
  (besluiten.filter fun b => b.van == p.nummer && b.door == p.beslisser && decide (b.op ≤ akteOp)).foldl (fun m b => if m.any (b.op < ·.op) then m else some b) none

/-- Art. 2:323 lid 1 onder c: het besluit waarop de fusie bij deze rechtspersoon rust, is gebrekkig, of het ontbreekt: dan is het "niet van kracht". -/
@[artikel "2:323" 1]
def Titel7Gefuseerde.besluitgebrek (p : Titel7Gefuseerde) (besluiten : List Titel7BeoordeeldBesluit) (akteOp : Dag) : Bool :=
  p.orgaanTelt p.beslisser && (p.rustOp besluiten akteOp).all (·.gebrekkig)

/-- Hoe de fusie tot stand kwam. -/
@[artikel "2:323" 1]
structure Titel7Totstandkoming where
  /-- De akte als geschrift (art. 156 Wetboek van Burgerlijke Rechtsvordering). -/
  akte : WetboekVanBurgerlijkeRechtsvordering.Geschrift
  /-- De handtekening onder de akte is (ook) die van een notaris. -/
  doorNotarisOndertekend : Bool := true
  akteOp : Dag
  /-- Alle fuserende rechtspersonen. -/
  partijen : List Titel7Gefuseerde
  /-- De dag waarop alle partijen hadden aangekondigd (`titel7Aangekondigd`). `none`: dat is nooit gebeurd. -/
  aangekondigd : Option Dag
  verzetten : List Titel7Verzet
  /-- De verzettermijn in maanden. -/
  verzetmaanden : Nat := 1
  verklaring : Titel7Notarisverklaring
  /-- De besluiten die er zijn. Wie er niet in staat, besloot niet. -/
  besluiten : List Titel7BeoordeeldBesluit

/-- Art. 2:323 lid 1: de gronden die zich hier voordoen. Wat hier niet staat, zoals een akte na de zes maanden van art. 2:318 lid 1, is geen grond. Ook een stuk
dat geen notaris ondertekende, valt niet onder a: dan is er geen notariële akte en dus geen fusie om te vernietigen (art. 2:318 lid 1). -/
@[artikel "2:323" 1]
def Titel7Totstandkoming.gronden (t : Titel7Totstandkoming) : List Titel7Vernietigingsgrond :=
  [(.geenAuthentiekeAkte, t.akte.ondertekend && t.doorNotarisOndertekend && t.akte.akte != some .authentiek),
   (.uitgekeerdNaOntbinding, t.partijen.any (·.toestand.uitgekeerdNaOntbinding)),
   (.insolventie, t.partijen.any (·.toestand.insolvent)),
   (.akteTijdensVerzet, !(titel7VerzetVoorbij t.aangekondigd t.verzetten t.verzetmaanden).any (· ≤ t.akteOp)),
   (.geenNotarisverklaring, !t.verklaring.volledig),
   (.besluitgebrek, t.partijen.any (·.besluitgebrek t.besluiten t.akteOp)),
   (.geenRechtbankgoedkeuring, t.partijen.any fun p => titel7RechtbankNodig p.vorm p.alleBepalingenWijzigbaar && !p.rechtbankGoedgekeurdOp.any (· ≤ t.akteOp))].filterMap
    fun (g, doetZichVoor) => if doetZichVoor then some g else none

/-- **Heeft geen enkel besluit een gebrek en besloot het vereiste orgaan op tijd voor de akte, dan is er geen grond.** -/
theorem art2_323_lid1_goedBesluit (p : Titel7Gefuseerde) (bs : List Titel7BeoordeeldBesluit) (akteOp : Dag) (hg : ∀ b ∈ bs, b.gebrekkig = false)
    (b : Titel7BeoordeeldBesluit) (hb : b ∈ bs) (hv : b.van = p.nummer) (hd : b.door = p.beslisser) (ho : b.op ≤ akteOp) : p.besluitgebrek bs akteOp = false := by
  have vouw : ∀ (l : List Titel7BeoordeeldBesluit) (m : Option Titel7BeoordeeldBesluit), (∀ x ∈ l, x.gebrekkig = false) → (∀ x ∈ m, x.gebrekkig = false) → (m.isSome ∨ l ≠ []) →
      (l.foldl (fun m b => if m.any (b.op < ·.op) then m else some b) m).all (·.gebrekkig) = false := by
    intro l
    induction l with
    | nil => intro m _ hm hs; cases m with
      | none => simp at hs
      | some x => simpa using hm x rfl
    | cons y l ih =>
      intro m hl hm _
      simp only [List.foldl_cons]
      apply ih _ (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      · split
        · exact hm
        · intro x hx; cases hx; exact hl _ List.mem_cons_self
      · left; split
        · next h => cases m <;> simp_all
        · rfl
  have hr : (p.rustOp bs akteOp).all (·.gebrekkig) = false := by
    apply vouw _ none
    · intro x hx; exact hg x (List.mem_filter.1 hx).1
    · intro x hx; cases hx
    · right; exact List.ne_nil_of_mem (List.mem_filter.2 ⟨hb, by simp [hv, hd, ho]⟩)
  simp [Titel7Gefuseerde.besluitgebrek, hr]

/-- Van elke rechtspersoon een besluit van 2 oktober 2026 zonder gebreken, door het goede orgaan. -/
def titel7GoedeBesluiten (partijen : List Titel7Gefuseerde) : List Titel7BeoordeeldBesluit := partijen.map fun p => ⟨p.nummer, p.beslisser, {}, false, Datum.nr ⟨2026, 10, 2⟩⟩

/-- Een bv voor voorbeelden, waar de algemene vergadering moet besluiten. -/
def titel7GefuseerdeBv (nummer : Nat) (toestand : Titel7Toestand) : Titel7Gefuseerde := { nummer, vorm := .beslotenVennootschap, toestand, beslisser := .algemeneVergadering }

/-- Een fusie van twee bv's zonder gebreken: de akte is van 2 oktober 2026, na een aankondiging op 1 september. -/
def titel7Gaaf : Titel7Totstandkoming :=
  { akte := { ondertekend := true, bestemdTotBewijs := true, vereisteVorm := true, bevoegdOpgemaakt := true }, akteOp := Datum.nr ⟨2026, 10, 2⟩, aangekondigd := some (Datum.nr ⟨2026, 9, 1⟩)
    partijen := [titel7GefuseerdeBv 1 {}, titel7GefuseerdeBv 2 {}], verzetten := []
    verklaring := { aanDeVoetVanDeAkte := true, vormvoorschriftenBesluiten := true, overigeVoorschriften := true }, besluiten := titel7GoedeBesluiten [titel7GefuseerdeBv 1 {}, titel7GefuseerdeBv 2 {}] }

/-- **In de fusie zonder gebreken besloten beide bv's op de dag van de akte.** Was de akte een dag eerder verleden, of had een van de twee niet besloten, dan was er wel een grond. -/
theorem art2_323_lid1_gaafOpDeGrens : let t := titel7Gaaf
    t.gronden = [] ∧ { t with akteOp := t.akteOp - 1 }.gronden = [.besluitgebrek] ∧ { t with besluiten := t.besluiten.drop 1 }.gronden = [.besluitgebrek] ∧ { t with besluiten := t.besluiten.take 1 }.gronden = [.besluitgebrek] := by decide +kernel

/-- **Elke fout uit de lijst is een grond, en een andere niet.** Een te laat verleden akte of een gebrekkig besluit van de raad van toezicht van een stichting staat er
niet in; een nietig, vernietigbaar of nog niet werkend besluit van de algemene vergadering wel. Een stuk zonder handtekening van een notaris is geen gebrekkige akte maar helemaal geen akte.
Keurt de rechtbank pas na de akte goed, dan is dat te laat. Is over de goedkeuring voor een stichting niets opgegeven, dan is die er niet. -/
theorem art2_323_lid1_lijst : let t := titel7Gaaf; let d := Datum.nr ⟨2026, 9, 1⟩; let met (x : Titel7Toestand) : Titel7Totstandkoming := { t with partijen := [titel7GefuseerdeBv 1 {}, titel7GefuseerdeBv 2 x] }
    let st (ps : List (Bool × Option Dag)) : Titel7Totstandkoming := let ps : List Titel7Gefuseerde := ps.map fun (w, g) => { nummer := 1, vorm := .stichting, toestand := {}, beslisser := .bestuur, alleBepalingenWijzigbaar := w, rechtbankGoedgekeurdOp := g }; { t with partijen := ps, besluiten := titel7GoedeBesluiten ps }
    let b (v : Rechtsvorm) (door : Ontbindingsorgaan) (g : Besluitgebreken) (n : Bool) : Titel7Totstandkoming := { t with partijen := [{ nummer := 1, vorm := v, toestand := {}, beslisser := door, alleBepalingenWijzigbaar := true }], besluiten := [⟨1, door, g, n, t.akteOp⟩] }
    t.gronden = [] ∧ { t with akteOp := Datum.nr ⟨2030, 1, 1⟩ }.gronden = [] ∧
    { t with akte := { t.akte with vereisteVorm := false } }.gronden = [.geenAuthentiekeAkte] ∧ { t with akte := { t.akte with bevoegdOpgemaakt := false } }.gronden = [.geenAuthentiekeAkte] ∧
    (met { ontbonden := true, uitkeringUitVereffening := true }).gronden = [.uitgekeerdNaOntbinding] ∧
    (met { insolventie := .surseance }).gronden = [.insolventie] ∧ { t with verzetten := [{ ingediend := d + 5 }] }.gronden = [.akteTijdensVerzet] ∧
    { t with verzetten := [{ ingediend := d + 5, stand := .ingetrokken t.akteOp }] }.gronden = [] ∧ { t with verzetten := [{ ingediend := d + 5, stand := .ingetrokken (t.akteOp + 1) }] }.gronden = [.akteTijdensVerzet] ∧
    { t with verklaring := { t.verklaring with aanDeVoetVanDeAkte := false } }.gronden = [.geenNotarisverklaring] ∧ { t with verklaring := { t.verklaring with vormvoorschriftenBesluiten := false } }.gronden = [.geenNotarisverklaring] ∧
    { t with verklaring := { t.verklaring with overigeVoorschriften := false } }.gronden = [.geenNotarisverklaring] ∧
    (b .vereniging .algemeneVergadering { totstandkomingsgebrek := true } false).gronden = [.besluitgebrek] ∧ (b .vereniging .algemeneVergadering { materieleStrijdMetWetOfStatuten := true } false).gronden = [.besluitgebrek] ∧
    (b .vereniging .algemeneVergadering {} true).gronden = [.besluitgebrek] ∧ (b .stichting .bestuur {} true).gronden = [.besluitgebrek] ∧
    (b .stichting .ander {} true).gronden = [] ∧ (b .beslotenVennootschap .bestuur {} true).gronden = [] ∧
    { t with besluiten := t.besluiten ++ [Titel7BeoordeeldBesluit.mk 2 .algemeneVergadering {} true t.akteOp] }.gronden = [.besluitgebrek] ∧
    { t with akte := { t.akte with ondertekend := false } }.gronden = [] ∧ { t with akte := { t.akte with vereisteVorm := false }, doorNotarisOndertekend := false }.gronden = [] ∧
    { t with verzetten := [{ ingediend := d + 31 }] }.gronden = [] ∧ { t with verzetten := [{ ingediend := d + 31 }], verzetmaanden := 3 }.gronden = [.akteTijdensVerzet] ∧
    (st [(true, none), (false, some t.akteOp)]).gronden = [] ∧ (st [(true, none), (false, none)]).gronden = [.geenRechtbankgoedkeuring] ∧
    (st [(false, some (t.akteOp + 1))]).gronden = [.geenRechtbankgoedkeuring] ∧ { t with partijen := [{ nummer := 1, vorm := .stichting, toestand := {}, beslisser := .algemeneVergadering }] }.gronden = [.geenRechtbankgoedkeuring] := by decide +kernel

/-- **Besloot een van de twee bv's nooit, dan is de fusie te vernietigen**, ook al is het besluit van de ander goed. Een besluit van het bestuur vervangt dat van de algemene vergadering niet, behalve als de wet het bestuur zelf laat besluiten
(art. 2:331). Bij een stichting telt het besluit van het bestuur; moest daar een ander orgaan besluiten, dan valt het buiten deze grond. -/
theorem art2_323_lid1_geenBesluit : let t := titel7Gaaf; let av := Ontbindingsorgaan.algemeneVergadering; let g (ps : List Titel7Gefuseerde) (bs : List (Nat × Ontbindingsorgaan)) := ({ t with partijen := ps, besluiten := bs.map fun (n, door) => ⟨n, door, {}, false, t.akteOp⟩ } : Titel7Totstandkoming).gronden
    let st (beslisser : Ontbindingsorgaan) : Titel7Gefuseerde := { nummer := 2, vorm := .stichting, toestand := {}, beslisser, alleBepalingenWijzigbaar := true }; let bv := titel7GefuseerdeBv
    g [bv 1 {}, bv 2 {}] [(1, av), (2, av)] = [] ∧ g [bv 1 {}, bv 2 {}] [(1, av)] = [.besluitgebrek] ∧ g [bv 1 {}, bv 2 {}] [(1, av), (1, av)] = [.besluitgebrek] ∧ g [bv 1 {}, bv 2 {}] [] = [.besluitgebrek] ∧
    g [bv 1 {}, bv 2 {}] [(1, av), (2, .bestuur)] = [.besluitgebrek] ∧ g [bv 1 {}, { bv 2 {} with beslisser := .bestuur }] [(1, av), (2, .bestuur)] = [] ∧
    g [bv 1 {}, st .bestuur] [(1, av)] = [.besluitgebrek] ∧ g [bv 1 {}, st .bestuur] [(1, av), (2, .bestuur)] = [] ∧ g [bv 1 {}, st .ander] [(1, av)] = [] := by decide +kernel

/-- **Een fout besluit dat voor de akte goed is overgedaan, maakt de fusie niet aantastbaar.** Stemt de vergadering op de dag van de akte opnieuw en nu zonder fouten, dan telt dat besluit. Komt het nieuwe besluit een dag na de akte, dan is de grond er nog. Is juist het
laatste besluit voor de akte fout, dan helpt het eerdere goede niet; een fout besluit van na de akte doet geen kwaad. De volgorde van de lijst maakt alleen uit bij besluiten van dezelfde dag. -/
theorem art2_323_lid1_overgedaan : let t := titel7Gaaf; let b (goed : Bool) (op : Dag) : Titel7BeoordeeldBesluit := ⟨2, .algemeneVergadering, { totstandkomingsgebrek := !goed }, false, op⟩; let a := t.akteOp
    let g (bs : List Titel7BeoordeeldBesluit) := ({ t with besluiten := ⟨1, .algemeneVergadering, {}, false, a⟩ :: bs } : Titel7Totstandkoming).gronden
    g [b false (a - 1), b true a] = [] ∧ g [b true a, b false (a - 1)] = [] ∧ g [b false a, b true a] = [] ∧ g [b true a, b false a] = [.besluitgebrek] ∧ g [b false (a - 1)] = [.besluitgebrek] ∧
    g [b false a, b true (a + 1)] = [.besluitgebrek] ∧ g [b true (a + 1)] = [.besluitgebrek] ∧ g [b true (a - 1), b false a] = [.besluitgebrek] ∧ g [b true a, b false (a + 1)] = [] ∧
    g [b false (a - 1), { b true a with door := .bestuur }] = [.besluitgebrek] ∧ g [b true (a - 1), { b false a with door := .bestuur }] = [] := by decide +kernel

/-- **Is er nooit aangekondigd, dan is verzet altijd op tijd, en mag de akte niet zolang het loopt.** Ook een schuldeiser die pas een jaar later in verzet komt, houdt de akte dan tegen; na een aankondiging zou hij te laat zijn. Wordt het verzet voor de
akte ingetrokken, of is er geen verzet, dan is er op dit punt geen grond. -/
theorem art2_323_lid1_nooitAangekondigd : let t := titel7Gaaf; let laat := Datum.nr ⟨2027, 9, 1⟩; let g (a : Option Dag) (vs : List Titel7Verzet) := ({ t with akteOp := laat, aangekondigd := a, verzetten := vs } : Titel7Totstandkoming).gronden
    g none [{ ingediend := laat }] = [.akteTijdensVerzet] ∧ g t.aangekondigd [{ ingediend := laat }] = [] ∧ g none [{ ingediend := laat - 9, stand := .ingetrokken laat }] = [] ∧ g none [] = [] := by decide +kernel

/-- Wie de vernietiging vordert. -/
@[artikel "2:323" 2]
inductive Titel7Eiser where
  | lid | aandeelhouder | bestuurder | andereBelanghebbende | buitenstaander
  deriving DecidableEq, Repr

/-- Een verzuim waarop de eiser zich beroept. Of het er echt is, volgt uit `Titel7Totstandkoming.gronden`. -/
@[artikel "2:323" 1, artikel "2:323" 3, artikel "2:323" 4]
structure Titel7Verzuim where
  grond : Titel7Vernietigingsgrond
  /-- De dag waarop dit verzuim is hersteld. -/
  hersteldOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Wat de rechter op de vordering tot vernietiging besliste. -/
@[artikel "2:323" 2, artikel "2:323" 5, artikel "2:323" 8]
inductive Titel7Vernietigingsuitspraak where
  /-- Hij heeft nog niet beslist. -/
  | geen
  | afgewezen
  | vernietigd (onherroepelijk : Bool)
  deriving DecidableEq, Repr

/-- Een vordering tot vernietiging. -/
@[artikel "2:323" 2, artikel "2:323" 3, artikel "2:323" 4]
structure Titel7Vernietigingsvordering where
  verzuimen : List Titel7Verzuim
  eiser : Titel7Eiser
  /-- Bij "de rechter van de woonplaats van de verkrijgende rechtspersoon" (bij splitsing: de gesplitste). -/
  rechterWoonplaats : Bool
  /-- "op vordering tegen de rechtspersoon" (bij splitsing: alle overgebleven rechtspersonen). -/
  tegenRechtspersoon : Bool
  ingesteldOp : Dag
  /-- De dag waarop de akte bij het handelsregister is neergelegd (bij splitsing: per woonplaats). -/
  akteNeergelegd : List (Option Dag)
  /-- Lid 4 onder a: de laatste dag van het tijdvak dat de rechter voor herstel gaf. -/
  hersteltijdvakTot : Option Dag := none
  /-- Lid 4 onder b: "de reeds ingetreden gevolgen … bezwaarlijk ongedaan kunnen worden gemaakt". -/
  bezwaarlijkOngedaan : Bool := false
  uitspraak : Titel7Vernietigingsuitspraak := .geen
  deriving DecidableEq, Repr

/-- Art. 2:323 lid 3: voor dit verzuim kan op dag `ingesteldOp` niet meer worden gevorderd, "door herstel van het verzuim". Herstel van het ene verzuim neemt het andere niet weg. -/
@[artikel "2:323" 3]
def Titel7Verzuim.hersteldVoor (z : Titel7Verzuim) (ingesteldOp : Dag) : Bool := z.hersteldOp.any (· ≤ ingesteldOp)

/-- Art. 2:323 lid 1: de verzuimen waarop de eiser zich beroept en die er bij deze fusie echt zijn. De rechter kan "alleen" om die vernietigen. -/
@[artikel "2:323" 1]
def Titel7Vernietigingsvordering.echteVerzuimen (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) : List Titel7Verzuim := v.verzuimen.filter (t.gronden.contains ·.grond)

/-- Art. 2:323 lid 1, 2 en 3: de eiser kon deze vordering instellen: er was echt een verzuim dat nog niet was hersteld, hij is "een lid, aandeelhouder, bestuurder of andere belanghebbende", hij vordert tegen de
rechtspersoon en bij de goede rechter, en er zijn geen "zes maanden na de nederlegging van de akte" voorbij. -/
@[artikel "2:323" 1, artikel "2:323" 2, artikel "2:323" 3]
def Titel7Vernietigingsvordering.bevoegdIngesteld (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) : Bool :=
  (v.echteVerzuimen t).any (!·.hersteldVoor v.ingesteldOp) && v.eiser != .buitenstaander && v.rechterWoonplaats && v.tegenRechtspersoon && !titel7ZesMaandenVerlopen v.akteNeergelegd v.ingesteldOp

/-- Art. 2:323 lid 1–4: de rechter kan de vordering toewijzen. Er is een verzuim over dat niet voor de vordering en ook niet in het tijdvak van de rechter (lid 4 onder a) is hersteld, en de gevolgen zijn niet
"bezwaarlijk ongedaan" te maken (lid 4 onder b). Lid 1 zegt "kan": dit is een bevoegdheid. Of de fusie is vernietigd, zegt pas de uitspraak (`titel7Geldig`). -/
@[artikel "2:323" 1, artikel "2:323" 2, artikel "2:323" 3, artikel "2:323" 4]
def Titel7Vernietigingsvordering.toewijsbaar (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) : Bool :=
  v.bevoegdIngesteld t && !v.bezwaarlijkOngedaan && (v.echteVerzuimen t).any fun z => !z.hersteldVoor v.ingesteldOp && !z.hersteldOp.any fun h => v.hersteltijdvakTot.any (h ≤ ·)

/-- Art. 2:323 lid 2, tweede zin: "Een niet door de rechter vernietigde fusie is geldig", welk gebrek er ook is en welke vordering er ook loopt. -/
@[artikel "2:323" 2]
def titel7Geldig (vorderingen : List Titel7Vernietigingsvordering) : Bool := vorderingen.all (·.uitspraak != .vernietigd true)

/-- Een fusie met twee gebreken: een partij had surseance, en een besluit is nietig of vernietigbaar. -/
def titel7Gebrekkig : Titel7Totstandkoming :=
  { titel7Gaaf with partijen := [titel7GefuseerdeBv 1 { insolventie := .surseance }, titel7GefuseerdeBv 2 {}], besluiten := [⟨1, .algemeneVergadering, { totstandkomingsgebrek := true }, false, titel7Gaaf.akteOp⟩, ⟨2, .algemeneVergadering, {}, false, titel7Gaaf.akteOp⟩] }

/-- **De fusie met twee gebreken heeft er precies twee.** Was er bij het besluit niets misgegaan, dan bleef alleen de surseance over, en zonder de bv met surseance en haar besluit is er geen grond meer. -/
theorem art2_323_lid1_tweeGebreken : let t := titel7Gebrekkig
    t.gronden = [.insolventie, .besluitgebrek] ∧ { t with besluiten := t.besluiten.map fun (b : Titel7BeoordeeldBesluit) => { b with gebreken := {} } }.gronden = [.insolventie] ∧ { t with partijen := t.partijen.drop 1 }.gronden = [] := by decide +kernel

/-- **Na zes maanden kan niemand de fusie nog aanvechten**: is de akte op 31 augustus 2027 neergelegd, dan is 29 februari 2028 de laatste dag. Herstel voor de vordering, herstel in het tijdvak van de rechter en
gevolgen die niet meer zijn terug te draaien, redden de fusie. Waren er twee fouten, dan moeten ze allebei zijn hersteld. -/
theorem art2_323_lid2_4_toewijsbaar : let t := titel7Gebrekkig; let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let z (h : Option Dag) : Titel7Verzuim := { grond := .besluitgebrek, hersteldOp := h }
    let v : Titel7Vernietigingsvordering := { verzuimen := [z none], eiser := .aandeelhouder, rechterWoonplaats := true, tegenRechtspersoon := true, ingesteldOp := e, akteNeergelegd := [some d] }; let tot (h : Option Dag) := { v with verzuimen := [z h], hersteltijdvakTot := some (e + 20) }.toewijsbaar t
    v.toewijsbaar t = true ∧ { v with ingesteldOp := e + 1 }.toewijsbaar t = false ∧
    { v with ingesteldOp := e + 1, akteNeergelegd := [none] }.toewijsbaar t = true ∧ { v with verzuimen := [] }.toewijsbaar t = false ∧
    { v with eiser := .buitenstaander }.toewijsbaar t = false ∧ [Titel7Eiser.lid, .aandeelhouder, .bestuurder, .andereBelanghebbende].all (fun x => { v with eiser := x }.toewijsbaar t) = true ∧
    { v with rechterWoonplaats := false }.toewijsbaar t = false ∧ { v with tegenRechtspersoon := false }.toewijsbaar t = false ∧
    { v with verzuimen := [z (some e)] }.toewijsbaar t = false ∧ { v with verzuimen := [z (some (e + 1))] }.toewijsbaar t = true ∧
    tot (some (e + 20)) = false ∧ tot (some (e + 21)) = true ∧ tot none = true ∧ { v with bezwaarlijkOngedaan := true }.toewijsbaar t = false ∧
    { v with verzuimen := [z (some e), { grond := .insolventie }] }.toewijsbaar t = true ∧ { v with verzuimen := [z (some (e + 5)), { grond := .insolventie }], hersteltijdvakTot := some (e + 20) }.toewijsbaar t = true ∧
    { v with verzuimen := [z (some e), z (some (e + 5))], hersteltijdvakTot := some (e + 20) }.toewijsbaar t = false := by decide +kernel

/-- **Zonder onherroepelijke uitspraak die de fusie vernietigt, blijft zij overeind**, ook als de vordering kansrijk is. De rechter hoeft haar niet toe te wijzen, en zolang er nog beroep openstaat, geldt de fusie. -/
theorem art2_323_lid2_uitspraak : let v : Titel7Vernietigingsvordering := { verzuimen := [{ grond := .insolventie }], eiser := .aandeelhouder, rechterWoonplaats := true, tegenRechtspersoon := true, ingesteldOp := 10, akteNeergelegd := [none] }
    titel7Geldig [] = true ∧ v.toewijsbaar titel7Gebrekkig = true ∧ titel7Geldig [v] = true ∧ titel7Geldig [{ v with uitspraak := .afgewezen }] = true ∧ titel7Geldig [{ v with uitspraak := .vernietigd false }] = true ∧
    titel7Geldig [{ v with uitspraak := .vernietigd true }] = false ∧ titel7Geldig [{ v with uitspraak := .afgewezen }, { v with uitspraak := .vernietigd true }] = false := by decide +kernel

/-- Art. 2:323 lid 5, eerste zin: leed "de eiser tot vernietiging" schade "door een verzuim dat tot vernietiging had kunnen leiden, en vernietigt de rechter de fusie niet, dan kan de rechter de
rechtspersoon veroordelen tot vergoeding van de schade". Uitkomst: wat hij ten hoogste kan toewijzen. Zolang er niet is beslist, is dat niets. -/
@[artikel "2:323" 5]
def titel7Schadevergoeding (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) (schadeDoorVerzuim : Nat) : Nat := if v.bevoegdIngesteld t && v.uitspraak == .afgewezen then schadeDoorVerzuim else 0

/-- Art. 2:323 lid 5, tweede zin: wat de rechtspersoon daarvan kan verhalen: alles "op de schuldigen aan het verzuim en, tot ten hoogste het genoten voordeel, op degenen
die door het verzuim zijn bevoordeeld". -/
@[artikel "2:323" 5]
def titel7Verhaal (betaald : Nat) (schuldig : Bool) (genotenVoordeel : Nat) : Nat := if schuldig then betaald else min betaald genotenVoordeel

/-- **Is de fusie niet meer terug te draaien, dan krijgt de eiser geld in plaats van vernietiging.** Een buitenstaander krijgt niets, en ook niet wie te laat is, bij de verkeerde rechter vordert of de
rechtspersoon niet aanspreekt. De schuldige bestuurder kan voor alles opdraaien, wie alleen voordeel had tot dat voordeel. -/
theorem art2_323_lid5_schade : let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩
    let v : Titel7Vernietigingsvordering := { verzuimen := [{ grond := .insolventie }], eiser := .aandeelhouder, rechterWoonplaats := true, tegenRechtspersoon := true, ingesteldOp := e, akteNeergelegd := [some d], bezwaarlijkOngedaan := true, uitspraak := .afgewezen }
    titel7Schadevergoeding v titel7Gebrekkig 500 = 500 ∧ titel7Schadevergoeding { v with uitspraak := .vernietigd true } titel7Gebrekkig 500 = 0 ∧ titel7Schadevergoeding { v with uitspraak := .geen } titel7Gebrekkig 500 = 0 ∧
    titel7Schadevergoeding { v with verzuimen := [] } titel7Gebrekkig 500 = 0 ∧ titel7Schadevergoeding { v with eiser := .buitenstaander } titel7Gebrekkig 500 = 0 ∧ titel7Schadevergoeding { v with tegenRechtspersoon := false } titel7Gebrekkig 500 = 0 ∧
    titel7Schadevergoeding { v with rechterWoonplaats := false } titel7Gebrekkig 500 = 0 ∧ titel7Schadevergoeding { v with ingesteldOp := e + 1 } titel7Gebrekkig 500 = 0 ∧
    titel7Schadevergoeding { v with verzuimen := [{ grond := .insolventie, hersteldOp := some e }] } titel7Gebrekkig 500 = 0 ∧
    titel7Schadevergoeding { v with verzuimen := [{ grond := .insolventie, hersteldOp := some (e + 5) }], hersteltijdvakTot := some (e + 20), bezwaarlijkOngedaan := false } titel7Gebrekkig 500 = 500 ∧
    titel7Verhaal 500 true 200 = 500 ∧ titel7Verhaal 500 false 200 = 200 ∧ titel7Verhaal 500 false 900 = 500 ∧ titel7Verhaal 500 false 0 = 0 := by decide +kernel

/-- **Wie een verzuim verzint, krijgt geen vernietiging en geen geld.** Is er bij de fusie niets misgegaan, dan kan de rechter haar niet vernietigen en ook geen schadevergoeding toewijzen, wat de eiser ook zegt. Was er wel een gebrekkig
besluit maar geen verzet, dan helpt een beroep op verzet niet. -/
theorem art2_323_lid1_5_echtVerzuim (v : Titel7Vernietigingsvordering) (t : Titel7Totstandkoming) (schade : Nat) (h : ∀ z ∈ v.verzuimen, z.grond ∉ t.gronden) :
    v.toewijsbaar t = false ∧ titel7Schadevergoeding v t schade = 0 ∧
    (let w (g : Titel7Vernietigingsgrond) (u : Titel7Vernietigingsuitspraak) : Titel7Vernietigingsvordering := { verzuimen := [{ grond := g }], eiser := .bestuurder, rechterWoonplaats := true, tegenRechtspersoon := true, ingesteldOp := 10, akteNeergelegd := [none], uitspraak := u };
      (w .besluitgebrek .geen).toewijsbaar titel7Gebrekkig = true ∧ (w .akteTijdensVerzet .geen).toewijsbaar titel7Gebrekkig = false ∧ (w .besluitgebrek .geen).toewijsbaar titel7Gaaf = false ∧
      titel7Schadevergoeding (w .besluitgebrek .afgewezen) titel7Gebrekkig 500 = 500 ∧ titel7Schadevergoeding (w .akteTijdensVerzet .afgewezen) titel7Gebrekkig 500 = 0) := by
  have hl : v.echteVerzuimen t = [] := by simpa [Titel7Vernietigingsvordering.echteVerzuimen] using h
  refine ⟨?_, ?_, by decide +kernel⟩ <;> simp [Titel7Vernietigingsvordering.toewijsbaar, titel7Schadevergoeding, Titel7Vernietigingsvordering.bevoegdIngesteld, hl]

/-- Art. 2:323 lid 6: de griffier die de vernietiging laat inschrijven: die "van het gerecht waar de vordering laatstelijk aanhangig was". `gerechten`: het eerste eerst. -/
@[artikel "2:323" 6]
def titel7GriffierVan (vernietigd : Bool) (gerechten : List String) : Option String := if vernietigd then gerechten.getLast? else none

/-- Of de fusie is vernietigd, en of dat in het handelsregister staat. -/
@[artikel "2:323" 6, artikel "2:323" 7]
inductive Titel7Vernietigingsstand where
  | nietVernietigd
  | nogNietIngeschreven
  | ingeschreven (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:323 lid 7: de fusie is vernietigd, en de verbintenis is "ontstaan na de fusie en voordat de vernietiging in het handelsregister is ingeschreven". Zij is ontstaan op dag `op`. -/
@[artikel "2:323" 7]
def titel7Tussentijds (vanKracht : Dag) (v : Titel7Vernietigingsstand) (op : Dag) : Bool := decide (vanKracht ≤ op) && match v with
  | .nietVernietigd => false
  | .nogNietIngeschreven => true
  | .ingeschreven d => decide (op < d)

/-- Een rechtsmiddel tegen de uitspraak tot vernietiging. -/
@[artikel "2:323" 8]
inductive Titel7Rechtsmiddel where
  /-- Hoger beroep of beroep in cassatie. -/
  | beroep
  | derdenverzet | herroeping
  deriving DecidableEq, Repr

/-- Art. 2:323 lid 8: de uitspraak bindt ieder zodra zij onherroepelijk is; "Verzet door derden en herroeping zijn niet toegestaan." Uitkomst: (bindt ieder, dit middel
staat open). -/
@[artikel "2:323" 8]
def titel7Uitspraak (onherroepelijk : Bool) (m : Titel7Rechtsmiddel) : Bool × Bool := (onherroepelijk, !onherroepelijk && m == .beroep)

/-- **Vernietigt het hof een fusie, dan schrijft de griffier van het hof dat in.** Beroep in cassatie kan dan nog; pas als de uitspraak onherroepelijk is, kan niemand er meer tegen op. Een vonnis over een gewoon besluit kan nog door
derdenverzet onderuit gaan (art. 2:16 lid 1), dit vonnis niet. Een schuld van de dag van inschrijving zelf valt buiten de tussentijd, en zonder
vernietiging is er geen tussentijd. -/
theorem art2_323_lid6_8_hof (m : Titel7Rechtsmiddel) (d : Dag) : titel7GriffierVan true ["rechtbank", "hof"] = some "hof" ∧ titel7GriffierVan false ["rechtbank"] = none ∧
    titel7Uitspraak true m = (true, false) ∧ titel7Uitspraak false .beroep = (false, true) ∧ titel7Uitspraak false .derdenverzet = (false, false) ∧ titel7Uitspraak false .herroeping = (false, false) ∧
    (art2_16_binding true true false true false).1 = false ∧
    titel7Tussentijds d (.ingeschreven (d + 9)) d = true ∧ titel7Tussentijds (d + 1) (.ingeschreven (d + 9)) d = false ∧ titel7Tussentijds d (.ingeschreven (d + 9)) (d + 9) = false ∧
    titel7Tussentijds d (.ingeschreven (d + 9)) (d + 8) = true ∧ titel7Tussentijds d .nogNietIngeschreven (d + 9) = true ∧ titel7Tussentijds d .nietVernietigd (d + 9) = false := by
  cases m <;> simp [titel7GriffierVan, titel7Uitspraak, art2_16_binding, titel7Tussentijds] <;> decide

end Wetgeving.BurgerlijkWetboek
