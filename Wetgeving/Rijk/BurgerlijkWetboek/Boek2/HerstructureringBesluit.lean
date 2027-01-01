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
- Art. 2:317 lid 3, vierde zin: "alle stemgerechtigde leden of aandeelhouders": ieder moet voor stemmen; wie wegblijft of zich onthoudt, houdt het besluit tegen.
  Andere lezing: algemene stemmen in een voltallige vergadering, zoals bij de statutenwijziging zelf (art. 2:43 lid 2 en 2:121 lid 1). Een stichting heeft geen
  leden; daar geldt alleen lid 5.
- Art. 2:317 lid 3 bij een stichting: geven de statuten geen meerderheid, dan is de gewone meerderheid genoeg.
- Art. 2:317 lid 4: "voor zover": wat de statuten voor fusiebesluiten zelf regelen (oproeping, meerderheid, instemming, goedkeuring), vervangt alleen dat deel
  van lid 3. Bij een nv of bv blijft de volstrekte meerderheid van art. 2:120 en 2:230 de ondergrens.
- Art. 2:318 lid 1, tweede zin: de zes maanden lopen vanaf de laatste aankondiging, net als bij art. 2:316 en 2:317. Andere lezing: vanaf de eerste.
- Art. 2:318 lid 1, tweede zin: de extra maand geldt alleen als het verzet pas na die zes maanden uit de weg is. Andere lezing: ook bij verzet dat eerder is
  ingetrokken; dat kan de termijn dan korter of langer maken.
- Art. 2:318 lid 4: "binnen een maand" loopt vanaf de dag waarop de fusie van kracht wordt. Art. 2:334n lid 4 zegt "binnen een maand na de splitsing". Andere
  lezing: vanaf de akte, zoals in lid 3.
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

/-- Art. 2:316 lid 1 en 3: er is alsnog een waarborg gegeven: binnen de termijn van de rechter en zoals hij haar omschreef, of zonder die termijn voor hij beslist. -/
@[artikel "2:316" 1, artikel "2:316" 3]
def Titel7Verzetbeslissing.alsnogGegeven (b : Titel7Verzetbeslissing) : Bool :=
  b.gegeven.any fun (op, omschreven) => b.gelegenheidTot.elim (decide (op ≤ b.beslistOp)) fun tot => omschreven && decide (op ≤ tot)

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
op tijd. Een te laat verzet is nooit gegrond. -/
theorem art2_316_lid3_gelegenheid : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Titel7Verzet := { ingediend := d + 10 }; let b : Titel7Verzetbeslissing := ⟨true, true, d + 60, none, []⟩
    let g (b : Titel7Verzetbeslissing) := v.gegrond (some d) b
    g { b with gegeven := [(d + 60, false)] } = false ∧ g { b with gegeven := [(d + 61, false)] } = true ∧
    g { b with gelegenheidTot := some (d + 50), gegeven := [(d + 50, true)] } = false ∧ g { b with gelegenheidTot := some (d + 50), gegeven := [(d + 51, true)] } = true ∧
    g { b with gelegenheidTot := some (d + 50), gegeven := [(d + 50, false)] } = true ∧ g { b with gegeven := [(d + 61, false), (d + 20, true)] } = false ∧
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
elkaar aan. Bij drie maanden verzet, over de grens, kan het besluit al eerder vallen. -/
theorem art2_317_lid2_naVerzettermijn (a op : Dag) : titel7BesluitKan (some a) op = !({ ingediend := op } : Titel7Verzet).tijdig (some a) ∧ titel7BesluitKan none op = false ∧
    titel7BesluitKan (some (Datum.nr ⟨2026, 9, 1⟩)) (Datum.nr ⟨2026, 10, 1⟩) = false ∧ titel7BesluitKan (some (Datum.nr ⟨2026, 9, 1⟩)) (Datum.nr ⟨2026, 10, 2⟩) = true ∧
    titel7BesluitKan (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 2, 29⟩) = false ∧ titel7BesluitKan (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 3, 1⟩) = true := by
  refine ⟨?_, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp only [titel7BesluitKan, Titel7Verzet.tijdig, titel7VerzetTotEnMet, AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag, Option.any_some, Option.all_some,
    Option.map_some, Bool.true_and]
  rw [← decide_not]
  exact decide_eq_decide.2 Nat.not_le.symm

/-- Een meerderheid van ten minste `teller`/`noemer` van de uitgebrachte stemmen. -/
@[artikel "2:317" 3, artikel "2:317" 6]
structure Titel7Meerderheid where
  teller : Nat
  noemer : Nat
  deriving DecidableEq, Repr

/-- De meerderheid is gehaald. `plafond`: de statuten mogen niet meer eisen dan dit deel (art. 2:317 lid 6: drie vierden; afdeling 3A en 6: negentig procent). -/
@[artikel "2:317" 3, artikel "2:317" 6]
def Titel7Meerderheid.gehaald (m : Titel7Meerderheid) (plafond : Option Titel7Meerderheid) (s : Stemming) : Bool :=
  (m :: plafond.toList).any fun m => decide (0 < s.uitgebracht) && decide (m.teller * s.uitgebracht ≤ m.noemer * s.voor)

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
  voorstelVermeld : Bool := true
  metAfdelingenOfAfgevaardigden : Bool := false
  afschriftWoordelijk : Bool := true
  geschiktePlaats : Bool := true
  inzageTotNaDag : Bool := true
  dagenOproep : Nat := 7
  dagenInzageOfKennis : Nat := 5
  deriving DecidableEq, Repr

/-- Art. 2:317 lid 4: wat de statuten zelf over besluiten tot fusie regelen. `none`: niets, dan geldt dat deel van lid 3. -/
@[artikel "2:317" 4]
structure Titel7EigenRegeling where
  meerderheid : Option Titel7Meerderheid := none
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
  door : Ontbindingsorgaan := .algemeneVergadering
  /-- Bij een stichting: wie volgens de statuten die statuten mag wijzigen. -/
  magStatutenWijzigen : Option Ontbindingsorgaan := none
  /-- De inhoud van het voorstel en van het besluit. -/
  voorstel : List String := []
  inhoud : List String := []
  /-- Bij leden is `vertegenwoordigd` het aantal leden dat er is of is vertegenwoordigd, en `geplaatst` het aantal leden. -/
  stemming : Stemming
  /-- De stemmen die alle stemgerechtigde leden of aandeelhouders samen hebben. -/
  alleStemmen : Nat
  /-- De meerderheid die de statuten in het algemeen voor een statutenwijziging eisen. -/
  algemeneEis : Option Titel7Meerderheid := none
  ledenoproep : Titel7Ledenoproep := {}
  /-- Nv en bv: de inzage van art. 2:123 en 2:233; bij een bv ook of alle vergadergerechtigden instemden en bestuurders en commissarissen konden adviseren. -/
  aandeelhoudersoproep : Wijzigingsvoorstel := {}
  allenStemmenIn : Bool := false
  adviesMogelijk : Bool := false
  /-- Tweede zin: onderwerpen waarvoor de wet bij statutenwijziging instemming van aandeelhouders vraagt. Art. 2:231 lid 4 telt bij fusie niet mee (art. 2:330 lid 1). -/
  instemmingen : List Wijzigingsonderwerp := []
  /-- Derde zin: elke goedkeuring die de statuten voor een statutenwijziging eisen, en of zij er is. -/
  goedkeuringen : List Bool := []
  bepalingen : List Titel7Statutenbepaling := []
  eigen : Titel7EigenRegeling := {}
  deriving DecidableEq, Repr

/-- Art. 2:317 lid 3, eerste zin, en lid 4: "op dezelfde wijze als een besluit tot wijziging van de statuten": art. 2:42 en 2:43 voor een vereniging, coöperatie en
onderlinge (art. 2:53a), art. 2:121 en 2:123 voor een nv, art. 2:231 en 2:233 voor een bv, en de statuten voor een stichting. -/
@[artikel "2:317" 3, artikel "2:317" 4]
def Titel7Besluit.zoalsStatutenwijziging (b : Titel7Besluit) (plafond : Option Titel7Meerderheid) : Bool :=
  let s := b.stemming
  let eis := (b.eigen.meerderheid.or b.algemeneEis).map (·.gehaald plafond s)
  let o := b.ledenoproep
  let voltallig := decide (s.geplaatst ≤ s.vertegenwoordigd)
  let aangenomen := Statutenwijziging.aangenomen { beperking := eis, stemming := s }
  match b.vorm with
  | .vereniging | .cooperatie | .onderlingeWaarborgmaatschappij =>
    b.eigen.voorbereiding.getD (art2_42_voorbereiding o.voorstelVermeld voltallig (s.voor == s.uitgebracht) o.metAfdelingenOfAfgevaardigden o.afschriftWoordelijk o.geschiktePlaats
      o.inzageTotNaDag o.dagenOproep o.dagenInzageOfKennis) && art2_43_besluit s.voor s.uitgebracht voltallig eis
  | .naamlozeVennootschap => b.eigen.voorbereiding.getD (art2_123_kanBesluiten b.aandeelhoudersoproep s) && aangenomen
  | .beslotenVennootschap => b.eigen.voorbereiding.getD (art2_233_kanBesluiten b.aandeelhoudersoproep b.allenStemmenIn b.adviesMogelijk) && aangenomen
  | .stichting => b.eigen.voorbereiding.getD true && s.volstrekt && eis.getD true
  | .personenvennootschap | .natuurlijkPersoon => false

/-- Art. 2:317 lid 3, vierde zin: eisen de statuten per bepaling een andere meerderheid, dan "is … de grootste daarvan vereist"; sluiten zij wijziging uit, dan "de
stemmen van alle stemgerechtigde leden of aandeelhouders"; "tenzij die bepalingen na de fusie onverminderd zullen gelden". Wie elke meerderheid haalt, haalt de grootste. -/
@[artikel "2:317" 3]
def Titel7Besluit.bijzondereBepalingen (b : Titel7Besluit) (plafond : Option Titel7Meerderheid) : Bool :=
  (b.bepalingen.filter (!·.blijftGelden)).all fun p => match p.meerderheid with
    | some m => m.gehaald plafond b.stemming
    | none => b.vorm == .stichting || decide (0 < b.alleStemmen ∧ b.alleStemmen ≤ b.stemming.voor) || plafond.any (·.gehaald none b.stemming)

/-- Art. 2:317 lid 3 en 4: het besluit is op de juiste wijze genomen. Een eigen meerderheid voor fusies vervangt ook de vierde zin. -/
@[artikel "2:317" 3, artikel "2:317" 4, artikel "2:317" 6]
def Titel7Besluit.genomen (b : Titel7Besluit) (plafond : Option Titel7Meerderheid := none) : Bool :=
  b.zoalsStatutenwijziging plafond && (b.eigen.instemming.getD (b.instemmingen.map (·.inOrde b.stemming))).all id &&
    (b.eigen.goedkeuring.getD b.goedkeuringen).all id && (b.eigen.meerderheid.isSome || b.bijzondereBepalingen plafond)

/-- Art. 2:317 lid 1–4: er is een goed besluit: door het juiste orgaan, na de maand, zonder van het voorstel af te wijken en op de juiste wijze genomen. -/
@[artikel "2:317" 1, artikel "2:317" 2, artikel "2:317" 3]
def Titel7Besluit.inOrde (b : Titel7Besluit) (aangekondigd : Option Dag) (plafond : Option Titel7Meerderheid := none) : Bool :=
  b.door == titel7Beslisser b.vorm b.magStatutenWijzigen && titel7BesluitKan aangekondigd b.op && b.inhoud == b.voorstel && b.genomen plafond

/-- Art. 2:317 lid 5, eerste zin: het besluit van een stichting "behoeft de goedkeuring van de rechtbank, tenzij de statuten het mogelijk maken alle bepalingen
daarvan te wijzigen". -/
@[artikel "2:317" 5]
def titel7RechtbankNodig (vorm : Rechtsvorm) (alleBepalingenWijzigbaar : Bool) : Bool := vorm == .stichting && !alleBepalingenWijzigbaar

/-- Art. 2:317 lid 5, tweede zin: de rechtbank keurt het op verzoek goed, maar niet bij "gegronde redenen … om aan te nemen dat de fusie strijdig is met het belang
van de stichting". -/
@[artikel "2:317" 5]
def titel7RechtbankKeurtGoed (verzocht gegrondeRedenenStrijdMetBelang : Bool) : Bool := verzocht && !gegrondeRedenenStrijdMetBelang

/-- Een vereniging met 10 leden die allemaal één stem hebben; 9 zijn er, 6 stemmen voor en 3 tegen. -/
def titel7Ledenbesluit : Titel7Besluit := { vorm := .vereniging, op := Datum.nr ⟨2026, 10, 2⟩, stemming := { voor := 6, uitgebracht := 9, vertegenwoordigd := 9, geplaatst := 10 }, alleStemmen := 10 }

/-- **Een vereniging heeft twee derde nodig, een bv of nv meer dan de helft**, tenzij de statuten meer eisen. Is het voorstel te laat ter inzage gelegd, dan telt
alleen een voltallige vergadering die het unaniem eens is. Een vennootschap onder firma kan dit besluit niet nemen. -/
theorem art2_317_lid3_perRechtsvorm : let l := titel7Ledenbesluit; let s (voor uit : Nat) : Stemming := { voor, uitgebracht := uit, vertegenwoordigd := 9, geplaatst := 10 }
    let nv : Titel7Besluit := { l with vorm := .naamlozeVennootschap, stemming := s 5 9 }; let bv : Titel7Besluit := { nv with vorm := .beslotenVennootschap }
    let st : Titel7Besluit := { nv with vorm := .stichting }; let vol : Stemming := { voor := 10, uitgebracht := 10, vertegenwoordigd := 10, geplaatst := 10 }
    l.genomen = true ∧ { l with stemming := s 5 9 }.genomen = false ∧ { l with vorm := .cooperatie }.genomen = true ∧ { l with vorm := .onderlingeWaarborgmaatschappij }.genomen = true ∧
    nv.genomen = true ∧ bv.genomen = true ∧ st.genomen = true ∧ { nv with stemming := s 4 8 }.genomen = false ∧ { bv with stemming := s 4 8 }.genomen = false ∧ { st with stemming := s 4 8 }.genomen = false ∧
    { l with vorm := .personenvennootschap }.genomen = false ∧ { l with vorm := .natuurlijkPersoon }.genomen = false ∧
    { nv with algemeneEis := some ⟨2, 3⟩ }.genomen = false ∧ { bv with algemeneEis := some ⟨2, 3⟩ }.genomen = false ∧ { st with algemeneEis := some ⟨2, 3⟩ }.genomen = false ∧
    { l with algemeneEis := some ⟨3, 4⟩ }.genomen = false ∧ { l with algemeneEis := some ⟨1, 2⟩, stemming := s 5 9 }.genomen = true ∧ { l with algemeneEis := some ⟨2, 3⟩ }.genomen = true ∧
    { l with ledenoproep := { dagenOproep := 6 } }.genomen = false ∧ { l with ledenoproep := { dagenInzageOfKennis := 4 } }.genomen = false ∧
    { l with ledenoproep := { voorstelVermeld := false } }.genomen = false ∧ { l with ledenoproep := { afschriftWoordelijk := false } }.genomen = false ∧
    { l with ledenoproep := { geschiktePlaats := false } }.genomen = false ∧ { l with ledenoproep := { inzageTotNaDag := false } }.genomen = false ∧
    { l with ledenoproep := { metAfdelingenOfAfgevaardigden := true } }.genomen = false ∧ { l with ledenoproep := { dagenOproep := 6 }, stemming := vol }.genomen = true ∧
    { l with ledenoproep := { dagenOproep := 6 }, stemming := { vol with voor := 9 } }.genomen = false ∧ { l with ledenoproep := { dagenOproep := 6 }, stemming := { vol with vertegenwoordigd := 9, voor := 9, uitgebracht := 9 } }.genomen = false ∧
    { nv with aandeelhoudersoproep := { tegelijkNeergelegd := false } }.genomen = false ∧ { nv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, stemming := vol }.genomen = true ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, stemming := vol }.genomen = false ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, allenStemmenIn := true, adviesMogelijk := true }.genomen = true ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, adviesMogelijk := true }.genomen = false ∧
    { bv with aandeelhoudersoproep := { tegelijkNeergelegd := false }, allenStemmenIn := true }.genomen = false := by decide +kernel

/-- **Beschermen de statuten één artikel met drie vierden en een ander met vier vijfden, dan is voor de fusie vier vijfden nodig.** Sluiten zij wijziging van een
artikel uit, dan moeten alle leden voor stemmen, ook wie er niet is; bij een gewone statutenwijziging is een unanieme voltallige vergadering genoeg. Blijft
het artikel na de fusie gelden, dan telt het niet. -/
theorem art2_317_lid3_grootste : let l := titel7Ledenbesluit; let v (voor : Nat) : Stemming := { voor, uitgebracht := 20, vertegenwoordigd := 9, geplaatst := 10 }
    let b (voor : Nat) (ps : List Titel7Statutenbepaling) : Titel7Besluit := { l with stemming := v voor, alleStemmen := 20, bepalingen := ps }
    (b 15 [⟨some ⟨3, 4⟩, false⟩]).genomen = true ∧ (b 14 [⟨some ⟨3, 4⟩, false⟩]).genomen = false ∧ (b 15 [⟨some ⟨3, 4⟩, false⟩, ⟨some ⟨4, 5⟩, false⟩]).genomen = false ∧
    (b 16 [⟨some ⟨3, 4⟩, false⟩, ⟨some ⟨4, 5⟩, false⟩]).genomen = true ∧ (b 15 [⟨some ⟨3, 4⟩, false⟩, ⟨some ⟨4, 5⟩, true⟩]).genomen = true ∧
    (b 20 [⟨none, false⟩]).genomen = true ∧ (b 19 [⟨none, false⟩]).genomen = false ∧ { b 20 [⟨none, false⟩] with alleStemmen := 21 }.genomen = false ∧ (b 14 [⟨none, true⟩]).genomen = true ∧
    { b 20 [⟨none, false⟩] with vorm := .stichting, alleStemmen := 21 }.genomen = true ∧ { b 15 [⟨some ⟨4, 5⟩, false⟩] with vorm := .stichting }.genomen = false ∧
    { b 20 [⟨none, false⟩] with alleStemmen := 0 }.genomen = false ∧
    { b 20 [⟨none, false⟩] with alleStemmen := 21, stemming := { voor := 20, uitgebracht := 20, vertegenwoordigd := 10, geplaatst := 10 } }.genomen = false ∧
    art2_43_besluit 20 20 true none .uitgesloten = true := by decide +kernel

/-- **Wat de statuten of de wet bij een statutenwijziging aan instemming en goedkeuring vragen, geldt ook bij een fusie.** Zegt de wet dat alle houders van
stemrechtloze aandelen moeten instemmen en doet een van hen dat niet, dan is er geen besluit; hetzelfde geldt als de federatie moet goedkeuren en nee zegt. -/
theorem art2_317_lid3_goedkeuring : let l := titel7Ledenbesluit; let bv : Titel7Besluit := { l with vorm := .beslotenVennootschap }
    { bv with instemmingen := [.andereInstemming true] }.genomen = true ∧ { bv with instemmingen := [.andereInstemming true, .andereInstemming false] }.genomen = false ∧
    { bv with instemmingen := [.stemrecht] }.genomen = false ∧ { l with goedkeuringen := [true] }.genomen = true ∧ { l with goedkeuringen := [true, false] }.genomen = false := by decide +kernel

/-- **Regelen de statuten de fusie zelf, dan gaat dat voor, maar alleen voor dat punt.** Een eigen gewone meerderheid vervangt de twee derden en de strengere eisen
per artikel; een goedkeuring die zij voor statutenwijziging eisen, blijft dan nodig. Een nv kan niet onder de volstrekte meerderheid. -/
theorem art2_317_lid4_eigenRegeling : let l := titel7Ledenbesluit; let s (voor : Nat) : Stemming := { voor, uitgebracht := 9, vertegenwoordigd := 9, geplaatst := 10 }
    let e : Titel7Besluit := { l with stemming := s 5, algemeneEis := some ⟨4, 5⟩, bepalingen := [⟨none, false⟩], eigen := { meerderheid := some ⟨1, 2⟩ } }
    e.genomen = true ∧ { e with eigen := {} }.genomen = false ∧ { e with stemming := s 4 }.genomen = false ∧ { e with goedkeuringen := [false] }.genomen = false ∧
    { e with goedkeuringen := [false], eigen := { e.eigen with goedkeuring := some [] } }.genomen = true ∧ { e with eigen := { e.eigen with goedkeuring := some [false] } }.genomen = false ∧
    { l with vorm := .beslotenVennootschap, instemmingen := [.andereInstemming false], eigen := { instemming := some [true] } }.genomen = true ∧
    { l with eigen := { instemming := some [false] } }.genomen = false ∧
    { l with ledenoproep := { dagenOproep := 6 }, eigen := { voorbereiding := some true } }.genomen = true ∧ { l with eigen := { voorbereiding := some false } }.genomen = false ∧
    { l with vorm := .naamlozeVennootschap, eigen := { voorbereiding := some false } }.genomen = false ∧ { l with vorm := .beslotenVennootschap, eigen := { voorbereiding := some false } }.genomen = false ∧
    { l with vorm := .stichting, eigen := { voorbereiding := some false } }.genomen = false ∧
    { l with vorm := .naamlozeVennootschap, stemming := s 4, eigen := { meerderheid := some ⟨1, 3⟩ } }.genomen = false := by decide +kernel

/-- **Een beleggingsfonds kan zijn fusie niet achter vier vijfden van de stemmen verschansen**: drie vierden is genoeg, ook als de statuten alle stemmen eisen.
Eisen zij minder, dan telt dat. Het deel geldt van de uitgebrachte stemmen. -/
theorem art2_317_lid6_beleggingsfonds : let v (voor : Nat) : Stemming := { voor, uitgebracht := 20, vertegenwoordigd := 9, geplaatst := 10 }; let p := some (Titel7Meerderheid.mk 3 4)
    let b (voor : Nat) (ps : List Titel7Statutenbepaling) : Titel7Besluit := { titel7Ledenbesluit with vorm := .naamlozeVennootschap, stemming := v voor, alleStemmen := 30, bepalingen := ps }
    (b 15 [⟨some ⟨4, 5⟩, false⟩]).genomen = false ∧ (b 15 [⟨some ⟨4, 5⟩, false⟩]).genomen p = true ∧ (b 14 [⟨some ⟨4, 5⟩, false⟩]).genomen p = false ∧
    (b 15 [⟨none, false⟩]).genomen p = true ∧ (b 14 [⟨none, false⟩]).genomen p = false ∧ (b 14 [⟨some ⟨2, 3⟩, false⟩]).genomen p = true ∧
    { b 15 [] with algemeneEis := some ⟨4, 5⟩ }.genomen p = true ∧ { b 15 [] with algemeneEis := some ⟨4, 5⟩ }.genomen = false ∧
    (Titel7Meerderheid.mk 0 1).gehaald none { voor := 0, uitgebracht := 0 } = false := by decide +kernel

/-- **Het besluit mag niets aan het voorstel veranderen en niet te vroeg komen.** In een vereniging kan het bestuur het niet nemen. In een stichting doet dat wie de
statuten mag wijzigen, en het bestuur alleen als niemand dat mag. -/
theorem art2_317_lid1_2_besluit : let d := some (Datum.nr ⟨2026, 9, 1⟩); let l := titel7Ledenbesluit
    let st : Titel7Besluit := { l with vorm := .stichting, door := .bestuur }
    l.inOrde d = true ∧ { l with op := Datum.nr ⟨2026, 10, 1⟩ }.inOrde d = false ∧ l.inOrde none = false ∧ { l with voorstel := ["artikel 1"], inhoud := ["artikel 2"] }.inOrde d = false ∧
    { l with stemming := { l.stemming with voor := 5 } }.inOrde d = false ∧
    { l with door := .bestuur }.inOrde d = false ∧ st.inOrde d = true ∧ { st with magStatutenWijzigen := some .ander }.inOrde d = false ∧
    { st with magStatutenWijzigen := some .ander, door := .ander }.inOrde d = true ∧ { st with door := .algemeneVergadering }.inOrde d = false ∧
    { l with bepalingen := [⟨none, false⟩] }.inOrde d = false ∧ { l with bepalingen := [⟨none, false⟩] }.inOrde d (some ⟨2, 3⟩) = true := by decide +kernel

/-- **Een stichting die haar doel niet mag wijzigen, moet voor een fusie naar de rechter.** Die houdt haar tegen als de fusie tegen haar belang is. Een vereniging
hoeft nooit. -/
theorem art2_317_lid5_rechter (b : Bool) : titel7RechtbankNodig .stichting false = true ∧ titel7RechtbankNodig .stichting true = false ∧ titel7RechtbankNodig .vereniging b = false ∧
    titel7RechtbankKeurtGoed true false = true ∧ titel7RechtbankKeurtGoed true true = false ∧ titel7RechtbankKeurtGoed false b = false := by cases b <;> decide

/-! ## De akte (art. 2:316 lid 4 en 2:318) -/

/-- Art. 2:316 lid 4: "Indien tijdig verzet is gedaan", de dag vanaf wanneer alle verzet is ingetrokken of uitvoerbaar is opgeheven: de laatste telt. Dag 0: er is
geen tijdig verzet. `none`: er loopt er nog een. -/
@[artikel "2:316" 4]
def titel7VerzetVoorbij (aangekondigd : Dag) (verzetten : List Titel7Verzet) (maanden : Nat := 1) : Option Dag :=
  ((verzetten.filter (·.tijdig (some aangekondigd) maanden)).map (·.stand.vrijOp)).foldr (fun v m => v.bind fun v => m.map (max v)) (some 0)

/-- Art. 2:318 lid 1, tweede zin: de laatste dag voor de akte: "binnen zes maanden na de aankondiging … of, indien dit als gevolg van gedaan verzet niet mag, binnen
een maand na intrekking of nadat de opheffing van het verzet uitvoerbaar is geworden". Zes maanden schuiven niet door bij een weekend (art. 4 Algemene termijnenwet). -/
@[artikel "2:318" 1]
def titel7AkteUiterlijk (aangekondigd : Dag) (verzetten : List Titel7Verzet) : Option Dag :=
  (titel7VerzetVoorbij aangekondigd verzetten).bind fun voorbij => (AlgemeneTermijnenwet.einddag aangekondigd (.maanden 6)).bind fun zes =>
    if zes < voorbij then AlgemeneTermijnenwet.einddag voorbij (.maanden 1) else some zes

/-- Art. 2:316 lid 4 en 2:318 lid 1, tweede zin: de akte mag op dag `op` worden verleden. Dat er eerst een besluit moet zijn, staat in `Titel7Besluit.inOrde`. -/
@[artikel "2:316" 4, artikel "2:318" 1]
def titel7AkteMag (aangekondigd : Option Dag) (verzetten : List Titel7Verzet) (op : Dag) : Bool :=
  aangekondigd.any fun a => (titel7VerzetVoorbij a verzetten).any (· ≤ op) && (titel7AkteUiterlijk a verzetten).any (op ≤ ·)

/-- Art. 2:318 lid 1, eerste zin: de fusie "wordt van kracht met ingang van de dag na die waarop de akte is verleden". -/
@[artikel "2:318" 1]
def titel7VanKracht (akteOp : Dag) : Dag := akteOp + 1

/-- **Na de aankondiging van 1 september 2026 kan de akte tot en met 1 maart 2027.** Loopt er nog verzet, dan kan zij niet. Wordt dat op 10 maart ingetrokken, dan
kan zij vanaf die dag tot en met 12 april (10 april is een zaterdag). Verzet dat eerder is ingetrokken, geeft geen extra tijd, en te laat verzet houdt niets tegen. -/
theorem art2_318_lid1_zesMaanden : let a := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2027, 3, 1⟩; let v (s : Titel7Verzetstand) : Titel7Verzet := { ingediend := a + 10, stand := s }
    let tien := Datum.nr ⟨2027, 3, 10⟩
    titel7AkteMag (some a) [] eind = true ∧ titel7AkteMag (some a) [] (eind + 1) = false ∧ titel7AkteMag none [] eind = false ∧ titel7AkteMag (some a) [v .loopt] eind = false ∧
    titel7AkteMag (some a) [v (.ingetrokken tien)] (tien - 1) = false ∧ titel7AkteMag (some a) [v (.ingetrokken tien)] tien = true ∧
    titel7AkteMag (some a) [v (.ingetrokken tien)] (Datum.nr ⟨2027, 4, 12⟩) = true ∧ titel7AkteMag (some a) [v (.ingetrokken tien)] (Datum.nr ⟨2027, 4, 13⟩) = false ∧
    titel7AkteMag (some a) [v (.opgeheven tien)] tien = true ∧ titel7AkteMag (some a) [v (.ingetrokken tien), v .loopt] tien = false ∧ titel7AkteMag (some a) [v .loopt, v (.ingetrokken tien)] tien = false ∧
    titel7AkteMag (some a) [v (.ingetrokken (a + 40)), v (.opgeheven tien)] (tien - 1) = false ∧
    titel7AkteMag (some a) [v (.ingetrokken eind)] eind = true ∧ titel7AkteMag (some a) [v (.ingetrokken eind)] (eind + 1) = false ∧
    titel7AkteMag (some a) [{ v .loopt with ingediend := a + 40 }] eind = true ∧ titel7VerzetVoorbij a [{ v .loopt with ingediend := a + 40 }] 3 = none ∧
    titel7AkteUiterlijk (Datum.nr ⟨2027, 8, 31⟩) [] = some (Datum.nr ⟨2028, 2, 29⟩) ∧ titel7VanKracht (Datum.nr ⟨2026, 12, 31⟩) = Datum.nr ⟨2027, 1, 1⟩ := by decide +kernel

/-- De verklaring van de notaris bij de akte. -/
@[artikel "2:318" 2]
structure Titel7Notarisverklaring where
  aanDeVoetVanDeAkte : Bool := true
  /-- "dat hem is gebleken dat de vormvoorschriften in acht zijn genomen voor alle besluiten" die de wet en de statuten eisen. -/
  vormvoorschriftenBesluiten : Bool := true
  /-- "en dat voor het overige de … gegeven voorschriften zijn nageleefd". -/
  overigeVoorschriften : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:318 lid 2: de verklaring staat aan de voet van de akte en bevat beide delen. -/
@[artikel "2:318" 2]
def Titel7Notarisverklaring.volledig (v : Titel7Notarisverklaring) : Bool := v.aanDeVoetVanDeAkte && v.vormvoorschriftenBesluiten && v.overigeVoorschriften

/-- Art. 2:318 lid 3: de fusie is "binnen acht dagen na het verlijden" in het handelsregister ingeschreven, en "Daarbij" is een afschrift van de akte met de
verklaring van de notaris neergelegd. -/
@[artikel "2:318" 3]
def titel7Ingeschreven (akteOp : Dag) (ingeschrevenOp : Option Dag) (afschriftAkte metVerklaring : Bool) : Bool :=
  binnenTermijn akteOp (.dagen 8) ingeschrevenOp && afschriftAkte && metVerklaring

/-- Een ander openbaar register dan het handelsregister. -/
@[artikel "2:318" 4]
structure Titel7Register where
  overgangInschrijfbaar : Bool := false
  fusieInschrijfbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:318 lid 4: wat "binnen een maand" moet: opgave aan elk ander register "waarin overgang van rechten of de fusie kan worden ingeschreven", en bij een
registergoed (art. 3:10) de stukken aanbieden aan de bewaarder. Uitkomst: (opgave nodig, stukken aanbieden, laatste dag). -/
@[artikel "2:318" 4]
def titel7AndereRegisters (r : Titel7Register) (overgegaan : List Goed) (akteOp : Dag) : Bool × Bool × Option Dag :=
  (r.overgangInschrijfbaar || r.fusieInschrijfbaar, overgegaan.any (·.registergoed), AlgemeneTermijnenwet.einddag (titel7VanKracht akteOp) (.maanden 1))

/-- **De verkrijger van een bedrijfspand meldt de fusie op tijd bij het handelsregister en het Kadaster.** Na een akte van 1 september 2026 kan de inschrijving tot en
met 9 september, met een afschrift; het pand moet voor 3 oktober worden aangeboden, dat is uiterlijk op 2 oktober. Zonder registergoed hoeft dat laatste niet. -/
theorem art2_318_lid3_4_registers : let d := Datum.nr ⟨2026, 9, 1⟩
    titel7Ingeschreven d (some (Datum.nr ⟨2026, 9, 9⟩)) true true = true ∧ titel7Ingeschreven d (some (Datum.nr ⟨2026, 9, 10⟩)) true true = false ∧ titel7Ingeschreven d none true true = false ∧
    titel7Ingeschreven d (some d) false true = false ∧ titel7Ingeschreven d (some d) true false = false ∧
    titel7AndereRegisters { overgangInschrijfbaar := true } [.vordering .opNaam, .zaak {} true] d = (true, true, some (Datum.nr ⟨2026, 10, 2⟩)) ∧
    (titel7AndereRegisters { fusieInschrijfbaar := true } [.vordering .opNaam] d).1 = true ∧ (titel7AndereRegisters {} [.vordering .opNaam] d).1 = false ∧
    (titel7AndereRegisters {} [.vordering .opNaam] d).2.1 = false := by decide +kernel

/-! ## Gevolgen voor cijfers en contracten (art. 2:321 lid 3 en 4 en 2:322) -/

/-- Art. 2:321 lid 3: activa en passiva waarvan de waarde in de eerste verantwoording van de verkrijger verschilt van die in de laatste van de verdwijnende
rechtspersoon, moeten worden toegelicht. Per post: naam, laatste waarde en eerste waarde. -/
@[artikel "2:321" 3]
def titel7ToeTeLichtenVerschillen (posten : List (String × Int × Int)) : List String := (posten.filter fun (_, laatste, eerste) => laatste != eerste).map (·.1)

/-- Art. 2:321 lid 4: de wettelijke reserves die de verkrijger moet vormen: wat de verdwijnende rechtspersonen moesten aanhouden, "tenzij de wettelijke grond … is
vervallen". Per reserve: het bedrag, en of de grond is vervallen. -/
@[artikel "2:321" 4]
def titel7WettelijkeReserves (reserves : List (Nat × Bool)) : Nat := ((reserves.filter (!·.2)).map (·.1)).sum

/-- **Een hogere én een lagere waarde vragen uitleg, een gelijke niet. Een reserve verdwijnt niet door de fusie**, maar wel als haar grond wegvalt. -/
theorem art2_321_lid3_4_cijfers : titel7ToeTeLichtenVerschillen [("pand", 100, 120), ("voorraad", 50, 50), ("machines", 30, 20)] = ["pand", "machines"] ∧
    titel7WettelijkeReserves [(40, false), (25, true), (10, false)] = 50 := by decide

/-- Een overeenkomst van een partij bij de fusie, en een vordering om haar te wijzigen of te ontbinden. -/
@[artikel "2:322" 1, artikel "2:322" 2]
structure Titel7Overeenkomst where
  /-- De overeenkomst is van "een fuserende rechtspersoon". -/
  vanPartij : Bool := true
  /-- Zij behoort "ten gevolge van de fusie … naar maatstaven van redelijkheid en billijkheid niet ongewijzigd in stand" te blijven (oordeel). -/
  nietOngewijzigd : Bool
  doorFusie : Bool := true
  /-- De vordering is van een partij bij de overeenkomst. -/
  doorContractpartij : Bool := true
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
theorem art2_322_zesMaanden : let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let o : Titel7Overeenkomst := { nietOngewijzigd := true, gevorderdOp := e, akteNeergelegd := [some d] }
    o.toewijsbaar = true ∧ { o with gevorderdOp := e + 1 }.toewijsbaar = false ∧ { o with gevorderdOp := e + 1, akteNeergelegd := [some d, some (d + 30)] }.toewijsbaar = true ∧
    { o with gevorderdOp := e + 1, akteNeergelegd := [some d, none] }.toewijsbaar = true ∧ { o with gevorderdOp := e + 1, akteNeergelegd := [] }.toewijsbaar = true ∧
    { o with nietOngewijzigd := false }.toewijsbaar = false ∧ { o with vanPartij := false }.toewijsbaar = false ∧ { o with doorFusie := false }.toewijsbaar = false ∧
    { o with doorContractpartij := false }.toewijsbaar = false ∧
    o.gevolg (e + 90) none 500 = some (e + 90, 500) ∧ o.gevolg (e + 90) (some d) 500 = some (d, 500) ∧ { o with nietOngewijzigd := false }.gevolg (e + 90) none 500 = none := by decide +kernel

/-! ## Vernietiging (art. 2:323) -/

/-- De gronden waarop de rechter de fusie "alleen" kan vernietigen. -/
@[artikel "2:323" 1]
inductive Titel7Vernietigingsgrond where
  /-- a: "geen authentiek geschrift". -/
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
  vorm : Rechtsvorm
  door : Ontbindingsorgaan
  gebreken : Besluitgebreken := {}
  /-- Er ontbreekt iets waardoor het besluit nog niet werkt, zoals een vereiste goedkeuring. -/
  nogNietVanKracht : Bool := false

/-- Art. 2:323 lid 1 onder c: "nietigheid, het niet van kracht zijn of een grond tot vernietiging" (art. 2:14 en 2:15) van een "besluit van de algemene vergadering of, in
een stichting, van het bestuur". Besluiten van een ander orgaan noemt de tekst niet. -/
@[artikel "2:323" 1]
def Titel7BeoordeeldBesluit.grond (b : Titel7BeoordeeldBesluit) : Bool :=
  (b.door == .algemeneVergadering || (b.vorm == .stichting && b.door == .bestuur)) && (b.gebreken.geldigheid != .geldig || b.nogNietVanKracht)

/-- Hoe de fusie tot stand kwam. -/
@[artikel "2:323" 1]
structure Titel7Totstandkoming where
  /-- De akte als geschrift (art. 156 Wetboek van Burgerlijke Rechtsvordering). -/
  akte : WetboekVanBurgerlijkeRechtsvordering.Geschrift
  akteOp : Dag
  toestanden : List Titel7Toestand
  aangekondigd : Dag
  verzetten : List Titel7Verzet := []
  verklaring : Titel7Notarisverklaring := {}
  besluiten : List Titel7BeoordeeldBesluit
  /-- Per stichting: kunnen alle bepalingen van haar statuten worden gewijzigd, en keurde de rechtbank het besluit goed? -/
  stichtingen : List (Bool × Bool) := []

/-- Art. 2:323 lid 1: de gronden die zich hier voordoen. Wat hier niet staat, zoals een akte na de zes maanden van art. 2:318 lid 1, is geen grond. -/
@[artikel "2:323" 1]
def Titel7Totstandkoming.gronden (t : Titel7Totstandkoming) : List Titel7Vernietigingsgrond :=
  [(.geenAuthentiekeAkte, t.akte.akte != some .authentiek),
   (.uitgekeerdNaOntbinding, t.toestanden.any (·.uitgekeerdNaOntbinding)),
   (.insolventie, t.toestanden.any (·.insolvent)),
   (.akteTijdensVerzet, !(titel7VerzetVoorbij t.aangekondigd t.verzetten).any (· ≤ t.akteOp)),
   (.geenNotarisverklaring, !t.verklaring.volledig),
   (.besluitgebrek, t.besluiten.any (·.grond)),
   (.geenRechtbankgoedkeuring, t.stichtingen.any fun (wijzigbaar, goedgekeurd) => titel7RechtbankNodig .stichting wijzigbaar && !goedgekeurd)].filterMap
    fun (g, doetZichVoor) => if doetZichVoor then some g else none

/-- Een fusie zonder gebreken: de akte is van 2 oktober 2026, na een aankondiging op 1 september. -/
def titel7Gaaf : Titel7Totstandkoming :=
  { akte := { ondertekend := true, bestemdTotBewijs := true, vereisteVorm := true, bevoegdOpgemaakt := true }, akteOp := Datum.nr ⟨2026, 10, 2⟩, aangekondigd := Datum.nr ⟨2026, 9, 1⟩,
    toestanden := [{}, {}], besluiten := [⟨.beslotenVennootschap, .algemeneVergadering, {}, false⟩] }

/-- **Elke fout uit de lijst is een grond, en een andere niet.** Een te laat verleden akte of een gebrekkig besluit van de raad van toezicht van een stichting staat er
niet in; een nietig, vernietigbaar of nog niet werkend besluit van de algemene vergadering wel. -/
theorem art2_323_lid1_lijst : let t := titel7Gaaf; let d := t.aangekondigd
    let b (v : Rechtsvorm) (door : Ontbindingsorgaan) (g : Besluitgebreken) (n : Bool) : Titel7Totstandkoming := { t with besluiten := [⟨v, door, g, n⟩] }
    t.gronden = [] ∧ { t with akteOp := Datum.nr ⟨2030, 1, 1⟩ }.gronden = [] ∧
    { t with akte := { t.akte with vereisteVorm := false } }.gronden = [.geenAuthentiekeAkte] ∧ { t with akte := { t.akte with bevoegdOpgemaakt := false } }.gronden = [.geenAuthentiekeAkte] ∧
    { t with toestanden := [{}, { ontbonden := true, uitkeringUitVereffening := true }] }.gronden = [.uitgekeerdNaOntbinding] ∧
    { t with toestanden := [{}, { insolventie := .surseance }] }.gronden = [.insolventie] ∧ { t with verzetten := [{ ingediend := d + 5 }] }.gronden = [.akteTijdensVerzet] ∧
    { t with verzetten := [{ ingediend := d + 5, stand := .ingetrokken t.akteOp }] }.gronden = [] ∧ { t with verzetten := [{ ingediend := d + 5, stand := .ingetrokken (t.akteOp + 1) }] }.gronden = [.akteTijdensVerzet] ∧
    { t with verklaring := { aanDeVoetVanDeAkte := false } }.gronden = [.geenNotarisverklaring] ∧ { t with verklaring := { vormvoorschriftenBesluiten := false } }.gronden = [.geenNotarisverklaring] ∧
    { t with verklaring := { overigeVoorschriften := false } }.gronden = [.geenNotarisverklaring] ∧
    (b .vereniging .algemeneVergadering { totstandkomingsgebrek := true } false).gronden = [.besluitgebrek] ∧ (b .vereniging .algemeneVergadering { materieleStrijdMetWetOfStatuten := true } false).gronden = [.besluitgebrek] ∧
    (b .vereniging .algemeneVergadering {} true).gronden = [.besluitgebrek] ∧ (b .stichting .bestuur {} true).gronden = [.besluitgebrek] ∧
    (b .stichting .ander {} true).gronden = [] ∧ (b .beslotenVennootschap .bestuur {} true).gronden = [] ∧
    { t with besluiten := t.besluiten ++ [Titel7BeoordeeldBesluit.mk .beslotenVennootschap .algemeneVergadering {} true] }.gronden = [.besluitgebrek] ∧
    { t with stichtingen := [(true, false), (false, true)] }.gronden = [] ∧ { t with stichtingen := [(true, false), (false, false)] }.gronden = [.geenRechtbankgoedkeuring] := by decide +kernel

/-- Wie de vernietiging vordert. -/
@[artikel "2:323" 2]
inductive Titel7Eiser where
  | lid | aandeelhouder | bestuurder | andereBelanghebbende | buitenstaander
  deriving DecidableEq, Repr

/-- Een vordering tot vernietiging. -/
@[artikel "2:323" 2, artikel "2:323" 3, artikel "2:323" 4]
structure Titel7Vernietigingsvordering where
  gronden : List Titel7Vernietigingsgrond
  eiser : Titel7Eiser := .aandeelhouder
  /-- Bij "de rechter van de woonplaats van de verkrijgende rechtspersoon" (bij splitsing: de gesplitste). -/
  rechterWoonplaats : Bool := true
  /-- "op vordering tegen de rechtspersoon" (bij splitsing: alle overgebleven rechtspersonen). -/
  tegenRechtspersoon : Bool := true
  ingesteldOp : Dag
  /-- De dag waarop de akte bij het handelsregister is neergelegd (bij splitsing: per woonplaats). -/
  akteNeergelegd : List (Option Dag)
  /-- De dag waarop het verzuim is hersteld. -/
  hersteldOp : Option Dag := none
  /-- Lid 4 onder a: de laatste dag van het tijdvak dat de rechter voor herstel gaf. -/
  hersteltijdvakTot : Option Dag := none
  /-- Lid 4 onder b: "de reeds ingetreden gevolgen … bezwaarlijk ongedaan kunnen worden gemaakt". -/
  bezwaarlijkOngedaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:323 lid 3: de bevoegdheid om te vorderen is vervallen: "door herstel van het verzuim of door verloop van zes maanden na de nederlegging van de akte". -/
@[artikel "2:323" 3]
def Titel7Vernietigingsvordering.vervallen (v : Titel7Vernietigingsvordering) : Bool :=
  v.hersteldOp.any (· ≤ v.ingesteldOp) || titel7ZesMaandenVerlopen v.akteNeergelegd v.ingesteldOp

/-- Art. 2:323 lid 4: de fusie wordt toch niet vernietigd: hersteld in het tijdvak van de rechter, of bezwaarlijk ongedaan te maken. -/
@[artikel "2:323" 4]
def Titel7Vernietigingsvordering.gespaard (v : Titel7Vernietigingsvordering) : Bool :=
  (v.hersteldOp.any fun h => v.hersteltijdvakTot.any (h ≤ ·)) || v.bezwaarlijkOngedaan

/-- Art. 2:323 lid 1–4: de rechter vernietigt de fusie. "Een niet door de rechter vernietigde fusie is geldig" (lid 2), welk gebrek er ook is. -/
@[artikel "2:323" 1, artikel "2:323" 2, artikel "2:323" 3, artikel "2:323" 4]
def Titel7Vernietigingsvordering.vernietigt (v : Titel7Vernietigingsvordering) : Bool :=
  !v.gronden.isEmpty && v.eiser != .buitenstaander && v.rechterWoonplaats && v.tegenRechtspersoon && !v.vervallen && !v.gespaard

/-- Art. 2:323 lid 2, tweede zin: of de fusie geldt, hangt alleen af van een vonnis dat haar vernietigt. -/
@[artikel "2:323" 2]
def titel7Geldig (vorderingen : List Titel7Vernietigingsvordering) : Bool := vorderingen.all (!·.vernietigt)

/-- **Zonder vonnis blijft elke fusie overeind**, en na zes maanden kan niemand er meer aan komen: is de akte op 31 augustus 2027 neergelegd, dan is 29 februari 2028
de laatste dag. Herstel voor de vordering, herstel in het tijdvak van de rechter en gevolgen die niet meer zijn terug te draaien, redden de fusie. -/
theorem art2_323_lid2_4_vonnis : let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩
    let v : Titel7Vernietigingsvordering := { gronden := [.insolventie], ingesteldOp := e, akteNeergelegd := [some d] }
    titel7Geldig [] = true ∧ titel7Geldig [v] = false ∧ titel7Geldig [{ v with ingesteldOp := e + 1 }] = true ∧ titel7Geldig [{ v with ingesteldOp := e + 1 }, v] = false ∧
    { v with ingesteldOp := e + 1, akteNeergelegd := [none] }.vernietigt = true ∧ { v with gronden := [] }.vernietigt = false ∧
    { v with eiser := .buitenstaander }.vernietigt = false ∧ [Titel7Eiser.lid, .aandeelhouder, .bestuurder, .andereBelanghebbende].all (fun x => { v with eiser := x }.vernietigt) = true ∧
    { v with rechterWoonplaats := false }.vernietigt = false ∧ { v with tegenRechtspersoon := false }.vernietigt = false ∧
    { v with hersteldOp := some e }.vernietigt = false ∧ { v with hersteldOp := some (e + 1) }.vernietigt = true ∧
    { v with hersteldOp := some (e + 20), hersteltijdvakTot := some (e + 20) }.vernietigt = false ∧ { v with hersteldOp := some (e + 21), hersteltijdvakTot := some (e + 20) }.vernietigt = true ∧
    { v with hersteltijdvakTot := some (e + 20) }.vernietigt = true ∧ { v with bezwaarlijkOngedaan := true }.vernietigt = false := by decide +kernel

/-- Art. 2:323 lid 5, eerste zin: "vernietigt de rechter de fusie niet, dan kan de rechter de rechtspersoon veroordelen tot vergoeding van de schade" die de eiser leed
"door een verzuim dat tot vernietiging had kunnen leiden". Uitkomst: wat hij ten hoogste kan toewijzen. -/
@[artikel "2:323" 5]
def titel7Schadevergoeding (v : Titel7Vernietigingsvordering) (schadeDoorVerzuim : Nat) : Nat := if v.gronden.isEmpty || v.vernietigt then 0 else schadeDoorVerzuim

/-- Art. 2:323 lid 5, tweede zin: wat de rechtspersoon daarvan kan verhalen: alles "op de schuldigen aan het verzuim en, tot ten hoogste het genoten voordeel, op degenen
die door het verzuim zijn bevoordeeld". -/
@[artikel "2:323" 5]
def titel7Verhaal (betaald : Nat) (schuldig : Bool) (genotenVoordeel : Nat) : Nat := if schuldig then betaald else min betaald genotenVoordeel

/-- **Is de fusie niet meer terug te draaien, dan krijgt de eiser geld in plaats van vernietiging.** De schuldige bestuurder kan voor alles opdraaien, wie alleen
voordeel had tot dat voordeel. -/
theorem art2_323_lid5_schade : let v : Titel7Vernietigingsvordering := { gronden := [.insolventie], ingesteldOp := 10, akteNeergelegd := [none] }
    titel7Schadevergoeding v 500 = 0 ∧ titel7Schadevergoeding { v with bezwaarlijkOngedaan := true } 500 = 500 ∧ titel7Schadevergoeding { v with gronden := [] } 500 = 0 ∧
    titel7Verhaal 500 true 200 = 500 ∧ titel7Verhaal 500 false 200 = 200 ∧ titel7Verhaal 500 false 900 = 500 ∧ titel7Verhaal 500 false 0 = 0 := by decide

/-- Art. 2:323 lid 6: de griffier die de vernietiging laat inschrijven: die "van het gerecht waar de vordering laatstelijk aanhangig was". `gerechten`: het eerste eerst. -/
@[artikel "2:323" 6]
def titel7GriffierVan (vernietigd : Bool) (gerechten : List String) : Option String := if vernietigd then gerechten.getLast? else none

/-- Art. 2:323 lid 7: de verbintenis is "ontstaan na de fusie en voordat de vernietiging in het handelsregister is ingeschreven". Zij is ontstaan op dag `op`. -/
@[artikel "2:323" 7]
def titel7Tussentijds (vanKracht : Dag) (vernietigingIngeschreven : Option Dag) (op : Dag) : Bool := decide (vanKracht ≤ op) && vernietigingIngeschreven.all (op < ·)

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

/-- **Vernietigt het hof een fusie, dan schrijft de griffier van het hof dat in, en daarna kan niemand er meer tegen op.** Een vonnis over een gewoon besluit kan nog door
derdenverzet onderuit gaan (art. 2:16 lid 1), dit vonnis niet. Een schuld van de dag van inschrijving zelf valt buiten de tussentijd. -/
theorem art2_323_lid6_8_hof (m : Titel7Rechtsmiddel) (d : Dag) : titel7GriffierVan true ["rechtbank", "hof"] = some "hof" ∧ titel7GriffierVan false ["rechtbank"] = none ∧
    titel7Uitspraak true m = (true, false) ∧ titel7Uitspraak false .beroep = (false, true) ∧ titel7Uitspraak false .derdenverzet = (false, false) ∧ titel7Uitspraak false .herroeping = (false, false) ∧
    (art2_16_binding true true false true false).1 = false ∧
    titel7Tussentijds d (some (d + 9)) d = true ∧ titel7Tussentijds (d + 1) (some (d + 9)) d = false ∧ titel7Tussentijds d (some (d + 9)) (d + 9) = false ∧
    titel7Tussentijds d (some (d + 9)) (d + 8) = true ∧ titel7Tussentijds d none (d + 9) = true := by
  cases m <;> simp [titel7GriffierVan, titel7Uitspraak, art2_16_binding, titel7Tussentijds] <;> decide

end Wetgeving.BurgerlijkWetboek
