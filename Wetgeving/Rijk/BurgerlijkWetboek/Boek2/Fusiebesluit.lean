import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.HerstructureringBesluit

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 2: fusie, van stukken tot vernietiging (art. 2:314–2:318 en 2:323)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Hier staat hoe de gedeelde regels van `Herstructurering.lean` en `HerstructureringBesluit.lean` voor een fusie gelden, met wat alleen in afdeling 2 staat: de
instemming van art. 2:315 lid 3, het plafond voor beleggingsfondsen van art. 2:317 lid 6 en de hoofdelijkheid van art. 2:323 lid 7. De gekozen lezingen staan in
de koppen van die bestanden.

Gekozen lezingen, met de andere erbij.
- Art. 2:315 lid 3: zet alleen lid 1 opzij. Stemmen alle leden of aandeelhouders in, dan vervalt de plicht jegens hen en de andere partijen, maar een stichting moet de goedkeurders van lid 2 nog
  steeds inlichten: die hebben niet ingestemd. Andere lezing: lid 2 zegt alleen voor wie de plicht van lid 1 bij een stichting geldt, en valt met lid 1 weg.
- Art. 2:317 lid 6: eisen de statuten van een icbe meer dan drie vierden, dan is drie vierden genoeg. Andere lezing: die statutaire eis geldt dan helemaal niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De stukken en het nieuws (art. 2:314 en 2:315) -/

/-- De partijen met hun nummer en rechtsvorm. -/
def Fusie.partijvormen (f : Fusie) : List (Nat × Rechtsvorm) := f.partijen.map fun p => (p.nummer, p.vorm)

/-- Art. 2:314 lid 1 en 2: "Elke te fuseren rechtspersoon" heeft op dag `op` in deze ronde alles neergelegd, met de stukken van alle partijen, de `toelichtingen` van deze partijen en met verse cijfers. Zonder dit kan de akte niet
(`Fusietraject.akteMag`); voor de termijnen is het voorstel genoeg (`titel7AllenAangekondigd`). -/
@[artikel "2:314" 1, artikel "2:314" 2]
def Fusie.stukkenNeergelegd (f : Fusie) (ronde : List Titel7Ronde) (toelichtingen : List Nat) (op : Dag) : Bool := titel7StukkenLiggen f.partijvormen ronde toelichtingen op

/-- Art. 2:314 lid 2, tweede zin: iemand die bij rechtspersoon `van` hoort (`titel7InzageBij`), kan de stukken op het adres van rechtspersoon `bij` inzien op dag `op`. Alleen bij de verkrijger liggen zij
na de fusie nog zes maanden, ook als hij nieuw is opgericht; zijn adres bestaat pas vanaf de fusie. Bij een stichting is er geen inzage (lid 6). `groep`: een groepsmaatschappij die de aandelen toekent, telt
als partij en heeft ook de plichten van de verkrijger (art. 2:333a lid 3, `Fusie.groep`). -/
@[artikel "2:314" 2, artikel "2:314" 6]
def Fusie.inzage (f : Fusie) (bij van : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) (groep : Option Nat := none) : Bool :=
  let vanKracht := akteOp.map titel7VanKracht
  let verkrijgers := f.verkrijger.nummer :: groep.toList
  let adres := f.partijen.any (fun p => p.nummer == bij && p.vorm != .stichting) || groep == some bij || match f.verkrijger with
    | .nieuw n vorm => n == bij && vorm != .stichting && vanKracht.any (· ≤ op)
    | .partij _ => false
  adres && titel7InzageBij van bij verkrijgers (f.partijen.map (·.nummer) ++ groep.toList) vanKracht op && wie.mag kring neergelegd (verkrijgers.contains bij) vanKracht op

/-- Art. 2:314 lid 4, tweede zin: inzage in het advies van de werknemers van partij `p`: "De tweede tot en met de vijfde zin van lid 2 zijn van overeenkomstige toepassing". Het ligt op het adres van `p`, en na de
fusie op dat van de verkrijger. -/
@[artikel "2:314" 4, artikel "2:314" 6]
def Fusie.adviesinzage (f : Fusie) (a : Titel7Adviseur) (concern : Concern) (p : Fusiepartij) (schriftelijk : Bool) (ontvangen voorstelNeergelegd : Dag) (bij van : Nat) (wie : Titel7Inzager)
    (kring : List Titel7Inzager) (akteOp : Option Dag) (op : Dag) (groep : Option Nat := none) : Bool :=
  (bij == p.nummer || akteOp.any (titel7VanKracht · ≤ op)) && (a.neerleggenOp concern p.nummer p.vorm schriftelijk ontvangen voorstelNeergelegd).any fun d => f.inzage bij van wie kring d akteOp op groep

/-- Art. 2:315: wie het bestuur van partij `p` over belangrijk nieuws inlicht. Lid 3: stemmen alle leden of aandeelhouders van de partijen daarmee in, dan blijft alleen de plicht van een stichting jegens haar
goedkeurders over (lid 2). `instemmers`: wie instemde. -/
@[artikel "2:315" 1, artikel "2:315" 2, artikel "2:315" 3]
def Fusie.inTeLichten (f : Fusie) (p : Fusiepartij) (instemmers : List Nat) (naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting : Bool) : List Titel7Ontvanger :=
  let allen := titel7InTeLichten p.vorm ((f.partijen.filter (·.nummer != p.nummer)).map (·.nummer)) naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting
  if fusieAllenStemmenIn f.partijen instemmers then allen.filter (· == .statutaireGoedkeurders) else allen

/-- **Na een akte van 30 juni 2026 liggen de stukken bij de bv die blijft nog tot en met 31 december**, en bij de verdwenen bv tot en met de dag van de akte. Wie aandeelhouder van de verdwenen bv was, kan
daarna bij de verkrijger terecht. Bij een stichting is er niets in te zien. -/
theorem art2_314_lid2_perPartij : let f := fusieVoorbeeld; let n := Datum.nr ⟨2026, 4, 1⟩; let a := some (Datum.nr ⟨2026, 6, 30⟩); let lid := Titel7Inzager.lidOfAandeelhouder; let juli := Datum.nr ⟨2026, 7, 1⟩
    let st : Fusie := { partijen := [fusiePartij 1 .stichting [], fusiePartij 2 .stichting []], verkrijger := .partij 1 }
    f.inzage 1 1 lid [] n a (Datum.nr ⟨2026, 12, 31⟩) = true ∧ f.inzage 1 1 lid [] n a (Datum.nr ⟨2027, 1, 1⟩) = false ∧ f.inzage 2 2 lid [] n a (juli - 1) = true ∧
    f.inzage 2 2 lid [] n a juli = false ∧ f.inzage 1 2 lid [] n a (juli - 1) = false ∧ f.inzage 1 2 lid [] n a juli = true ∧ f.inzage 1 5 lid [] n a juli = false ∧
    f.inzage 7 7 lid [] n a n = false ∧ st.inzage 1 1 lid [] n a n = false := by decide +kernel

/-- **Richten twee bv's samen een nieuwe op, dan liggen de stukken na de fusie nog zes maanden bij die nieuwe bv**, voor de aandeelhouders van allebei. Voor de fusie bestaat dat adres nog niet, en bij de twee oude is
er na de fusie niets meer. Een nieuwe stichting hoeft niets te laten zien. Zolang er geen akte is, is er geen
nieuwe bv, en ook niemand die daar terecht kan. -/
theorem art2_314_lid2_nieuweVerkrijger : let n := Datum.nr ⟨2026, 4, 1⟩; let a := some (Datum.nr ⟨2026, 6, 30⟩); let lid := Titel7Inzager.lidOfAandeelhouder; let juli := Datum.nr ⟨2026, 7, 1⟩
    let f (v : Rechtsvorm) : Fusie := { partijen := [fusiePartij 1 v [], fusiePartij 2 v []], verkrijger := .nieuw 3 v }; let g := f .beslotenVennootschap
    [1, 2, 3].all (fun van => g.inzage 3 van lid [] n a juli && g.inzage 3 van lid [] n a (Datum.nr ⟨2026, 12, 31⟩) && !g.inzage 3 van lid [] n a (Datum.nr ⟨2027, 1, 1⟩) && !g.inzage 3 van lid [] n a (juli - 1)) = true ∧
    g.inzage 3 7 lid [] n a juli = false ∧ g.inzage 1 1 lid [] n a (juli - 1) = true ∧ g.inzage 1 1 lid [] n a juli = false ∧ g.inzage 3 1 lid [] n none juli = false ∧ g.inzage 3 3 lid [] n none juli = false ∧ (f .stichting).inzage 3 1 lid [] n a juli = false := by decide +kernel

/-- **Ook het advies van de ondernemingsraad ligt er tot de fusie, en bij de verkrijger nog zes maanden erna.** Een aandeelhouder krijgt er een gratis afschrift van, op papier of als hij dat goedvindt elektronisch. Voor
ontvangst is er niets te zien, en een leverancier mag nooit kijken. Zolang er geen akte is, ligt het niet bij de verkrijger, ook niet voor diens eigen aandeelhouders. -/
theorem art2_314_lid4_inzage : let f := fusieVoorbeeld; let n := Datum.nr ⟨2026, 4, 1⟩; let a := some (Datum.nr ⟨2026, 6, 30⟩); let juli := Datum.nr ⟨2026, 7, 1⟩; let lid := Titel7Inzager.lidOfAandeelhouder
    let p : Fusiepartij := fusiePartij 2 .beslotenVennootschap [9]; let z (schriftelijk : Bool) (bij : Nat) (wie : Titel7Inzager) (op : Dag) := f.adviesinzage (.ondernemingsraad [2]) voorbeeldConcern p schriftelijk (n + 9) n bij 2 wie [] a op
    z true 2 lid (n + 9) = true ∧ z true 2 lid (n + 8) = false ∧ z true 2 lid (juli - 1) = true ∧ z true 2 lid juli = false ∧ z true 1 lid (juli - 1) = false ∧ z true 1 lid juli = true ∧
    z true 1 lid (Datum.nr ⟨2026, 12, 31⟩) = true ∧ z true 1 lid (Datum.nr ⟨2027, 1, 1⟩) = false ∧ z false 2 lid (n + 9) = false ∧ z true 2 .ander (n + 9) = false ∧
    lid.afschrift (z true 2 lid (n + 9)) false false = .opPapier ∧ lid.afschrift (z true 2 lid (n + 9)) true false = .papierOfElektronisch ∧ lid.afschrift (z true 2 lid (n + 8)) false false = .geen ∧
    lid.afschrift (z true 2 lid (n + 9)) false true = .geen ∧
    (let bij1 (akte : Option Dag) (op : Dag) := f.adviesinzage (.ondernemingsraad [2]) voorbeeldConcern p true (n + 9) n 1 1 lid [] akte op; bij1 none (n + 9) = false ∧ bij1 a (juli - 1) = false ∧ bij1 a juli = true) := by decide +kernel

/-- **Elke partij legt ook de stukken van de ander neer**; doet één van de twee dat niet, dan is het niet in orde. -/
theorem art2_314_lid1_elkePartij : let f := fusieVoorbeeld; let d := Datum.nr ⟨2026, 5, 1⟩; let r := titel7Voorbeeldronde; let n := (r 2 d).neerlegging
    let ligt (ps : List Titel7Ronde) := f.stukkenNeergelegd ps [1, 2] d
    ligt [r 1 d, r 2 d] = true ∧ ligt [r 1 d, { r 2 d with neerlegging := { n with opKantoor := [.voorstel, .toelichting 2] } }] = false ∧ ligt [r 1 d] = false := by decide +kernel

/-- **Stemmen alle aandeelhouders ermee in, dan hoeft het bestuur hen niet bij te praten**; één weigeraar is genoeg om dat wel te moeten. -/
theorem art2_315_lid3_instemming : let f := fusieVoorbeeld; let p : Fusiepartij := fusiePartij 2 .beslotenVennootschap [9]
    f.inTeLichten p [] true true true false = [.algemeneVergadering, .anderePartij 1] ∧ f.inTeLichten p [8, 9] true true true false = [] ∧
    f.inTeLichten p [9] true true true false = [.algemeneVergadering, .anderePartij 1] ∧ f.inTeLichten p [] true false true false = [] := by decide

/-- **Neemt een stichting haar eigen bv over, dan kan zij niet namens haar goedkeurders van nieuws afzien.** Als enige aandeelhouder van de bv stemt zij zelf in, en dan hoeft de bv niemand in te lichten. Wie volgens
haar statuten de fusie moet goedkeuren, hoort het nog wel. -/
theorem art2_315_lid2_goedkeurders : let st : Fusiepartij := fusiePartij 1 .stichting []; let bv : Fusiepartij := fusiePartij 2 .beslotenVennootschap [1]; let f : Fusie := { partijen := [st, bv], verkrijger := .partij 1 }
    f.inTeLichten st [1] true true true false = [.statutaireGoedkeurders] ∧ f.inTeLichten bv [1] true true true false = [] ∧ f.inTeLichten st [] true true true false = [.statutaireGoedkeurders, .anderePartij 2] ∧
    f.inTeLichten st [1] true false true false = [] := by decide

/-! ## Besluit en akte (art. 2:316–2:318) -/

/-- Art. 2:317 lid 6: is de rechtspersoon een icbe, dan "mogen de statuten voor het besluit tot fusie niet meer dan drie vierden van de uitgebrachte stemmen vereisen". -/
@[artikel "2:317" 6]
def art2_317_lid6_plafond (icbe : Bool) : Option Titel7Meerderheid := if icbe then some ⟨3, 4, false⟩ else none

vereist WetOpHetFinancieelToezicht art "1:1" voor art2_317_lid6_plafond omdat "art. 2:317 lid 6: wat een icbe is"

/-- De rechtbank en de statuten van een stichting (art. 2:317 lid 5). -/
@[artikel "2:317" 5]
structure Fusiestichting where
  alleBepalingenWijzigbaar : Bool := false
  /-- Het verzoek aan de rechtbank, als dat is gedaan. -/
  verzoek : Option Titel7Goedkeuringsverzoek := none
  deriving DecidableEq, Repr

/-- Het voorstel tot fusie, één voor alle partijen. -/
@[artikel "2:312" 1, artikel "2:317" 1]
structure Fusievoorstel where
  /-- Lid 2 onder d: in verband met de fusie krijgt een bestuurder, commissaris of andere betrokkene een voordeel. -/
  voordeelToegekend : Bool
  /-- Lid 2 onder e: de verkrijger zal een raad van commissarissen hebben. -/
  raadNaFusie : Bool
  /-- De partijen waarvan het bestuur het opstelde. -/
  opgesteldDoor : List Nat
  vermeldingen : List Fusievermelding
  /-- Per partij, in dezelfde volgorde. -/
  ondertekening : List Titel7Ondertekening
  /-- Wat er in staat, om er het besluit van elke partij mee te vergelijken. Een leeg voorstel is geen voorstel (`Titel7Besluit.inOrde`). -/
  inhoud : List String
  deriving DecidableEq, Repr

/-- De weg van voorstel tot akte. Een functie geeft per partij het antwoord. -/
@[artikel "2:316" 4, artikel "2:317" 1, artikel "2:318" 1]
structure Fusietraject where
  fusie : Fusie
  /-- Wie volgens de akte aandelen toekent. Doet er geen nv of bv mee, dan maakt dit niets uit (`Fusie.inEenHand` en `Fusie.groep`). -/
  toekenning : Fusietoekenning
  /-- Wat de houders van de partijen hebben en hoe, en wie hogerop de aandelen heeft (`Fusie.alleBezit`). -/
  concern : Concern
  voorstel : Fusievoorstel
  /-- De rondes van nederlegging en aankondiging, de oudste eerst (art. 2:314 lid 3 en 5). -/
  rondes : List (List Titel7Ronde)
  verzetten : List Titel7Verzet
  /-- De toelichting van elk bestuur, en wie ermee instemde dat zij vervalt (art. 2:313 lid 4). -/
  toelichting : Nat → Fusietoelichting := fun _ => {}
  zonderToelichting : List Nat := []
  besluit : Nat → Titel7Besluit
  icbe : Nat → Bool := fun _ => false
  stichting : Nat → Fusiestichting := fun _ => {}

/-- De dag waarop alle partijen van deze fusie hebben aangekondigd (art. 2:314 lid 3 en 5). -/
@[artikel "2:314" 3, artikel "2:314" 5]
def Fusietraject.aangekondigd (t : Fusietraject) : Option Dag := titel7Aangekondigd t.fusie.partijvormen t.rondes t.fusie.blad

/-- Art. 2:317 lid 5: de dag waarop de rechtbank de fusie van deze stichting goedkeurde. Gekozen lezing: een goedkeuring van voor de dag waarop het (laatste) voorstel bij het handelsregister ligt, gaat over een ander voorstel en telt niet. Andere lezing: zij blijft gelden als de wijziging klein is. -/
@[artikel "2:317" 5]
def Fusietraject.rechtbankGoedgekeurdOp (t : Fusietraject) (p : Fusiepartij) : Option Dag :=
  (titel7GoedgekeurdOp (t.stichting p.nummer).verzoek).filter fun d => ((t.rondes.getLast?.bind (titel7RondeVan · p.nummer)).bind (·.neerlegging.registerdag .voorstel)).any (· ≤ d)

/-- Art. 2:317 lid 1–6: deze partij besloot op dag `op` of eerder goed tot de fusie, over het voorstel dat voor alle partijen hetzelfde is, en de rechtbank keurde dat zo nodig op dag `op` of eerder goed. -/
@[artikel "2:317" 1, artikel "2:317" 2, artikel "2:317" 3, artikel "2:317" 5, artikel "2:317" 6]
def Fusietraject.besloten (t : Fusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let b := t.besluit p.nummer; let s := t.stichting p.nummer
  b.vorm == p.vorm && decide (b.op ≤ op) && b.voorstel == t.voorstel.inhoud && b.inOrde t.aangekondigd (art2_317_lid6_plafond (t.icbe p.nummer)) &&
    (!titel7RechtbankNodig p.vorm s.alleBepalingenWijzigbaar || (t.rechtbankGoedgekeurdOp p).any (· ≤ op))

/-- Art. 2:313 lid 1, 3 en 4: het bestuur van partij `n` moet een toelichting geven (`art2_313_toelichtingNodig`). -/
@[artikel "2:313" 1, artikel "2:313" 3, artikel "2:313" 4]
def Fusietraject.toelichtingNodig (t : Fusietraject) (n : Nat) : Bool :=
  t.fusie.partijen.any fun p => p.nummer == n && art2_313_toelichtingNodig t.fusie p t.toekenning t.concern t.zonderToelichting

/-- Art. 2:314 lid 2, eerste zin: "de toelichtingen van de besturen op het voorstel" die bij de stukken horen: die er moeten zijn (`moet`), en die er zijn ook al hoefde het niet. Een toelichting is er pas als zij op schrift staat. -/
@[artikel "2:314" 2, artikel "2:313" 1]
def Fusietraject.toelichtingen (t : Fusietraject) (moet : Nat → Bool) : List Nat := (t.fusie.partijen.map (·.nummer)).filter fun n => moet n || (t.toelichting n).schriftelijk

/-- Art. 2:314 lid 1, 2 en 5 met 2:318 lid 2: van de laatste ronde heeft elke partij op dag `op` alle stukken neergelegd, ook wat zij later aanvulde. `moet`: wie een toelichting moet geven (in afdeling 2 `Fusietraject.toelichtingNodig`). -/
@[artikel "2:314" 1, artikel "2:314" 2, artikel "2:314" 5, artikel "2:318" 2]
def Fusietraject.stukkenLiggen (t : Fusietraject) (moet : Nat → Bool) (op : Dag) : Bool := t.rondes.getLast?.any (t.fusie.stukkenNeergelegd · (t.toelichtingen moet) op)

/-- Art. 2:313 lid 1, 3 en 4: het bestuur van partij `p` gaf een volledige toelichting, of het hoefde niet. Of zij bij de stukken ligt, zegt `Fusietraject.stukkenLiggen`. -/
@[artikel "2:313" 1, artikel "2:313" 3, artikel "2:313" 4, artikel "2:318" 2]
def Fusietraject.toelichtingInOrde (t : Fusietraject) (p : Fusiepartij) : Bool :=
  let x := t.toelichting p.nummer
  !t.toelichtingNodig p.nummer || titel7ToelichtingVolledig x.schriftelijk x.onderdelen

/-- Art. 2:312 lid 2 onder i: iemand moet het besluit van partij `p` goedkeuren: wie de statuten aanwijzen (art. 2:317 lid 3 en 4), of bij een stichting de rechtbank (lid 5). Of de goedkeuring er al is, maakt niet uit. -/
@[artikel "2:312" 2, artikel "2:317" 3, artikel "2:317" 5]
def Fusietraject.goedkeuringNodig (t : Fusietraject) (p : Fusiepartij) : Bool :=
  !(t.besluit p.nummer).vereisteGoedkeuringen.isEmpty || titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar

/-- Art. 2:312 lid 2: de feiten die bepalen wat het voorstel moet vermelden. Alleen het voordeel en de raad van commissarissen zijn een opgave bij het voorstel; de rest volgt uit de besluiten, de akte en de houders. -/
@[artikel "2:312" 2]
def Fusietraject.voorstelfeiten (t : Fusietraject) : Fusievoorstelfeiten :=
  { voordeelToegekend := t.voorstel.voordeelToegekend, raadNaFusie := t.voorstel.raadNaFusie, goedkeuringNodig := t.fusie.partijen.any t.goedkeuringNodig, toekenning := t.toekenning, concern := t.concern }

/-- Art. 2:310 en 2:312–2:318: de akte van fusie mag op deze dag worden verleden: de fusie is toegestaan, het voorstel is in orde, alle stukken liggen er, elk bestuur dat dat moet gaf een toelichting, elke partij besloot goed, en
verzet en termijn staan niet in de weg. Doet er een nv of bv mee, dan komt afdeling 3 erbij (onder meer art. 2:327, 2:330 en 2:331): reken dan met `FusieVennootschapstraject.akteMag`. -/
@[artikel "2:312" 1, artikel "2:313" 1, artikel "2:314" 1, artikel "2:310" 5, artikel "2:310" 6, artikel "2:316" 4, artikel "2:317" 1, artikel "2:318" 1, artikel "2:318" 2]
def Fusietraject.akteMag (t : Fusietraject) (op : Dag) : Bool :=
  t.fusie.toegestaan && t.fusie.voorstelInOrde t.voorstelfeiten t.voorstel.opgesteldDoor t.voorstel.vermeldingen t.voorstel.ondertekening && t.stukkenLiggen t.toelichtingNodig op && t.fusie.partijen.all t.toelichtingInOrde &&
    t.fusie.partijen.all (t.besloten · op) && titel7AkteMag t.aangekondigd t.verzetten op

/-- Een schriftelijke toelichting met alle onderdelen van art. 2:313 lid 1. -/
def fusieGewoneToelichting : Fusietoelichting := { schriftelijk := true, onderdelen := [.redenen, .gevolgenWerkzaamheden, .juridisch, .economisch, .sociaal] }

/-- Twee bv's kondigen op 1 september 2026 aan en besluiten op 2 oktober. -/
def fusieVoorbeeldtraject : Fusietraject :=
  { fusie := fusieVoorbeeld
    toekenning := .verkrijger
    concern := ⟨[], []⟩
    voorstel := { voordeelToegekend := false, raadNaFusie := false, inhoud := ["fusie"], opgesteldDoor := [1, 2], vermeldingen := fusieVoorbeeld.vermeldingen fusieVoorstelKaal, ondertekening := [⟨[4], [(4, .gezet)], none⟩, ⟨[5], [(5, .gezet)], none⟩] }
    rondes := [[titel7Voorbeeldronde 1 (Datum.nr ⟨2026, 9, 1⟩), titel7Voorbeeldronde 2 (Datum.nr ⟨2026, 9, 1⟩)]]
    verzetten := []
    toelichting := fun _ => fusieGewoneToelichting
    besluit := fun _ => { titel7Ledenbesluit with vorm := .beslotenVennootschap } }

/-- **Van aankondiging tot fusie duurt minstens een maand en een dag.** Na een aankondiging op 1 september 2026 kunnen besluit en akte op 2 oktober, en vanaf 3 oktober is
er één bv. De akte kan tot en met 1 maart 2027. Wordt het voorstel op 20 september gewijzigd en weer aangekondigd, dan begint alles opnieuw; verzet van daarvoor
blijft tellen. -/
theorem art2_318_lid1_heleWeg : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩
    t.akteMag twee = true ∧ titel7VanKracht twee = Datum.nr ⟨2026, 10, 3⟩ ∧ t.akteMag (twee - 1) = false ∧ t.akteMag (Datum.nr ⟨2027, 3, 1⟩) = true ∧ t.akteMag (Datum.nr ⟨2027, 3, 2⟩) = false ∧
    { t with rondes := t.rondes ++ [[titel7Voorbeeldronde 1 twintig, titel7Voorbeeldronde 2 twintig]] }.akteMag twee = false ∧
    (let laat := Datum.nr ⟨2026, 10, 21⟩; let nieuw : Fusietraject := { t with rondes := t.rondes ++ [[titel7Voorbeeldronde 1 twintig, titel7Voorbeeldronde 2 twintig]], besluit := fun n => { t.besluit n with op := laat } }
      nieuw.akteMag laat = true ∧ { nieuw with verzetten := [{ ingediend := twintig - 5 }] }.akteMag laat = false) ∧
    { t with verzetten := [{ ingediend := twintig }] }.akteMag twee = false ∧ { t with verzetten := [{ ingediend := twintig, stand := .ingetrokken twee }] }.akteMag twee = true ∧
    { t with besluit := fun n => if n = 2 then { t.besluit 2 with op := twee + 1 } else t.besluit n }.akteMag twee = false ∧
    { t with besluit := fun n => { t.besluit n with vorm := .naamlozeVennootschap } }.akteMag twee = false ∧
    { t with fusie := { fusieVoorbeeld with verkrijger := .partij 7 } }.akteMag twee = false := by decide +kernel

/-- **Alle partijen moeten meedoen, met hetzelfde voorstel.** Kondigt van twee bv's alleen de eerste aan, dan kan de akte niet. Dat is ook zo als zij over verschillende voorstellen stemden, als het voorstel iets
vergeet, niet is ondertekend of maar door één bestuur is opgesteld, of als de stukken niet op kantoor lagen. -/
theorem art2_317_lid1_eenVoorstel : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let r := titel7Voorbeeldronde
    let stemt (a b : List String) : Fusietraject := { t with voorstel := { t.voorstel with inhoud := ["plan A"] }, besluit := fun n => let x := if n = 1 then a else b; { t.besluit n with voorstel := x, inhoud := x } }
    { t with rondes := [[r 1 een]] }.akteMag twee = false ∧ { t with rondes := [[r 1 een, { r 2 een with aankondiging := none }]] }.akteMag twee = false ∧
    (stemt ["plan A"] ["plan A"]).akteMag twee = true ∧ (stemt ["plan A"] ["plan B"]).akteMag twee = false ∧ (stemt ["plan B"] ["plan B"]).akteMag twee = false ∧
    { t with voorstel := { t.voorstel with vermeldingen := t.voorstel.vermeldingen.drop 1 } }.akteMag twee = false ∧ { t with voorstel := { t.voorstel with opgesteldDoor := [1] } }.akteMag twee = false ∧
    { t with voorstel := { t.voorstel with ondertekening := [⟨[4], [(4, .gezet)], none⟩, ⟨[5], [], none⟩] } }.akteMag twee = false ∧
    { t with rondes := [[r 1 een, { r 2 een with neerlegging := { (r 2 een).neerlegging with opKantoor := [] } }]] }.akteMag twee = false := by decide +kernel

/-- **Ontbreekt er een stuk, dan loopt de maand wel, maar kan de akte niet.** Lag er bij een van de twee bv's niets op kantoor, dan is het voorstel toch op 1 september aangekondigd. Een schuldeiser die op 2 oktober in verzet komt, is te laat en de
vergadering kan dan besluiten, maar de notaris kan de akte pas maken als alles er ligt. Ligt het voorstel zelf niet bij het register, dan is er nog niets aangekondigd en blijft verzet mogelijk. -/
theorem art2_318_lid2_ontbrekendStuk : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let r := titel7Voorbeeldronde; let n := (r 2 een).neerlegging; let laat : Titel7Verzet := { ingediend := twee }
    let met (n : Titel7Neerlegging) : Fusietraject := { t with rondes := [[r 1 een, { r 2 een with neerlegging := n }]] }; let kaal := met { n with opKantoor := [] }; let niets := met { n with bijRegister := [] }
    kaal.aangekondigd = some een ∧ laat.tijdig kaal.aangekondigd = false ∧ t.fusie.partijen.all (kaal.besloten · twee) = true ∧ kaal.stukkenLiggen t.toelichtingNodig twee = false ∧ kaal.akteMag twee = false ∧ (met n).akteMag twee = true ∧
    niets.aangekondigd = none ∧ laat.tijdig niets.aangekondigd = true ∧ t.fusie.partijen.any (niets.besloten · twee) = false := by decide +kernel

/-- **Wie een stuk vergat en het alsnog neerlegt, hoeft niet opnieuw een maand te wachten.** Ontbrak op 1 september de toelichting van bv 2 op haar kantoor en legt zij die op 25 september neer, dan kan de akte gewoon op 2 oktober. Komt zij pas op
3 oktober, dan kan de akte vanaf die dag. -/
theorem art2_318_lid2_aanvulling : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let r := titel7Voorbeeldronde; let n := (r 2 een).neerlegging
    let met (as : List Titel7Aanvulling) : Fusietraject := { t with rondes := [[r 1 een, { r 2 een with neerlegging := { n with opKantoor := [.voorstel, .toelichting 1], aanvullingen := as } }]] }; let op (d : Dag) := met [⟨d, [], [.toelichting 2]⟩]
    (met []).akteMag twee = false ∧ (op (Datum.nr ⟨2026, 9, 25⟩)).akteMag twee = true ∧ (op twee).akteMag twee = true ∧ (op (twee + 1)).akteMag twee = false ∧ (op (twee + 1)).akteMag (twee + 1) = true ∧
    (op (twee + 1)).aangekondigd = some een := by decide +kernel

/-- **Een toelichting die niet hoeft en er niet is, hoeft ook niet op kantoor te liggen.** Zien alle aandeelhouders ervan af, dan is het voorstel daar genoeg. Gaf het bestuur haar toch op schrift, dan hoort zij wel bij de stukken. Neemt een bv haar volle
dochter over, dan hoeft alleen de toelichting van de moeder er te liggen. Bij twee stichtingen ligt er niets op kantoor, maar geven moeten zij haar wel. -/
theorem art2_314_lid2_toelichtingAfgeleid : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let x := fusieGewoneToelichting; let bij (ns : List Nat) (n : Nat) : Fusietoelichting := if ns.contains n then x else {}
    let kan (houder : Nat) (zonder gegeven opKantoor : List Nat) := ({ t with
      fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [8], fusiePartij 2 .beslotenVennootschap [houder]], verkrijger := .partij 1 }, toelichting := bij gegeven, zonderToelichting := zonder
      rondes := [[1, 2].map fun n => let r := titel7Voorbeeldronde n een; { r with neerlegging := { r.neerlegging with opKantoor := .voorstel :: opKantoor.map .toelichting } }] } : Fusietraject).akteMag twee
    let st (gegeven : List Nat) := ({ t with
      fusie := { partijen := [fusiePartij 1 .stichting [], fusiePartij 2 .stichting []], verkrijger := .partij 1 }, toelichting := bij gegeven, stichting := fun _ => { alleBepalingenWijzigbaar := true }
      besluit := fun _ => { titel7Ledenbesluit with vorm := .stichting, door := .bestuur }
      rondes := [[1, 2].map fun n => let r := titel7Voorbeeldronde n een; { r with neerlegging := { registerOp := een, bijRegister := [.voorstel] } }] } : Fusietraject).akteMag twee
    kan 9 [8, 9] [] [] = true ∧ kan 9 [8, 9] [2] [] = false ∧ kan 9 [8, 9] [2] [2] = true ∧ kan 9 [] [1, 2] [1, 2] = true ∧ kan 9 [] [1, 2] [1] = false ∧
    kan 1 [] [1] [1] = true ∧ kan 1 [] [1] [] = false ∧ kan 1 [] [] [1] = false ∧ kan 1 [] [1, 2] [1] = false ∧ st [1, 2] = true ∧ st [1] = false := by decide +kernel

/-- **Het voorstel noemt wie het besluit moet goedkeuren, als er zo iemand is.** Dat volgt uit de statuten en de rechtbank, niet uit wat de opsteller ervan vindt. Moet een federatie de fusie van een bv goedkeuren, dan is een voorstel dat zwijgt niet in
orde, ook al is die goedkeuring er. Hetzelfde geldt voor een stichting die naar de rechtbank moet. Hebben de statuten een eigen regeling voor fusies zonder goedkeuring, dan hoeft er niets in te staan. -/
theorem art2_312_lid2_i_goedkeurders : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let met (t : Fusietraject) (ms : List Fusievermelding) := ({ t with voorstel := { t.voorstel with vermeldingen := ms ++ t.voorstel.vermeldingen } } : Fusietraject).akteMag twee
    let bv (g : List Bool) (eigen : Option (List Bool)) : Fusietraject := { t with besluit := fun n => if n = 2 then { t.besluit 2 with goedkeuringen := g, eigen := { goedkeuring := eigen } } else t.besluit n }
    let st (wijzigbaar : Bool) : Fusietraject := { t with
      fusie := { partijen := [fusiePartij 1 .stichting [], fusiePartij 2 .stichting []], verkrijger := .partij 1 }, stichting := fun _ => { alleBepalingenWijzigbaar := wijzigbaar, verzoek := some { beslistOp := some twee } }
      besluit := fun _ => { titel7Ledenbesluit with vorm := .stichting, door := .bestuur } }
    met (bv [] none) [] = true ∧ met (bv [true] none) [] = false ∧ met (bv [true] none) [.goedkeurders] = true ∧ met (bv [false] none) [.goedkeurders] = false ∧ met (bv [true] (some [])) [] = true ∧ met (bv [] (some [true])) [] = false ∧
    met (st true) [] = true ∧ met (st false) [] = false ∧ met (st false) [.goedkeurders] = true := by decide +kernel

/-- **Ook de andere feiten van het voorstel tellen mee voor de akte.** Krijgt een bestuurder een voordeel, komt er een raad van commissarissen of heeft persoon 5 een winstrecht in de bv die verdwijnt, dan kan de akte niet als het voorstel daarover zwijgt. -/
theorem art2_312_lid2_zwijgt : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩
    let met (voordeel raad : Bool) (recht : List Nat) (ms : List Fusievermelding) := ({ t with
      fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [8], { fusiePartij 2 .beslotenVennootschap [9] with bijzonderGerechtigden := recht }], verkrijger := .partij 1 }
      voorstel := { t.voorstel with voordeelToegekend := voordeel, raadNaFusie := raad, vermeldingen := ms ++ t.voorstel.vermeldingen } } : Fusietraject).akteMag twee
    met false false [] [] = true ∧ met true false [] [] = false ∧ met true false [] [.voordelen] = true ∧ met false true [] [] = false ∧ met false true [] [.raadNaFusie] = true ∧
    met false false [5] [] = false ∧ met false false [5] [.rechtenBijzonderGerechtigden] = false ∧ met false false [5] [.rechtenBijzonderGerechtigden, .ingangRechten] = true := by decide +kernel

/-- **Of alles in één hand is, volgt uit de aandeelhouders en de akte.** Zijn twee bv's van persoon 9 en krijgt hij geen aandelen, dan hoeft de bv die verdwijnt niets uit te leggen en zegt het voorstel niets over de overgang van aandelen. Krijgt hij wel
aandelen, of is de ene bv van een ander, dan wel. Bij twee verenigingen met hetzelfde enige lid helpt het niet om te zeggen dat er geen aandelen komen. -/
theorem art2_333_lid2_inTraject : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩
    let kan (v : Rechtsvorm) (een : Nat) (toekenning : Fusietoekenning) (gegeven : List Nat) (zonder : List Fusievermelding) := ({ t with
      fusie := { partijen := [fusiePartij 1 v [een], fusiePartij 2 v [9]], verkrijger := .partij 1 }, toekenning, toelichting := fun n => if gegeven.contains n then fusieGewoneToelichting else {}
      voorstel := { t.voorstel with vermeldingen := t.voorstel.vermeldingen.filter (!zonder.contains ·) }, besluit := fun _ => { titel7Ledenbesluit with vorm := v } } : Fusietraject).akteMag twee
    let bv := Rechtsvorm.beslotenVennootschap; let over := [Fusievermelding.maatregelenLidmaatschap]
    kan bv 9 .geen [1] over = true ∧ kan bv 9 .geen [2] over = false ∧ kan bv 9 .verkrijger [1] [] = false ∧ kan bv 9 .verkrijger [1, 2] over = false ∧ kan bv 8 .geen [1] [] = false ∧ kan bv 8 .geen [1, 2] over = false ∧
    kan .vereniging 9 .geen [1, 2] [] = true ∧ kan .vereniging 9 .geen [1] [] = false ∧ kan .vereniging 9 .geen [1, 2] over = false := by decide +kernel

/-- **Mag de akte, dan heeft elke partij van de laatste ronde alles neergelegd**, hoe de fusie er ook uitziet. -/
theorem art2_318_lid2_dusNeergelegd (t : Fusietraject) (op : Dag) (h : t.akteMag op = true) :
    ∃ r, t.rondes.getLast? = some r ∧ t.fusie.stukkenNeergelegd r (t.toelichtingen t.toelichtingNodig) op = true := by
  simp only [Fusietraject.akteMag, Bool.and_eq_true] at h
  have hs := h.1.1.1.2
  simpa [Fusietraject.stukkenLiggen, Option.any_eq_true] using hs

/-- **Zonder toelichting van elk bestuur kan de akte niet.** Zij moet op schrift, met alle onderdelen, en bij de stukken liggen. Zien alle aandeelhouders van beide bv's ervan af, dan hoeft het niet; één van de twee is niet genoeg. Neemt een
stichting haar eigen bv over, dan hoeft alleen de stichting iets uit te leggen, tenzij een ander een winstrecht in de bv heeft. -/
theorem art2_313_lid1_voorAkte : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let r := titel7Voorbeeldronde; let x := fusieGewoneToelichting
    let met (y : Nat → Fusietoelichting) (zonder : List Nat) := ({ t with toelichting := y, zonderToelichting := zonder } : Fusietraject).akteMag twee; let bij (n : Nat) (a b : Fusietoelichting) (m : Nat) := if m = n then a else b
    let st (y : Nat → Fusietoelichting) (recht : List Nat) := ({ t with
      fusie := { partijen := [fusiePartij 1 .stichting [], { fusiePartij 2 .beslotenVennootschap [1] with bijzonderGerechtigden := recht }], verkrijger := .partij 1 }, toelichting := y
      voorstel := { t.voorstel with vermeldingen := .rechtenBijzonderGerechtigden :: .ingangRechten :: t.voorstel.vermeldingen }, stichting := fun _ => { alleBepalingenWijzigbaar := true }
      besluit := fun n => if n = 1 then { titel7Ledenbesluit with vorm := .stichting, door := .bestuur } else t.besluit n } : Fusietraject).akteMag twee
    met (fun _ => x) [] = true ∧ met (fun _ => {}) [] = false ∧ met (bij 1 x {}) [] = false ∧ met (bij 1 {} x) [] = false ∧ met (bij 1 { x with schriftelijk := false } x) [] = false ∧
    met (bij 1 { x with onderdelen := x.onderdelen.drop 1 } x) [] = false ∧ met (fun _ => {}) [8, 9] = true ∧ met (fun _ => {}) [9] = false ∧
    { t with rondes := [[r 1 een, { r 2 een with neerlegging := { (r 2 een).neerlegging with opKantoor := [.voorstel, .toelichting 1] } }]] }.akteMag twee = false ∧
    st (bij 1 x {}) [] = true ∧ st (bij 1 {} x) [] = false ∧ st (bij 1 x {}) [5] = false ∧ st (fun _ => x) [5] = true := by decide +kernel

/-- **Twee stichtingen die hun statuten niet helemaal mogen wijzigen, hebben voor de akte de goedkeuring van de rechtbank nodig.** Een verzoek dat nog loopt, is niet genoeg, en de akte
kan niet voor de dag van die goedkeuring. Keurde de rechtbank al goed voordat de stichting besloot, dan telt dat ook. Een beleggingsfonds haalt zijn fusie met drie vierden van de
stemmen, ook als zijn statuten vier vijfden eisen; een ander niet. -/
theorem art2_317_lid5_6_inTraject : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩
    let st (s : Fusiestichting) : Fusietraject := { t with
      fusie := { partijen := [fusiePartij 1 .stichting [], fusiePartij 2 .stichting []], verkrijger := .partij 1 }, voorstel := { t.voorstel with vermeldingen := .goedkeurders :: t.voorstel.vermeldingen }
      besluit := fun _ => { titel7Ledenbesluit with vorm := .stichting, door := .bestuur }, stichting := fun _ => s }
    let fonds (voor : Nat) (icbe : Bool) : Fusietraject := { t with
      besluit := fun _ => { titel7Ledenbesluit with vorm := .beslotenVennootschap, stemming := { voor, uitgebracht := 20 }, algemeneEis := some ⟨4, 5, false⟩ }, icbe := fun _ => icbe }
    (st {}).akteMag twee = false ∧ (st { alleBepalingenWijzigbaar := true }).akteMag twee = true ∧ (st { verzoek := some {} }).akteMag twee = false ∧
    (st { verzoek := some { beslistOp := some twee } }).akteMag twee = true ∧ (st { verzoek := some { beslistOp := some (twee - 10) } }).akteMag twee = true ∧ (st { verzoek := some { beslistOp := some (twee + 1) } }).akteMag twee = false ∧ (st { verzoek := some { beslistOp := some (twee + 1) } }).akteMag (twee + 1) = true ∧
    (st { verzoek := some { beslistOp := some twee, gegrondeRedenenStrijdMetBelang := true } }).akteMag twee = false ∧
    (fonds 15 true).akteMag twee = true ∧ (fonds 15 false).akteMag twee = false ∧ (fonds 14 true).akteMag twee = false ∧ (fonds 16 false).akteMag twee = true := by decide +kernel

/-- **Wijzigen twee stichtingen hun voorstel, dan moet de rechtbank opnieuw kijken.** Keurde zij op 10 september goed en is het voorstel op 20 september gewijzigd, dan telt die goedkeuring niet meer; een van 20 september of later wel. Zonder wijziging was die van 10 september genoeg. -/
theorem art2_317_lid5_ouderVoorstel : let een := Datum.nr ⟨2026, 9, 1⟩; let later := Datum.nr ⟨2026, 10, 21⟩; let t := fusieVoorbeeldtraject; let ronde (d : Dag) := [1, 2].map (titel7Voorbeeldronde · d)
    let kan (gewijzigd : Bool) (goedgekeurd : Dag) := ({ t with
      fusie := { partijen := [fusiePartij 1 .stichting [], fusiePartij 2 .stichting []], verkrijger := .partij 1 }, voorstel := { t.voorstel with vermeldingen := .goedkeurders :: t.voorstel.vermeldingen }, rondes := ronde een :: if gewijzigd then [ronde (een + 19)] else []
      besluit := fun _ => { titel7Ledenbesluit with vorm := .stichting, door := .bestuur, op := later }, stichting := fun _ => { verzoek := some { beslistOp := some goedgekeurd } } } : Fusietraject).akteMag later
    kan false (een + 9) = true ∧ kan true (een + 9) = false ∧ kan true (een + 18) = false ∧ kan true (een + 19) = true ∧ kan false (een - 1) = false := by decide +kernel

/-- Art. 2:318 lid 3: "De verkrijgende rechtspersoon" liet deze fusie goed in het handelsregister inschrijven. -/
@[artikel "2:318" 3]
def Fusie.ingeschreven (f : Fusie) (akteOp : Dag) (i : Titel7Inschrijving) : Bool := titel7Ingeschreven f.verkrijger.nummer akteOp i

/-- Art. 2:318 lid 4: wat "De verkrijgende rechtspersoon" bij een ander register moet doen. -/
@[artikel "2:318" 4]
def Fusie.registerplicht (f : Fusie) (r : Titel7Register) (overgegaan : List Goed) (akteOp : Dag) : Titel7Registerplicht := titel7AndereRegisters f.verkrijger.nummer r overgegaan akteOp

/-- **De bv die blijft, zorgt voor de registers, en een nieuwe bv doet dat zelf.** De verdwenen bv kan het niet meer doen. -/
theorem art2_318_lid3_4_verkrijger (d : Dag) (r : Titel7Register) (g : List Goed) : let f := fusieVoorbeeld; let n : Fusie := { f with verkrijger := .nieuw 3 .beslotenVennootschap }
    (f.registerplicht r g d).door = 1 ∧ (n.registerplicht r g d).door = 3 ∧ f.ingeschreven d { door := 2, op := some d, afschriftAkte := true, metVerklaring := true } = false ∧ n.ingeschreven d { door := 1, op := some d, afschriftAkte := true, metVerklaring := true } = false ∧
    f.ingeschreven (Datum.nr ⟨2026, 9, 1⟩) { door := 1, op := some (Datum.nr ⟨2026, 9, 9⟩), afschriftAkte := true, metVerklaring := true } = true := by
  refine ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩

/-! ## Vernietiging (art. 2:323) -/

/-- Art. 2:323 lid 7: wie na vernietiging hoofdelijk aansprakelijk is voor een verbintenis van na de fusie en van voor de inschrijving van de vernietiging, "ten laste van de
rechtspersoon waarin zij gefuseerd zijn geweest": alle gefuseerde rechtspersonen. `tenLasteVan`: wie de schuld aanging. -/
@[artikel "2:323" 7]
def art2_323_lid7_hoofdelijk (f : Fusie) (tenLasteVan : Nat) (vanKracht : Dag) (vernietiging : Titel7Vernietigingsstand) (ontstaanOp : Dag) : List Nat :=
  if tenLasteVan == f.verkrijger.nummer && titel7Tussentijds vanKracht vernietiging ontstaanOp then f.partijen.map (·.nummer) else []

/-- **Leverde iemand aan de gefuseerde bv, en vernietigt de rechter de fusie daarna, dan kan hij bij allebei de bv's aankloppen.** Voor een levering van voor de fusie of van na
de inschrijving geldt dat niet. Is de fusie nooit vernietigd, dan is er maar één schuldenaar: de andere bv bestaat niet meer. -/
theorem art2_323_lid7_leverancier (d : Dag) : let f := fusieVoorbeeld
    art2_323_lid7_hoofdelijk f 1 d (.ingeschreven (d + 100)) (d + 50) = [1, 2] ∧ art2_323_lid7_hoofdelijk f 2 d (.ingeschreven (d + 100)) (d + 50) = [] ∧ art2_323_lid7_hoofdelijk f 1 d (.ingeschreven (d + 100)) (d + 100) = [] ∧
    art2_323_lid7_hoofdelijk f 1 (d + 1) (.ingeschreven (d + 100)) d = [] ∧ art2_323_lid7_hoofdelijk f 1 d .nietVernietigd (d + 50) = [] ∧ art2_323_lid7_hoofdelijk f 1 d .nogNietIngeschreven (d + 50) = [1, 2] := by
  simp [art2_323_lid7_hoofdelijk, titel7Tussentijds, fusieVoorbeeld, fusiePartij, Fusieverkrijger.nummer]

/-- Een partij van dit traject, voor de vraag of de fusie te vernietigen is (art. 2:323 lid 1). -/
@[artikel "2:323" 1]
def Fusietraject.gefuseerde (t : Fusietraject) (p : Fusiepartij) : Titel7Gefuseerde :=
  { nummer := p.nummer, vorm := p.vorm, toestand := p.toestand, beslisser := titel7Beslisser p.vorm (t.besluit p.nummer).magStatutenWijzigen, alleBepalingenWijzigbaar := (t.stichting p.nummer).alleBepalingenWijzigbaar, rechtbankGoedgekeurdOp := t.rechtbankGoedgekeurdOp p }

/-- Alle partijen van dit traject (art. 2:323 lid 1). Doet er een nv of bv mee, dan kan ook het bestuur hebben besloten: reken dan met `FusieVennootschapstraject.gefuseerden`. -/
@[artikel "2:323" 1]
def Fusietraject.gefuseerden (t : Fusietraject) : List Titel7Gefuseerde := t.fusie.partijen.map t.gefuseerde

/-- **Wie zich aan art. 2:310, 2:316 en 2:317 houdt, hoeft voor die punten geen vernietiging te vrezen.** Mocht de akte op die dag worden verleden, dan doen de gronden "uitgekeerd na
ontbinding", "insolventie" en "akte tijdens verzet" van art. 2:323 lid 1 onder b en "geen goedkeuring van de rechtbank" van onderdeel d zich niet voor. -/
theorem art2_323_lid1_naGeldigeWeg (t : Fusietraject) (v : Titel7Totstandkoming) (h : t.akteMag v.akteOp = true) (ha : v.aangekondigd = t.aangekondigd) (hm : v.verzetmaanden = 1)
    (hv : v.verzetten = t.verzetten) (ht : v.partijen = t.gefuseerden) :
    .uitgekeerdNaOntbinding ∉ v.gronden ∧ .insolventie ∉ v.gronden ∧ .akteTijdensVerzet ∉ v.gronden ∧ .geenRechtbankgoedkeuring ∉ v.gronden := by
  simp only [Fusietraject.akteMag, Fusie.toegestaan, titel7AkteMag, Option.any_eq_true, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, _⟩, _⟩, hb⟩, a, hta, ⟨_, hz⟩, _⟩ := h
  have hz : (titel7VerzetVoorbij v.aangekondigd t.verzetten 1).any (· ≤ v.akteOp) = true := by rw [ha, hta]; simpa [Option.any_eq_true] using hz
  have h1 : v.partijen.any (·.toestand.uitgekeerdNaOntbinding) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx; simp [Fusietraject.gefuseerde, (hp p hp').1.2]
  have h2 : v.partijen.any (·.toestand.insolvent) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx; simp [Fusietraject.gefuseerde, (hp p hp').2]
  have h3 : (v.partijen.any fun p => titel7RechtbankNodig p.vorm p.alleBepalingenWijzigbaar && !p.rechtbankGoedgekeurdOp.any (· ≤ v.akteOp)) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx
    have := hb p hp'
    simp only [Fusietraject.besloten, Bool.and_eq_true] at this
    have := this.2
    revert this
    cases h : titel7RechtbankNodig p.vorm (t.stichting p.nummer).alleBepalingenWijzigbaar <;> simp [Fusietraject.gefuseerde, h]
  simp [Titel7Totstandkoming.gronden, h1, h2, h3, hv, hm, hz]

/-- **Een te late akte is verboden maar geen reden om de fusie te vernietigen.** De akte van 2 maart 2027 mag niet meer, en toch staat er geen grond in de lijst van
art. 2:323 lid 1. -/
theorem art2_323_lid1_teLateAkte : let laat := Datum.nr ⟨2027, 3, 2⟩
    fusieVoorbeeldtraject.akteMag laat = false ∧ { titel7Gaaf with akteOp := laat }.gronden = [] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
