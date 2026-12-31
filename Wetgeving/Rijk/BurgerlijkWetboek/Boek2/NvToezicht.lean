import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBezoldiging

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 5, 7 en 8: commissarissen, zetelverdeling en verbonden partijen (art. 2:140–2:149 en 2:166–2:170)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Stemmen en tegenstrijdig belang (art. 2:140 lid 4 en 5), het maximum aantal functies (art. 2:142a) en de misleidende jaarrekening (art. 2:150) staan in `Boek2/NvBestuur.lean`, samen met dezelfde regels voor bestuurders.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De raad en zijn taak (art. 2:140, 2:141 en 2:147) -/

/-- Art. 2:140 lid 1: de nv heeft een geldige raad van commissarissen volgens haar statuten: niet naast één bestuur met niet uitvoerende bestuurders, en alleen met mensen als lid. Zo ook bij de vereniging (art. 2:47). -/
@[artikel "2:140" 1]
def art2_140_raad (inStatuten takenVerdeeld alleenMensen : Bool) (leden : Nat) : Bool := art2_47_bestaat inStatuten takenVerdeeld alleenMensen leden

/-- Een taak of bevoegdheid van de raad. -/
@[artikel "2:140" 2, artikel "2:140" 3]
inductive Toezichttaak where
  /-- Toezicht op het beleid en de algemene gang van zaken. -/
  | toezicht
  | advies
  /-- Een aanvulling. -/
  | andere (inStatuten : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:140 lid 2 en 3: de raad heeft deze taak. Ook bij de vereniging kunnen de statuten taken toevoegen (art. 2:47 lid 6). -/
@[artikel "2:140" 2, artikel "2:140" 3, artikel "2:47" 6]
def Toezichttaak.vanRaad : Toezichttaak → Bool
  | .toezicht | .advies => true
  | .andere s => s

/-- Art. 2:141: het bestuur informeerde de raad: tijdig wat nodig is, en ten minste elk jaar schriftelijk over strategie, risico's en beheersing. `verslagen`: de dagen van die schriftelijke stukken; er mag niet meer dan een jaar tussen zitten. -/
@[artikel "2:141" 1, artikel "2:141" 2]
def art2_141_geinformeerd (tijdigGegevens : Bool) (vorigVerslag : Option Dag) (vandaag : Dag) : Bool := tijdigGegevens && vorigVerslag.any fun d => decide (vandaag ≤ Kalender.jarenLater d 1)

/-- Art. 2:147 lid 1: de raad mag deze bestuurder schorsen: elke bestuurder, wie hem ook benoemde, tenzij de statuten anders bepalen. -/
@[artikel "2:147" 1]
def art2_147_magSchorsen (raadBestaat statutenAnders : Bool) : Bool := raadBestaat && !statutenAnders

/-- Art. 2:147 lid 2: de algemene vergadering kan die schorsing opheffen, behalve als de raad de bestuurders benoemt. -/
@[artikel "2:147" 2]
def art2_147_vergaderingHeftOp (benoemer : Option Vennootschapsorgaan) : Bool := benoemer != some .raadVanCommissarissen

/-- **De commissarissen kunnen de directeur naar huis sturen, en de aandeelhouders kunnen hem weer binnenlaten**, behalve bij een structuurvennootschap, waar de raad zelf benoemt. Een bv kan geen commissaris zijn. -/
theorem art2_147_schorsen (t : Bool) : art2_147_magSchorsen (art2_140_raad true false true 1) false = true ∧ art2_147_magSchorsen (art2_140_raad true false false 1) false = false ∧ art2_147_magSchorsen (art2_140_raad true true true 1) false = false ∧
    art2_147_magSchorsen (art2_140_raad true false true 1) true = false ∧ art2_140_raad false false true 1 = false ∧ art2_140_raad true false true 0 = false ∧
    art2_147_vergaderingHeftOp (art2_132_benoemer false false) = true ∧ art2_147_vergaderingHeftOp (art2_132_benoemer false true) = false ∧ (Toezichttaak.andere t).vanRaad = t ∧ Toezichttaak.toezicht.vanRaad = true ∧ Toezichttaak.advies.vanRaad = true := by cases t <;> decide

/-- **Een mondeling praatje eens per twee jaar is geen informatie.** -/
theorem art2_141_jaarlijks : let d := Datum.nr ⟨2025, 6, 1⟩
    art2_141_geinformeerd true (some d) (Datum.nr ⟨2026, 6, 1⟩) = true ∧ art2_141_geinformeerd true (some d) (Datum.nr ⟨2026, 6, 2⟩) = false ∧ art2_141_geinformeerd true none d = false ∧ art2_141_geinformeerd false (some d) d = false := by decide +kernel

/-! ## Commissarissen benoemen en ontslaan (art. 2:142, 2:143 en 2:144) -/

/-- Art. 2:142 lid 1 en 2:143: wie een commissaris benoemt. De statuten mogen hooguit een derde van de zetels aan anderen geven, en niet als het structuurregime de benoeming regelt. `doorAnderen`: het aantal zetels dat anderen zo vullen. -/
@[artikel "2:142" 1, artikel "2:143"]
def art2_143_magAnderBenoemen (inStatuten : Bool) (doorAnderen totaal : Nat) (structuurregime : Bool) : Bool := inStatuten && !structuurregime && decide (3 * doorAnderen ≤ totaal)

/-- Art. 2:142 lid 2: de regels over een bindende voordracht (art. 2:133 lid 1–3) gelden voor commissarissen, behalve onder het structuurregime. -/
@[artikel "2:142" 2]
def art2_142_lid2_benoemd (structuurregime : Bool) (bindendInStatuten : Bool) (kandidatenPerPlaats : Nat) (besluit doorbreking : Stemming) : Bool := art2_133_benoemd (bindendInStatuten && !structuurregime) kandidatenPerPlaats besluit doorbreking

/-- Art. 2:142 lid 3: de voordracht of aanbeveling is volledig. Anders dan bij de vereniging (art. 2:47a lid 2) hoort het bedrag van zijn aandelen in de nv erbij. -/
@[artikel "2:142" 3]
def art2_142_lid3_volledig (gegevensEnBetrekkingen aandelenbezitGenoemd gemotiveerd herbenoeming functionerenMeegewogen : Bool) : Bool :=
  aandelenbezitGenoemd && art2_47a_voordracht gegevensEnBetrekkingen gemotiveerd herbenoeming functionerenMeegewogen

/-- Art. 2:144 lid 1: wie een commissaris mag schorsen of ontslaan: wie hem benoemde. Onder het structuurregime ontslaat de ondernemingskamer of zegt de vergadering het vertrouwen in de hele raad op (art. 2:161 en 2:161a). -/
@[artikel "2:144" 1]
def art2_144_mag (door benoemer : Vennootschapsorgaan) (structuurregime : Bool) : Bool := !structuurregime && art2_134_mag door benoemer true false false

/-- **Van zes zetels mogen er twee door een ander, zoals de bank, worden gevuld, van vijf maar één.** Wie een commissaris voordraagt, moet zeggen hoeveel aandelen hij heeft. -/
theorem art2_143_derde : let nee : Stemming := { voor := 1, uitgebracht := 10, geplaatst := 100 }
    art2_143_magAnderBenoemen true 2 6 false = true ∧ art2_143_magAnderBenoemen true 2 5 false = false ∧ art2_143_magAnderBenoemen true 1 5 false = true ∧ art2_143_magAnderBenoemen true 1 6 true = false ∧ art2_143_magAnderBenoemen false 1 6 false = false ∧
    art2_142_lid3_volledig true false true false false = false ∧ art2_142_lid3_volledig true true true false false = true ∧ art2_142_lid3_volledig true true false false false = false ∧ art2_142_lid3_volledig false true true false false = false ∧ art2_142_lid3_volledig true true true true false = false ∧
    art2_142_lid2_benoemd false true 1 nee nee = true ∧ art2_142_lid2_benoemd true true 1 nee nee = false ∧ art2_144_mag .algemeneVergadering .algemeneVergadering false = true ∧ art2_144_mag .algemeneVergadering .algemeneVergadering true = false ∧ art2_144_mag .bestuur .algemeneVergadering false = false := by
  decide

/-- Art. 2:149: een commissaris is aansprakelijk zoals een bestuurder: tegenover de nv (art. 2:9) en in faillissement tegenover de boedel (art. 2:138), nu voor zijn toezicht. Uitkomst: (tegenover de nv, tegenover de boedel). Voor de nv is onbehoorlijk
toezicht genoeg (`onbehoorlijk`); alleen art. 2:138 vraagt dat het "kennelijk" onbehoorlijk is. -/
@[artikel "2:149"]
def art2_149_commissaris (toezicht : Bestuursbeleid) (onbehoorlijk ernstigVerwijt nalatig : Bool)
    (a : Aangesprokene) : Bool × Bool :=
  (art2_9_aansprakelijk (onbehoorlijk || toezicht.kennelijkOnbehoorlijk.isSome) ernstigVerwijt nalatig,
    toezicht.aansprakelijk && a.meeAansprakelijk)

-- Art. 2:149 verklaart ook art. 2:131 van overeenkomstige toepassing: de rechter voor een zaak tegen een commissaris.
attribute [artikel "2:149"] Bestuurderszaak.bijRechtbank Bestuurderszaak.bevoegdeRechter

/-- **Een commissaris die wegkeek, betaalt mee aan het tekort.** Hij ontkomt als hij bewijst dat het hem niet valt te verwijten en dat hij ingreep. Was zijn toezicht onbehoorlijk maar niet kennelijk, dan betaalt hij alleen de nv. Een vordering van meer dan € 25.000 komt bij de rechtbank en niet
bij de kantonrechter. -/
theorem art2_149_wegkijken : let f := Datum.nr ⟨2026, 9, 1⟩; let slecht : Bestuursbeleid := { failliet := f, kennelijkOnbehoorlijk := some (f - 1), belangrijkeOorzaak := some true }
    art2_149_commissaris slecht false true false {} = (true, true) ∧
    art2_149_commissaris slecht true false false { nietTeWijten := true, nietNalatig := true } = (false, false) ∧
    art2_149_commissaris { failliet := f, kennelijkOnbehoorlijk := some (f - 1) } false true false {} = (true, false) ∧
    art2_149_commissaris { failliet := f } true true false {} = (true, false) ∧
    art2_149_commissaris { failliet := f } false true true {} = (false, false) ∧
    (Bestuurderszaak.vordering (some 2500001)).bevoegdeRechter 1 1 false = true ∧
    (Bestuurderszaak.vordering (some 2500001)).bevoegdeRechter 1 1 true = false := by
  decide +kernel

/-! ## Vrouwen en mannen (art. 2:142b en 2:166) -/

/-- De samenstelling van een raad. -/
@[artikel "2:142b" 2]
structure Samenstelling where
  mannen : Nat
  vrouwen : Nat
  deriving DecidableEq, Repr

/-- Art. 2:142b lid 2: hoeveel mannen en hoeveel vrouwen er ten minste moeten zijn: een derde, waarbij het aantal leden eerst naar boven wordt afgerond op een veelvoud van drie. -/
@[artikel "2:142b" 2]
def art2_142b_minimum (leden : Nat) : Nat := (leden + 2) / 3

/-- De raad is evenwichtig: van beide ten minste een derde, of er is maar één lid. -/
@[artikel "2:142b" 2]
def Samenstelling.evenwichtig (s : Samenstelling) : Bool :=
  let m := art2_142b_minimum (s.mannen + s.vrouwen)
  decide (s.mannen + s.vrouwen ≤ 1) || decide (m ≤ s.mannen ∧ m ≤ s.vrouwen)

/-- Een benoeming tot commissaris of niet uitvoerende bestuurder. -/
@[artikel "2:142b" 1, artikel "2:142b" 2, artikel "2:142b" 3, artikel "2:142b" 4]
structure Quotumbenoeming where
  /-- Aandelen of certificaten zijn toegelaten tot een gereglementeerde markt in Nederland. -/
  nederlandseBeurs : Bool := true
  /-- De raad zonder de vacature en zonder wie tijdelijk door de ondernemingskamer is aangesteld, met het aantal leden inclusief de te vullen plaats. -/
  zittend : Samenstelling
  vrouw : Bool
  /-- Het jaar van de eerste benoeming, bij een herbenoeming. -/
  herbenoemingVan : Option Nat := none
  jaar : Nat := 2026
  uitzonderlijk : Bool := false
  /-- Een tijdelijke aanstelling door de ondernemingskamer is geen benoeming. -/
  tijdelijkDoorOndernemingskamer : Bool := false
  deriving DecidableEq, Repr

/-- De verhouding wordt door deze benoeming evenwichtiger: er komt iemand bij van het geslacht dat het minst is vertegenwoordigd. -/
@[artikel "2:142b" 2]
def Quotumbenoeming.evenwichtiger (q : Quotumbenoeming) : Bool := if q.vrouw then decide (q.zittend.vrouwen < q.zittend.mannen) else decide (q.zittend.mannen < q.zittend.vrouwen)

/-- Art. 2:142b lid 1–4: hij of zij kan worden benoemd. Is de raad nog niet evenwichtig, dan alleen wie de verhouding verbetert, wie binnen acht jaar wordt herbenoemd, of iemand in uitzonderlijke omstandigheden (art. 2:135a lid 5). De raad is "nog niet evenwichtig" naar zijn huidige
leden. -/
@[artikel "2:142b" 1, artikel "2:142b" 2, artikel "2:142b" 3, artikel "2:142b" 4]
def Quotumbenoeming.kan (q : Quotumbenoeming) : Bool :=
  !q.nederlandseBeurs || q.tijdelijkDoorOndernemingskamer || q.zittend.evenwichtig || q.evenwichtiger || q.herbenoemingVan.any (q.jaar ≤ · + 8) || q.uitzonderlijk

/-- Art. 2:142b lid 6: wie wegens uitzonderlijke omstandigheden is benoemd, blijft hooguit twee jaar. -/
@[artikel "2:142b" 6]
def art2_142b_lid6_uiterlijk (benoemd : Dag) (termijnBesluit : Dag) (uitzonderlijk : Bool) : Dag := if uitzonderlijk then min termijnBesluit (Kalender.jarenLater benoemd 2) else termijnBesluit

/-- **In een raad met vijf mannen en één vrouw kan bij een beursfonds geen zesde man komen, en een tweede vrouw wel.** Een raad van vier is pas evenwichtig met twee van elk, omdat vier naar zes wordt afgerond. Wie al jaren zit, mag blijven. -/
theorem art2_142b_quotum : let q : Quotumbenoeming := { zittend := ⟨5, 1⟩, vrouw := false }
    q.kan = false ∧ ({ q with vrouw := true } : Quotumbenoeming).kan = true ∧ ({ q with nederlandseBeurs := false } : Quotumbenoeming).kan = true ∧ ({ q with herbenoemingVan := some 2018 } : Quotumbenoeming).kan = true ∧ ({ q with herbenoemingVan := some 2017 } : Quotumbenoeming).kan = false ∧
    ({ q with uitzonderlijk := art2_135a_uitzonderlijk false true } : Quotumbenoeming).kan = true ∧ ({ q with tijdelijkDoorOndernemingskamer := true } : Quotumbenoeming).kan = true ∧ ({ q with zittend := ⟨4, 2⟩ } : Quotumbenoeming).kan = true ∧
    ({ q with zittend := ⟨1, 5⟩ } : Quotumbenoeming).kan = true ∧ ({ q with zittend := ⟨1, 5⟩, vrouw := true } : Quotumbenoeming).kan = false ∧
    (Samenstelling.mk 3 1).evenwichtig = false ∧ (Samenstelling.mk 2 2).evenwichtig = true ∧ (Samenstelling.mk 2 1).evenwichtig = true ∧ (Samenstelling.mk 1 0).evenwichtig = true ∧ (Samenstelling.mk 2 0).evenwichtig = false ∧ (Samenstelling.mk 1 3).evenwichtig = false ∧
    art2_142b_minimum 3 = 1 ∧ art2_142b_minimum 4 = 2 ∧ art2_142b_minimum 6 = 2 ∧ art2_142b_minimum 7 = 3 := by decide

/-- **Een noodbenoeming duurt twee jaar, niet vier**; een besluit van een raad met een nietig benoemd lid blijft staan. -/
theorem art2_142b_nood : let d := Datum.nr ⟨2026, 5, 1⟩
    art2_142b_lid6_uiterlijk d (Datum.nr ⟨2030, 5, 1⟩) true = Datum.nr ⟨2028, 5, 1⟩ ∧ art2_142b_lid6_uiterlijk d (Datum.nr ⟨2030, 5, 1⟩) false = Datum.nr ⟨2030, 5, 1⟩ ∧ art2_142b_lid6_uiterlijk d (Datum.nr ⟨2027, 5, 1⟩) true = Datum.nr ⟨2027, 5, 1⟩ ∧
    besluitMetNietigBenoemde true {} = .geldig := by decide +kernel

/-- Waarvoor een grote nv een streefcijfer nodig heeft (art. 2:166 lid 2). -/
@[artikel "2:166" 2]
inductive Streefgroep where
  | bestuur | raadVanCommissarissen
  /-- Leidinggevenden die de nv zelf afbakent. -/
  | leidinggevenden
  deriving DecidableEq, Repr

/-- Het beleid van een vennootschap over de verdeling van zetels. -/
@[artikel "2:166" 2, artikel "2:166" 3, artikel "2:166" 4, artikel "2:166" 5]
structure Zetelbeleid where
  streefcijfers : List Streefgroep := []
  /-- De doelen zijn "passend en ambitieus" (oordeel). -/
  passendEnAmbitieus : Bool := true
  /-- Bestuur en raad bestaan elk uit één persoon en er is één gezamenlijk streefcijfer. -/
  gezamenlijkBijEenPersoon : Bool := false
  plan : Bool := true
  /-- De dag van het verslag aan de Sociaal-Economische Raad, met aantallen, doelen, plan en redenen van wat niet lukte. -/
  verslagAanSer : Option Dag := none
  /-- De groep heeft een hoofd dat deze plichten uitvoert. -/
  doorGroepshoofd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:166 lid 1–5: de vennootschap voldoet. `quotumGeldt`: art. 2:142b geldt voor de raad; dan is daarvoor geen streefcijfer nodig. -/
@[artikel "2:166" 1, artikel "2:166" 2, artikel "2:166" 3, artikel "2:166" 4, artikel "2:166" 5]
def Zetelbeleid.voldoet (z : Zetelbeleid) (jaren : List Jaarcijfers) (quotumGeldt : Bool) (eindeBoekjaar : Dag) : Bool :=
  !grootVoorLimiet jaren || z.doorGroepshoofd ||
    ([Streefgroep.bestuur, .raadVanCommissarissen, .leidinggevenden].all (fun g => z.streefcijfers.contains g || (g == .raadVanCommissarissen && quotumGeldt) || (g != .leidinggevenden && z.gezamenlijkBijEenPersoon)) && z.passendEnAmbitieus && z.plan &&
      z.verslagAanSer.any (· ≤ maandenNaAfloop eindeBoekjaar 10))

vereist WetOpDeSociaalEconomischeRaad voor Zetelbeleid.voldoet omdat "art. 2:166 lid 4: het jaarlijkse verslag aan de raad"

/-- **Een groot bedrijf buiten de beurs mag zelf kiezen hoeveel vrouwen het wil, maar moet wel kiezen en elk jaar vertellen hoe het gaat.** Het verslag over 2025 moet er uiterlijk op 31 oktober 2026 zijn. -/
theorem art2_166_streefcijfer : let groot : Jaarcijfers := ⟨30000000, 60000000, 300⟩; let j := [groot, groot]; let e := Datum.nr ⟨2025, 12, 31⟩; let o := Datum.nr ⟨2026, 10, 31⟩
    let z : Zetelbeleid := { streefcijfers := [.bestuur, .raadVanCommissarissen, .leidinggevenden], verslagAanSer := some o }
    z.voldoet j false e = true ∧ ({ z with verslagAanSer := some (o + 1) } : Zetelbeleid).voldoet j false e = false ∧ ({ z with verslagAanSer := none } : Zetelbeleid).voldoet j false e = false ∧ ({ z with plan := false } : Zetelbeleid).voldoet j false e = false ∧
    ({ z with passendEnAmbitieus := false } : Zetelbeleid).voldoet j false e = false ∧ ({ z with streefcijfers := [.bestuur, .leidinggevenden] } : Zetelbeleid).voldoet j false e = false ∧ ({ z with streefcijfers := [.bestuur, .leidinggevenden] } : Zetelbeleid).voldoet j true e = true ∧
    ({ z with streefcijfers := [.raadVanCommissarissen, .leidinggevenden] } : Zetelbeleid).voldoet j true e = false ∧ ({ z with streefcijfers := [.leidinggevenden], gezamenlijkBijEenPersoon := true } : Zetelbeleid).voldoet j false e = true ∧
    ({ z with streefcijfers := [], gezamenlijkBijEenPersoon := true } : Zetelbeleid).voldoet j false e = false ∧ ({} : Zetelbeleid).voldoet [groot] false e = true ∧ ({ doorGroepshoofd := true } : Zetelbeleid).voldoet j false e = true := by decide +kernel

/-! ## Transacties met verbonden partijen (art. 2:167–2:170) -/

/-- De verbonden partij in een transactie met een beursvennootschap. -/
@[artikel "2:167" 2, artikel "2:167" 3]
inductive VerbondenPartij where
  /-- Houders met zoveel van het geplaatste kapitaal samen. -/
  | aandeelhouder (kapitaal geplaatst : Nat)
  | bestuurder | commissaris
  /-- Verbonden volgens de internationale verslaggevingsstandaarden (IAS 24). -/
  | volgensStandaard
  | geen
  deriving DecidableEq, Repr

/-- Art. 2:167 lid 2 en 3 onder b: een verbonden partij; aandeelhouders in ieder geval vanaf een tiende van het kapitaal. -/
@[artikel "2:167" 2, artikel "2:167" 3]
def VerbondenPartij.verbonden : VerbondenPartij → Bool
  | .aandeelhouder k g => decide (g ≤ 10 * k)
  | .geen => false
  | _ => true

/-- Een transactie van een beursvennootschap of haar dochter. -/
@[artikel "2:167" 3, artikel "2:169" 1, artikel "2:169" 5, artikel "2:170"]
structure PartijTransactie where
  partij : VerbondenPartij
  /-- Informatie erover is voorwetenschap (art. 7 lid 1 van Verordening (EU) 596/2014), eventueel samen met andere transacties uit hetzelfde boekjaar met dezelfde partij (art. 2:167 lid 4). -/
  voorwetenschap : Bool
  normaleBedrijfsvoering : Bool := false
  normaleMarktvoorwaarden : Bool := false
  /-- Aangegaan door een dochter van de vennootschap (art. 2:170). -/
  doorDochter : Bool := false
  /-- Lid 5 onder a: tussen de vennootschap en een dochter. -/
  metDochter : Bool := false
  /-- Lid 5 onder b: beloning volgens art. 2:135 of 2:145. -/
  beloning : Bool := false
  /-- Lid 5 onder c: een kredietinstelling, op basis van stabiliteitsmaatregelen van de toezichthouder. -/
  bankStabiliteit : Bool := false
  /-- Lid 5 onder d: aan alle aandeelhouders onder dezelfde voorwaarden, met gelijke behandeling en het belang van de vennootschap gewaarborgd. -/
  aanAlleAandeelhouders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:167 lid 3 en 4 en 2:169 lid 1 en 5: de bijzondere regels gelden: materieel, niet normaal, en geen uitzondering. Normaal is een transactie alleen als zij zowel in de normale bedrijfsvoering als onder normale marktvoorwaarden is gedaan. -/
@[artikel "2:167" 3, artikel "2:167" 4, artikel "2:169" 1, artikel "2:169" 5]
def PartijTransactie.bijzonder (t : PartijTransactie) : Bool :=
  t.partij.verbonden && t.voorwetenschap && !(t.normaleBedrijfsvoering && t.normaleMarktvoorwaarden) && !(t.metDochter || t.beloning || t.bankStabiliteit || t.aanAlleAandeelhouders)

vereist WetOpHetFinancieelToezicht art "1:1" voor PartijTransactie.bijzonder omdat "art. 2:169 lid 5 onder c: de verordening bankentoezicht"

/-- Art. 2:169 lid 3 en 2:170: wie moet goedkeuren; `none`: niemand. Voor een transactie van een dochter verklaart art. 2:170 lid 3 en 4 niet van toepassing. -/
@[artikel "2:169" 3, artikel "2:170"]
def PartijTransactie.goedkeuringDoor (t : PartijTransactie) (raadAanwezig takenVerdeeld : Bool) : Option Vennootschapsorgaan :=
  if !t.bijzonder || t.doorDochter then none else if raadAanwezig then some .raadVanCommissarissen else if takenVerdeeld then some .bestuur else some .algemeneVergadering

/-- Een gegeven in de aankondiging (art. 2:169 lid 2). -/
@[artikel "2:169" 2]
inductive Transactiegegeven where
  /-- a -/ | aardRelatie
  /-- b -/ | naam
  /-- c -/ | datum
  /-- d -/ | waarde
  /-- e: wat nodig is om te beoordelen of zij redelijk en billijk is. -/ | beoordeling
  deriving DecidableEq, Repr

/-- Art. 2:169 lid 1 en 2 en 2:170: zij is op tijd en volledig openbaar gemaakt: op het moment van aangaan. -/
@[artikel "2:169" 1, artikel "2:169" 2, artikel "2:170"]
def PartijTransactie.openbaarVoldaan (t : PartijTransactie) (aangegaan : Dag) (openbaar : Option Dag) (vermeld : List Transactiegegeven) : Bool :=
  !t.bijzonder || (openbaar.any (· ≤ aangegaan) && [Transactiegegeven.aardRelatie, .naam, .datum, .waarde, .beoordeling].all vermeld.contains)

/-- Art. 2:169 lid 4: deze bestuurder, commissaris of aandeelhouder besluit mee: niet als hij bij de transactie betrokken is. Kan het orgaan daardoor niet besluiten, dan schuift het door zoals bij een tegenstrijdig belang. -/
@[artikel "2:169" 4]
def art2_169_lid4_beslisser (bestuursbesluit : Bool) (ledenBetrokken : List Bool) (raadAanwezig statutenAnders : Bool) : OrgaanVereniging := beslisserBijBelang bestuursbesluit (ledenBetrokken.map (⟨·⟩)) raadAanwezig statutenAnders

/-- Art. 2:168: wie de interne procedure vaststelt waarmee periodiek wordt bekeken of "normale" transacties dat echt zijn. -/
@[artikel "2:168"]
def art2_168_procedureDoor (takenVerdeeld : Bool) : Vennootschapsorgaan := if takenVerdeeld then .bestuur else .raadVanCommissarissen

/-- **Een grootaandeelhouder die een pand aan de beurs-nv verkoopt, moet de beleggers dat meteen laten weten, en de commissarissen beslissen.** Een gewone marktprijs is niet genoeg: het moet ook tot het gewone werk horen. Met negen procent is hij niet vanzelf verbonden. -/
theorem art2_169_pand : let t : PartijTransactie := { partij := .aandeelhouder 10 100, voorwetenschap := true }
    t.goedkeuringDoor true false = some .raadVanCommissarissen ∧ t.goedkeuringDoor false true = some .bestuur ∧ t.goedkeuringDoor false false = some .algemeneVergadering ∧ ({ t with partij := .aandeelhouder 9 100 } : PartijTransactie).bijzonder = false ∧
    ({ t with normaleMarktvoorwaarden := true } : PartijTransactie).bijzonder = true ∧ ({ t with normaleBedrijfsvoering := true } : PartijTransactie).bijzonder = true ∧ ({ t with normaleMarktvoorwaarden := true, normaleBedrijfsvoering := true } : PartijTransactie).bijzonder = false ∧
    ({ t with voorwetenschap := false } : PartijTransactie).bijzonder = false ∧ ({ t with metDochter := true } : PartijTransactie).bijzonder = false ∧ ({ t with beloning := true } : PartijTransactie).bijzonder = false ∧ ({ t with bankStabiliteit := true } : PartijTransactie).bijzonder = false ∧
    ({ t with aanAlleAandeelhouders := true } : PartijTransactie).bijzonder = false ∧ ({ t with doorDochter := true } : PartijTransactie).goedkeuringDoor true false = none ∧
    ({ t with partij := .bestuurder } : PartijTransactie).bijzonder = true ∧ ({ t with partij := .commissaris } : PartijTransactie).bijzonder = true ∧ ({ t with partij := .volgensStandaard } : PartijTransactie).bijzonder = true ∧ ({ t with partij := .geen } : PartijTransactie).bijzonder = false := by decide

/-- **Doet een dochter de deal, dan hoeft niemand goed te keuren, maar de markt moet het wel horen** (art. 2:170 noemt alleen art. 2:168 en 2:169 lid 1, 2 en 5). Een aankondiging zonder naam telt niet, en een dag te laat ook niet. -/
theorem art2_170_dochter (d : Dag) : let t : PartijTransactie := { partij := .bestuurder, voorwetenschap := true, doorDochter := true }; let alles : List Transactiegegeven := [.aardRelatie, .naam, .datum, .waarde, .beoordeling]
    t.goedkeuringDoor true false = none ∧ t.openbaarVoldaan d (some d) alles = true ∧ t.openbaarVoldaan d (some (d + 1)) alles = false ∧ t.openbaarVoldaan d none alles = false ∧ t.openbaarVoldaan d (some d) [.aardRelatie, .datum, .waarde, .beoordeling] = false ∧
    ({ t with voorwetenschap := false } : PartijTransactie).openbaarVoldaan d none [] = true ∧ art2_169_lid4_beslisser false [true, true] true false = .algemeneVergadering ∧ art2_169_lid4_beslisser false [true, false] true false = .raadVanCommissarissen ∧
    art2_169_lid4_beslisser true [true] true false = .raadVanCommissarissen ∧ art2_168_procedureDoor true = .bestuur ∧ art2_168_procedureDoor false = .raadVanCommissarissen := by
  simp [PartijTransactie.goedkeuringDoor, PartijTransactie.openbaarVoldaan, PartijTransactie.bijzonder, VerbondenPartij.verbonden, art2_169_lid4_beslisser, beslisserBijBelang, art2_44_en_47_beslisser, Orgaanlid.doetMee, art2_168_procedureDoor]

/-! ## Grenzen -/

/-- **Bij gelijke aantallen maakt niemand de raad evenwichtiger**, en met 9,9 procent is een aandeelhouder niet vanzelf verbonden. -/
theorem art2_142b_en_167_grens (v : Bool) : Quotumbenoeming.evenwichtiger { zittend := ⟨2, 2⟩, vrouw := v } = false ∧ (VerbondenPartij.aandeelhouder 99 1000).verbonden = false ∧ (VerbondenPartij.aandeelhouder 100 1000).verbonden = true := by cases v <;> decide

end Wetgeving.BurgerlijkWetboek
