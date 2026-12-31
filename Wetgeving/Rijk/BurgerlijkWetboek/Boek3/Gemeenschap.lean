import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging

/-!
# Burgerlijk Wetboek Boek 3, titel 7, afdeling 1 en 2: gemeenschap (art. 3:166–3:194)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Aandelen zijn gehele getallen in een `Deelgenootschap`: wie 1 van de 3 heeft, krijgt een derde. `Deelgenootschap.deel` verdeelt opbrengsten, kosten en schade naar evenredigheid (art. 3:172 en 3:188). Bedragen in centen, naar beneden afgerond. De nietige en vernietigbare verdeling staat in
`Verdeling.lean`. Bewind over de gemeenschap (art. 3:168 lid 5) verwijst naar Boek 4 (`Boek4/TestamentairBewind.lean`); zie `Geleendbewind` in `Samenhang/ErfrechtEnGemeenschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Deelgenoten en aandelen (art. 3:166 en 3:167) -/

/-- Iemand met een aandeel. Zonder afwijkende rechtsverhouding zijn de aandelen gelijk (art. 3:166 lid 2). -/
@[artikel "3:166" 2]
structure Deelgenoot where
  naam : String
  aandeel : Nat := 1
  deriving DecidableEq, Repr

/-- Een gemeenschap: goederen die aan twee of meer deelgenoten samen toebehoren (art. 3:166 lid 1). Zij gedragen zich tegenover elkaar redelijk en billijk (lid 3, art. 6:2). -/
@[artikel "3:166" 1, artikel "3:166" 3]
structure Deelgenootschap where
  deelgenoten : List Deelgenoot
  goederen : List Goed := []
  deriving DecidableEq, Repr

@[artikel "3:166" 1]
def Deelgenootschap.isGemeenschap (g : Deelgenootschap) : Bool := decide (2 ≤ g.deelgenoten.length) && !g.goederen.isEmpty

def Deelgenootschap.totaal (g : Deelgenootschap) : Nat := (g.deelgenoten.map (·.aandeel)).sum

/-- Art. 3:172: het deel van een bedrag dat een deelgenoot krijgt of draagt, tenzij een regeling anders bepaalt. -/
@[artikel "3:172"]
def Deelgenootschap.deel (g : Deelgenootschap) (bedrag : Nat) (d : Deelgenoot) : Nat := bedrag * d.aandeel / g.totaal

/-- **Alle delen samen zijn nooit meer dan er te verdelen valt**, bij welke aandelen ook. -/
theorem art3_172_nietMeer (g : Deelgenootschap) (b : Nat) : (g.deelgenoten.map (g.deel b)).sum ≤ b := by
  have h := evenredig_nietMeer b (g.deelgenoten.map (·.aandeel))
  rw [evenredig, List.map_map] at h
  exact h

/-- Art. 3:167: wat in de plaats komt van een gemeenschappelijk goed, zoals een verzekeringsuitkering, hoort er ook bij. -/
@[artikel "3:167"]
def art3_167_hoortErbij (treedtInPlaatsVan : Option Goed) (g : Deelgenootschap) : Bool := treedtInPlaatsVan.any g.goederen.contains

/-! ## Gebruik en beheer (art. 3:168–3:173) -/

/-- Een regeling van genot, gebruik en beheer (art. 3:168). -/
@[artikel "3:168" 1, artikel "3:168" 2]
inductive Beheersregeling where
  | geen
  /-- Lid 1: bij overeenkomst. `beheerders`: wie het beheer kreeg; leeg als daarover niets is bepaald. -/
  | overeenkomst (beheerders : List String)
  /-- Lid 2: door de kantonrechter, op verzoek van de meest gerede partij en voor zover een overeenkomst ontbreekt, zo nodig met bewind. -/
  | kantonrechter (beheerders : List String) (metBewind : Bool)
  deriving DecidableEq, Repr

@[artikel "3:168" 1, artikel "3:168" 2]
def Beheersregeling.beheerders : Beheersregeling → List String
  | .geen => []
  | .overeenkomst b | .kantonrechter b _ => b

/-- Art. 3:168 lid 2–5: wat de kantonrechter mag doen. Een regeling treffen alleen waar een overeenkomst ontbreekt; wijzigen alleen bij onvoorziene omstandigheden; bewind opheffen op verzoek van één deelgenoot (dat kan ook door een gezamenlijk besluit). -/
@[artikel "3:168" 2, artikel "3:168" 3, artikel "3:168" 5]
inductive Kantonrechterverzoek where
  | regelingTreffen (overeenkomstRegeltDit : Bool)
  | regelingWijzigen (onvoorzieneOmstandigheden : Bool)
  | bewindOpheffen
  deriving DecidableEq, Repr

@[artikel "3:168" 2, artikel "3:168" 3, artikel "3:168" 5]
def Kantonrechterverzoek.toewijsbaar : Kantonrechterverzoek → Bool
  | .regelingTreffen geregeld => !geregeld
  | .regelingWijzigen onvoorzien => onvoorzien
  | .bewindOpheffen => true

/-- Art. 3:168 lid 4: een regeling bindt ook wie een aandeel overneemt. Hetzelfde geldt voor een verbod om over het aandeel te beschikken (art. 3:175 lid 2 en 3:191 lid 2) en voor de afspraak om niet te verdelen (art. 3:178 lid 5). -/
@[artikel "3:168" 4, artikel "3:175" 2, artikel "3:191" 2, artikel "3:178" 5]
def regelingBindtVerkrijger (verkregenDoorUitwinning gaatOverBeschikkenOverAandeel : Bool) : Bool := !(verkregenDoorUitwinning && gaatOverBeschikkenOverAandeel)

/-- Art. 3:169: ieder mag het goed gebruiken als dat samengaat met het recht van de anderen, tenzij een regeling anders bepaalt (`regeling`: wat die voor hem zegt). -/
@[artikel "3:169"]
def art3_169_magGebruiken (regeling : Option Bool) (verenigbaarMetAnderen : Bool) : Bool := regeling.getD verenigbaarMetAnderen

/-- Een handeling voor of met een gemeenschappelijk goed (art. 3:170 en 3:171). -/
@[artikel "3:170" 1, artikel "3:170" 2, artikel "3:170" 3, artikel "3:171"]
inductive Gemeenschapshandeling where
  /-- Lid 1: gewoon onderhoud, behoud, of wat geen uitstel kan lijden. -/
  | onderhoudBehoudOfSpoed
  /-- Lid 1: verjaring stuiten. -/
  | verjaringStuiten
  /-- Lid 2: beheer: de normale exploitatie, en betalingen aan de gemeenschap aannemen. -/
  | beheer
  /-- Art. 3:171: procederen ten behoeve van de gemeenschap. -/
  | procederen
  /-- Lid 3: al het andere, zoals verkopen, bezwaren of slopen. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:170 en 3:171: mogen deze deelgenoten samen de handeling verrichten? Kent een regeling het beheer aan iemand toe, dan procedeert ook alleen die, tenzij de regeling dat anders bepaalt (`procederenVrij`). -/
@[artikel "3:170" 1, artikel "3:170" 2, artikel "3:170" 3, artikel "3:171"]
def Deelgenootschap.magHandelen (g : Deelgenootschap) (r : Beheersregeling) (wie : List String) (h : Gemeenschapshandeling) (procederenVrij : Bool := false) : Bool :=
  let allen := g.deelgenoten.all (wie.contains ·.naam)
  let iemand := g.deelgenoten.any (wie.contains ·.naam)
  let beheerders := !r.beheerders.isEmpty && r.beheerders.all wie.contains
  match h with
  | .onderhoudBehoudOfSpoed | .verjaringStuiten => iemand
  | .beheer => if r.beheerders.isEmpty then allen else beheerders
  | .procederen => if r.beheerders.isEmpty || procederenVrij then iemand else beheerders
  | .anders => allen

def voorbeeldBoedel : Deelgenootschap := { deelgenoten := [{ naam := "A" }, { naam := "B" }, { naam := "C" }], goederen := [voorbeeldGrond] }

/-- **Twee van de drie erfgenamen kunnen het huis niet verkopen of verhuren, maar één kan wel de lekkage laten repareren en een schuldenaar dagvaarden.** De meerderheid beslist nergens. -/
theorem art3_170_meerderheid : voorbeeldBoedel.magHandelen .geen ["A", "B"] .anders = false ∧ voorbeeldBoedel.magHandelen .geen ["A", "B"] .beheer = false ∧
    voorbeeldBoedel.magHandelen .geen ["A"] .onderhoudBehoudOfSpoed = true ∧ voorbeeldBoedel.magHandelen .geen ["A"] .procederen = true := by decide

/-- **Wie het beheer uit handen geeft, geeft ook het procederen uit handen, maar het stuiten van verjaring niet.** -/
theorem art3_171_beheerder : voorbeeldBoedel.magHandelen (.overeenkomst ["B"]) ["A"] .procederen = false ∧ voorbeeldBoedel.magHandelen (.overeenkomst ["B"]) ["A"] .verjaringStuiten = true ∧
    voorbeeldBoedel.magHandelen (.overeenkomst ["B"]) ["B"] .anders = false := by decide

/-- Art. 3:173: rekening en verantwoording van de deelgenoot die voor de anderen beheerde: elk jaar, en in elk geval aan het einde. -/
@[artikel "3:173"]
def art3_173_kanVorderen (vorige : Dag) (beheerGeeindigd : Bool) (op : Dag) : Bool := beheerGeeindigd || decide (jarenLater vorige 1 ≤ op)

/-! ## Te gelde maken en beschikken (art. 3:174–3:177) -/

/-- Een machtiging die een deelgenoot aan de rechter vraagt (art. 3:174). -/
@[artikel "3:174" 1, artikel "3:174" 2]
inductive Machtigingsverzoek where
  /-- Lid 1: verkopen, voor een schuld van de gemeenschap of om een andere gewichtige reden. -/
  | teGeldeMaken (schuldVanGemeenschap andereGewichtigeReden : Bool)
  /-- Lid 1: een ander met een bijzondere band neemt het goed over tegen de geschatte waarde. -/
  | overneming (bijzondereWaarde bereidTegenGeschatteWaarde : Bool)
  /-- Lid 2: pand of hypotheek, voor een schuld die er al is of die nodig is om een goed te behouden. -/
  | bezwaren (schuldVanGemeenschap bestaatOfNodigVoorBehoud : Bool)
  deriving DecidableEq, Repr

@[artikel "3:174" 1, artikel "3:174" 2]
def Machtigingsverzoek.mogelijk : Machtigingsverzoek → Bool
  | .teGeldeMaken a b => a || b
  | .overneming a b | .bezwaren a b => a && b

/-- **Verkopen mag om elke gewichtige reden, een hypotheek vestigen alleen voor een schuld van de gemeenschap.** -/
theorem art3_174_bezwaren (b : Bool) : (Machtigingsverzoek.teGeldeMaken false true).mogelijk = true ∧ (Machtigingsverzoek.bezwaren false b).mogelijk = false := ⟨rfl, rfl⟩

/-- Welke soort gemeenschap het is (art. 3:189). -/
@[artikel "3:189" 1, artikel "3:189" 2]
inductive Gemeenschapssoort where
  /-- Een gewone gemeenschap, zoals een samen gekocht huis. -/
  | gewoon
  /-- De huwelijksgemeenschap (Boek 1, titel 7) of die van een geregistreerd partnerschap. -/
  | huwelijkOfPartnerschap (ontbonden : Bool)
  /-- Maatschap of vennootschap. -/
  | maatschapOfVennootschap (ontbonden : Bool)
  | rederij (ontbonden : Bool)
  /-- Een in appartementsrechten gesplitst gebouw. -/
  | appartementen (splitsingOpgeheven : Bool)
  | nalatenschap
  deriving DecidableEq, Repr

/-- Art. 3:189 lid 1: geldt titel 7? -/
@[artikel "3:189" 1]
def Gemeenschapssoort.titel7 : Gemeenschapssoort → Bool
  | .gewoon | .nalatenschap => true
  | .huwelijkOfPartnerschap b | .maatschapOfVennootschap b | .rederij b | .appartementen b => b

/-- Art. 3:189 lid 2: geldt ook afdeling 2, voor de bijzondere gemeenschappen? -/
@[artikel "3:189" 2]
def Gemeenschapssoort.bijzonder (s : Gemeenschapssoort) : Bool := s.titel7 && s != .gewoon

/-- **Zolang het huwelijk duurt kan een echtgenoot geen verdeling vorderen; na de ontbinding wel.** -/
theorem art3_189_huwelijk : (Gemeenschapssoort.huwelijkOfPartnerschap false).titel7 = false ∧ (Gemeenschapssoort.huwelijkOfPartnerschap true).bijzonder = true := by decide

/-- Waarover een deelgenoot beschikt. -/
@[artikel "3:175" 1, artikel "3:190" 1, artikel "3:190" 2, artikel "3:191" 1]
inductive Aandeelbeschikking where
  /-- Zijn aandeel in één goed overdragen. -/
  | aandeelInGoed
  /-- Pand of hypotheek op zijn aandeel in één goed. -/
  | zekerheidOpAandeelInGoed
  /-- Zijn aandeel in de hele gemeenschap. -/
  | aandeelInGeheel
  deriving DecidableEq, Repr

/-- Art. 3:175 lid 1, 3:190 en 3:191 lid 1: kan hij dat alleen? Bij een gewone gemeenschap beslist de rechtsverhouding; bij een bijzondere niet per goed, behalve voor pand en hypotheek. -/
@[artikel "3:175" 1, artikel "3:190" 1, artikel "3:190" 2, artikel "3:191" 1]
def art3_175_kanBeschikken (s : Gemeenschapssoort) (b : Aandeelbeschikking) (toestemmingAllen rechtsverhoudingVerzet : Bool) : Bool := s.titel7 && (toestemmingAllen || match b with
  | .aandeelInGoed => !s.bijzonder && !rechtsverhoudingVerzet
  | .zekerheidOpAandeelInGoed => s.bijzonder || !rechtsverhoudingVerzet
  | .aandeelInGeheel => !rechtsverhoudingVerzet)

/-- **Een erfgenaam kan zijn deel van het huis niet apart verkopen, zijn deel van de hele erfenis wel; wie samen een huis kocht, kan zijn helft gewoon verkopen.** -/
theorem art3_190_erfgenaam : art3_175_kanBeschikken .nalatenschap .aandeelInGoed false false = false ∧ art3_175_kanBeschikken .nalatenschap .aandeelInGeheel false false = true ∧
    art3_175_kanBeschikken .gewoon .aandeelInGoed false false = true := by decide

/-- Art. 3:190 lid 2: de hypotheekhouder op zo'n aandeel kan niet verkopen zolang het goed gemeenschappelijk is, tenzij de anderen toestemmen. -/
@[artikel "3:190" 2]
def art3_190_lid2_magVerkopen (nogInGemeenschap anderenStemmenToe : Bool) : Bool := !nogInGemeenschap || anderenStemmenToe

/-- Art. 3:175 lid 3, 3:190 lid 1 en 3:191 lid 1: kunnen schuldeisers van een deelgenoot zijn aandeel uitwinnen? Bij een gewone gemeenschap altijd, zelfs als hij er zelf niet over mocht beschikken. -/
@[artikel "3:175" 3, artikel "3:190" 1, artikel "3:191" 1]
def art3_175_uitwinbaar (s : Gemeenschapssoort) (geheel toestemmingAllen rechtsverhoudingVerzet : Bool) : Bool := s.titel7 && (!s.bijzonder || toestemmingAllen || (geheel && !rechtsverhoudingVerzet))

/-- **Een onderling verkoopverbod houdt bij een gewone gemeenschap de deelgenoot tegen, maar zijn schuldeisers niet.** En wie bij de executie koopt, is er zelf ook niet aan gebonden (art. 3:175 lid 3, tweede zin). -/
theorem art3_175_schuldeiser : art3_175_kanBeschikken .gewoon .aandeelInGoed false true = false ∧ art3_175_uitwinbaar .gewoon false false true = true ∧ regelingBindtVerkrijger true true = false := by decide

/-- Art. 3:176 lid 1: de verkrijger van een aandeel, of van een beperkt recht erop, meldt dat onverwijld aan de anderen of aan de beheerder. Dit en lid 2 gelden niet als alle aandelen samen worden uitgewonnen (lid 3). -/
@[artikel "3:176" 1, artikel "3:176" 3]
def art3_176_meldplicht (alleAandelenUitgewonnen : Bool) : Bool := !alleAandelenUitgewonnen

/-- Art. 3:176 lid 2 en 3: wat de verkrijger moet betalen van de schuld van zijn voorganger aan de gemeenschap. Beiden zijn hoofdelijk aansprakelijk; de verkrijger kan ervan af door zijn aandeel op eigen kosten aan de anderen over te dragen. -/
@[artikel "3:176" 2, artikel "3:176" 3]
def art3_176_schuldVerkrijger (schuldVervreemder : Nat) (aandeelAanAnderenOvergedragen alleAandelenUitgewonnen : Bool) : Nat :=
  if aandeelAanAnderenOvergedragen || alleAandelenUitgewonnen then 0 else schuldVervreemder

/-- **Wie een aandeel in een boedel koopt, koopt ook de schulden van de verkoper aan die boedel.** -/
theorem art3_176_schuldMee (s : Nat) : art3_176_schuldVerkrijger s false false = s := rfl

/-- Art. 3:177 lid 1: wat gebeurt er bij verdeling of overdracht met een beperkt recht op één aandeel? Het rust voortaan op het deel dat die deelgenoot krijgt en verdwijnt van de rest. In procenten van het goed: `verkregenDoorDeelgenoot`. -/
@[artikel "3:177" 1]
def art3_177_bezwaardDeel (verkregenDoorDeelgenoot : Nat) : Nat := verkregenDoorDeelgenoot

/-- **Een hypotheek op een half huis wordt een hypotheek op het hele huis als de schuldenaar het krijgt toegedeeld, en verdwijnt als de ander het krijgt.** Daarom moet de hypotheekhouder meewerken (lid 2). -/
theorem art3_177_halfHuis : art3_177_bezwaardDeel 100 = 100 ∧ art3_177_bezwaardDeel 0 = 0 := ⟨rfl, rfl⟩

/-- Art. 3:177 lid 2: moet de beperkt gerechtigde meewerken? Altijd bij een verdeling; bij een overdracht alleen als de deelgenoten zich daartoe pas na de bezwaring verplichtten. -/
@[artikel "3:177" 2]
def art3_177_medewerkingNodig (verdeling verplichtNaBezwaring : Bool) : Bool := verdeling || verplichtNaBezwaring

/-- Art. 3:177 lid 3: pand of hypotheek voor wat de een de ander door de verdeling schuldig is, gaat voor op een ouder beperkt recht op zijn aandeel, als het samen met de levering wordt gevestigd. -/
@[artikel "3:177" 3]
def art3_177_lid3_gaatVoor (bedongenBijToedeling voorSchuldUitVerdeling gelijktijdigMetLevering : Bool) : Bool := bedongenBijToedeling && voorSchuldUitVerdeling && gelijktijdigMetLevering

/-! ## Verdeling vorderen (art. 3:178–3:181) -/

/-- Wie verdeling vordert (art. 3:178 lid 1 en 3:180). -/
@[artikel "3:178" 1, artikel "3:180" 1]
inductive Verdelingseiser where
  | deelgenoot
  | beperktGerechtigdeOpAandeel
  /-- Art. 3:180: een schuldeiser met een opeisbare vordering, niet verder dan voor zijn verhaal nodig. -/
  | schuldeiserVanDeelgenoot (opeisbaar : Bool)
  deriving DecidableEq, Repr

/-- Wat een vordering tot verdeling tijdelijk tegenhoudt (art. 3:178 lid 3–5): een beslissing van de rechter of een afspraak. -/
@[artikel "3:178" 3, artikel "3:178" 4, artikel "3:178" 5]
structure Verdelingsuitsluiting where
  doorRechter : Bool
  van : Dag
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 3:178 lid 3 en 5: per keer hoogstens drie jaar door de rechter of vijf jaar bij overeenkomst; herhalen mag. Leeskeuze: van een te lange uitsluiting blijft het toegestane deel over; andere lezing: zij is geheel nietig (art. 3:41 en 3:42 beslissen dat). -/
@[artikel "3:178" 3, artikel "3:178" 5]
def Verdelingsuitsluiting.geldt (u : Verdelingsuitsluiting) (op : Dag) : Bool :=
  decide (u.van ≤ op) && decide (op ≤ u.tot) && decide (op ≤ jarenLater u.van (if u.doorRechter then 3 else 5))

/-- Art. 3:178 lid 1 en 3:180 lid 1: kan verdeling nu worden gevorderd? Een afspraak onder de deelgenoten bindt een schuldeiser niet: art. 3:180 verklaart alleen lid 3 (de rechter) van toepassing. Leeskeuze; de andere lezing laat de afspraak ook tegenover hem gelden. -/
@[artikel "3:178" 1, artikel "3:178" 4, artikel "3:180" 1]
def Verdelingseiser.kanVorderen (e : Verdelingseiser) (aardVerzet : Bool) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool := match e with
  | .deelgenoot | .beperktGerechtigdeOpAandeel => !aardVerzet && uitsluitingen.all (!·.geldt op)
  | .schuldeiserVanDeelgenoot opeisbaar => opeisbaar && !aardVerzet && uitsluitingen.all fun u => !(u.doorRechter && u.geldt op)

/-- **Niemand hoeft in een gemeenschap te blijven.** Zonder uitsluiting kan elke deelgenoot op elk moment verdeling vorderen. -/
theorem art3_178_teAllenTijde (op : Dag) : Verdelingseiser.deelgenoot.kanVorderen false [] op = true := rfl

/-- **"Wij verdelen het huis nooit" werkt hoogstens vijf jaar.** -/
theorem art3_178_nooit (v t op : Dag) (h : jarenLater v 5 < op) : Verdelingseiser.deelgenoot.kanVorderen false [{ doorRechter := false, van := v, tot := t }] op = true := by
  simp [Verdelingseiser.kanVorderen, Verdelingsuitsluiting.geldt, Nat.not_le.2 h]

/-- Art. 3:178 lid 3 en 4: de rechter sluit verdeling uit op verlangen van een deelgenoot, als de getroffen belangen aanmerkelijk groter zijn dan de gediende. Bij een schuldeiser geldt dit ook (art. 3:180 lid 1, tweede zin). Is er geen geding, dan op verzoek bij de rechter die bevoegd zou zijn. -/
@[artikel "3:178" 3, artikel "3:178" 4, artikel "3:180" 1]
def art3_178_rechterKanUitsluiten (verlangdDoorDeelgenoot getroffenAanmerkelijkGroter : Bool) : Bool := verlangdDoorDeelgenoot && getroffenAanmerkelijkGroter

/-- Art. 3:178 lid 2: eerst de opeisbare schulden betalen, als een deelgenoot dat wil en de rechter het bepaalt. -/
@[artikel "3:178" 2]
def art3_178_eerstBetalen (schuldOpeisbaar voorRekeningVanGemeenschap rechterBepaalt : Bool) : Bool := schuldOpeisbaar && voorRekeningVanGemeenschap && rechterBepaalt

/-- Art. 3:179 lid 1 en 2: ieder kan verlangen dat alles wordt meegenomen, tenzij er gewichtige redenen zijn voor een deel of een goed onverdeeld moet blijven. Is iets vergeten, dan is er alleen een nadere verdeling; de eerste blijft geldig. -/
@[artikel "3:179" 1, artikel "3:179" 2]
def art3_179_meeverdeeld (verlangd gewichtigeRedenenVoorDeel moetOnverdeeldBlijven : Bool) : Bool := verlangd && !gewichtigeRedenenVoorDeel && !moetOnverdeeldBlijven

/-- Art. 3:179 lid 3 (met art. 6:155 e.v., schuldoverneming): een schuld toedelen aan één deelgenoot bevrijdt de anderen tegenover de schuldeiser alleen als die toestemt. -/
@[artikel "3:179" 3]
def art3_179_anderenBevrijd (schuldeiserStemtToe : Bool) : Bool := schuldeiserStemtToe

/-- Wie aan een verdeling moet meewerken. -/
@[artikel "3:177" 2, artikel "3:180" 2, artikel "3:183" 1]
inductive Medewerker where
  | deelgenoot (naam : String)
  /-- Art. 3:177 lid 2. -/
  | beperktGerechtigde
  /-- Art. 3:180 lid 2: de schuldeiser die een bevel tot verdeling kreeg. -/
  | schuldeiserMetBevel
  deriving DecidableEq, Repr

/-- Alle mensen wier medewerking nodig is. -/
@[artikel "3:177" 2, artikel "3:180" 2]
def Deelgenootschap.medewerkers (g : Deelgenootschap) (beperktRechtOpAandeel schuldeiserMetBevel : Bool) : List Medewerker :=
  g.deelgenoten.map (.deelgenoot ·.naam) ++ (if beperktRechtOpAandeel then [.beperktGerechtigde] else []) ++ if schuldeiserMetBevel then [.schuldeiserMetBevel] else []

/-- Art. 3:181 lid 1: is de verdeling bevolen en werkt iemand niet mee, dan benoemt de rechter een onzijdig persoon die hem vertegenwoordigt. Het aantal is het aantal groepen met tegenstrijdige belangen onder de weigeraars. De beloning stelt de rechter vast (lid 3). -/
@[artikel "3:181" 1, artikel "3:181" 3]
def art3_181_aantalOnzijdigePersonen (bevolen : Bool) (weigeraars : List String) (tegenstrijdigeBelangen : Bool) : Nat :=
  if !bevolen then 0 else if tegenstrijdigeBelangen then weigeraars.length else min 1 weigeraars.length

/-- **Weigeren houdt een bevolen verdeling niet tegen.** -/
theorem art3_181_weigeren (n : String) (ns : List String) (b : Bool) : 0 < art3_181_aantalOnzijdigePersonen true (n :: ns) b := by cases b <;> simp [art3_181_aantalOnzijdigePersonen] <;> omega

/-- Art. 3:181 lid 2: de onzijdige persoon neemt in ontvangst wat zijn vertegenwoordigde krijgt en voert er het bewind over volgens art. 1:410 (de afwezige), tot hij het kan afgeven. -/
@[artikel "3:181" 2]
def art3_181_bewind (ontvangen afgegeven : Bool) : Bool := ontvangen && !afgegeven

/-! ## De verdeling zelf (art. 3:182–3:187) -/

/-- Een rechtshandeling over goederen van de gemeenschap (art. 3:182). -/
@[artikel "3:182"]
structure Verdelingshandeling where
  /-- Alle deelgenoten werken mee, zelf of vertegenwoordigd. -/
  allenWerkenMee : Bool
  /-- Een of meer van hen krijgen een goed met uitsluiting van de anderen. -/
  exclusiefVerkregen : Bool
  /-- De handeling betaalt een schuld van de gemeenschap aan een deelgenoot die niet zelf uit een verdeling komt. -/
  betaaltSchuldAanDeelgenoot : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:182"]
def Verdelingshandeling.isVerdeling (v : Verdelingshandeling) : Bool := v.allenWerkenMee && v.exclusiefVerkregen && !v.betaaltSchuldAanDeelgenoot

/-- **Ook een koop kan een verdeling zijn**: het etiket telt niet, alleen wie meedoet en wie krijgt. Verkoop aan een buitenstaander is dat nooit. -/
theorem art3_182_buitenstaander (a s : Bool) : Verdelingshandeling.isVerdeling ⟨a, false, s⟩ = false := by simp [Verdelingshandeling.isVerdeling]

/-- Hoe iemand bij de verdeling is betrokken (art. 3:183). -/
@[artikel "3:183" 1, artikel "3:183" 2]
inductive Deelname where
  /-- Vrij beheer over zijn goederen, zelf of via iemand die hij aanwees. -/
  | vrijBeheer
  /-- Een bewindvoerder over zijn recht; `metMachtiging`: met de vereiste toestemming of machtiging. -/
  | bewindvoerder (metMachtiging : Bool)
  /-- Zonder vrij beheer, zoals een minderjarige. -/
  | zonderVrijBeheer
  /-- Werkt niet mee. -/
  | afwezig
  deriving DecidableEq, Repr

/-- De vorm van de verdeling (art. 3:183). -/
@[artikel "3:183" 1, artikel "3:183" 2]
inductive Verdelingsvorm where
  | vormvrij
  /-- Een notariële akte, goedgekeurd door de kantonrechter; de rechter kan anders bepalen. -/
  | notarieelMetGoedkeuring
  deriving DecidableEq, Repr

@[artikel "3:183" 1, artikel "3:183" 2]
def vereisteVerdelingsvorm (ds : List Deelname) (rechterBepaaltAnders : Bool := false) : Verdelingsvorm :=
  if rechterBepaaltAnders || ds.all (fun d => d == .vrijBeheer || d == .bewindvoerder true) then .vormvrij else .notarieelMetGoedkeuring

/-- **Volwassen erfgenamen verdelen aan de keukentafel; zit er één kind tussen, dan is een notaris nodig.** -/
theorem art3_183_kind (n : Nat) : vereisteVerdelingsvorm (List.replicate n .vrijBeheer) = .vormvrij ∧ vereisteVerdelingsvorm (.zonderVrijBeheer :: List.replicate n .vrijBeheer) = .notarieelMetGoedkeuring := by
  simp [vereisteVerdelingsvorm]

/-- Art. 3:184: wat een deelgenoot aan de gemeenschap schuldig is, wordt op verlangen van een ander op zijn aandeel toegerekend, ook als hij het niet kan betalen. `contant`: de contante waarde bij een schuld met een datum. Een schuld onder een nog niet vervulde opschortende voorwaarde telt niet. -/
@[artikel "3:184" 1, artikel "3:184" 2]
def art3_184_toerekening (verlangd : Bool) (contant : Nat) (voorwaardelijk : Bool) : Nat := if verlangd && !voorwaardelijk then contant else 0

/-- Wat een deelgenoot met een schuld aan de boedel overhoudt: zijn deel van de goederen én die schuld, min de schuld. -/
@[artikel "3:184" 1]
def Deelgenootschap.naToerekening (g : Deelgenootschap) (goederen schuld : Nat) (d : Deelgenoot) : Int := (g.deel (goederen + schuld) d : Int) - schuld

/-- **Een zoon die € 30.000 van zijn moeder leende, krijgt van een boedel van € 90.000 niets meer dan € 10.000**: drie erfgenamen delen € 120.000 en hij heeft al € 30.000. -/
theorem art3_184_lening : voorbeeldBoedel.naToerekening 90000 30000 { naam := "A" } = 10000 ∧ voorbeeldBoedel.deel (90000 + 30000) { naam := "B" } = 40000 := by decide

/-- Hoe de rechter kan verdelen als men het niet eens wordt (art. 3:185 lid 2). -/
@[artikel "3:185" 1, artikel "3:185" 2]
inductive Verdelingswijze where
  /-- a: ieder een stuk van het goed. -/
  | inStukken
  /-- b: de een krijgt meer en betaalt de overwaarde. -/
  | overbedeling
  /-- c: verkopen en de netto-opbrengst delen. -/
  | verkoop
  deriving DecidableEq, Repr

/-- Art. 3:185 lid 2 onder b: wat de overbedeelde moet betalen: de waarde van wat hij krijgt boven zijn aandeel. Lid 3: zo nodig in termijnen, met zekerheid. -/
@[artikel "3:185" 2, artikel "3:185" 3]
def Deelgenootschap.overbedeling (g : Deelgenootschap) (totaleWaarde gekregen : Nat) (d : Deelgenoot) : Nat := gekregen - g.deel totaleWaarde d

/-- Wie van drie erfgenamen een huis van € 300.000 krijgt, betaalt € 200.000. -/
theorem art3_185_huis : voorbeeldBoedel.overbedeling 300000 300000 { naam := "A" } = 200000 := by decide

/-- Art. 3:185 lid 3: betalen in termijnen kan alleen als de rechter dat bepaalt; hij kan er zekerheid bij vragen. -/
@[artikel "3:185" 3]
def art3_185_termijnen (rechterBepaalt zekerheidGevraagd zekerheidGesteld : Bool) : Bool := rechterBepaalt && (!zekerheidGevraagd || zekerheidGesteld)

/-- Art. 3:186 lid 1: na de verdeling is voor elk goed nog een levering nodig, zoals bij overdracht. -/
@[artikel "3:186" 1]
def art3_186_levering (g : Goed) (o : Leveringsomstandigheden) : List Levering := g.levering o

/-- **Een echtgenoot die het huis krijgt toegedeeld, is pas alleen eigenaar na notaris en register.** -/
theorem art3_186_huis (o : Leveringsomstandigheden) : art3_186_levering voorbeeldGrond o = [.akteEnInschrijving] := (art3_89_registergoed _ o).1 rfl

/-- Art. 3:186 lid 2: hij houdt het goed onder dezelfde titel als de deelgenoten samen: was het een erfenis, dan blijft het verkregen door erfopvolging. -/
@[artikel "3:186" 2]
def art3_186_titel (voorVerdeling : Verkrijgingswijze) : Verkrijgingswijze := voorVerdeling

/-- **Wat iemand uit een erfenis krijgt toegedeeld, heeft hij door erfopvolging, niet door overdracht.** -/
theorem art3_186_erfenis : (art3_186_titel .erfopvolging).algemeneTitel = true := rfl

/-- Papieren uit de boedel (art. 3:187). -/
@[artikel "3:187" 1, artikel "3:187" 2, artikel "3:187" 3]
inductive Boedelpapier where
  /-- Lid 1: bij één toegedeeld goed. -/
  | vanEenGoed (toegedeeldAan : String)
  /-- Lid 2: algemene papieren, of van goederen die aan meer mensen gingen. -/
  | gemeenschappelijk
  deriving DecidableEq, Repr

/-- Art. 3:187: wie de papieren bewaart. Gemeenschappelijke stukken: wie de meerderheid kiest, of anders de rechter; daartegen is geen beroep. De anderen kunnen inzage en op eigen kosten afschriften vragen. -/
@[artikel "3:187" 1, artikel "3:187" 2, artikel "3:187" 3]
def Boedelpapier.bewaarder (p : Boedelpapier) (meerderheid : Option String) (rechter : Option String) : Option String := match p with
  | .vanEenGoed n => some n
  | .gemeenschappelijk => meerderheid.or rechter

/-! ## Schade na de verdeling (art. 3:188) -/

/-- Een tegenvaller na de verdeling (art. 3:188 lid 1). -/
@[artikel "3:188" 1, artikel "3:188" 2, artikel "3:188" 3]
inductive Tegenvaller where
  /-- Uitwinning of stoornis; `oorzaakVoorVerdeling`: de oorzaak lag voor de verdeling. -/
  | uitwinningOfStoornis (oorzaakVoorVerdeling eigenSchuld : Bool)
  /-- De schuldenaar van een voor het volle bedrag toegedeelde vordering kon bij de verdeling al niet betalen. De plicht vervalt drie jaar na de verdeling en na het opeisbaar worden. -/
  | schuldenaarBetaaltNiet (voorVolleBedrag : Bool) (verdeeldOp opeisbaarOp : Dag)
  deriving DecidableEq, Repr

/-- Art. 3:188 lid 1–3: moeten de deelgenoten de schade samen dragen? Leeskeuze bij lid 3: de drie jaar moeten sinds beide momenten voorbij zijn, dus vanaf het laatste. -/
@[artikel "3:188" 1, artikel "3:188" 2, artikel "3:188" 3]
def Tegenvaller.samenDragen (t : Tegenvaller) (andersOvereengekomen : Bool) (op : Dag) : Bool := !andersOvereengekomen && match t with
  | .uitwinningOfStoornis voor schuld => voor && !schuld
  | .schuldenaarBetaaltNiet vol verdeeld opeisbaar => vol && decide (op ≤ jarenLater (max verdeeld opeisbaar) 3)

/-- Art. 3:188 lid 1 en 4: wat een deelgenoot bijdraagt aan de schade. Van wie niets te halen valt, dragen de anderen het deel naar evenredigheid. -/
@[artikel "3:188" 1, artikel "3:188" 4]
def Deelgenootschap.bijdrageSchade (g : Deelgenootschap) (schade : Nat) (onverhaalbaar : List String) (d : Deelgenoot) : Nat :=
  if onverhaalbaar.contains d.naam then 0 else Deelgenootschap.deel { g with deelgenoten := g.deelgenoten.filter (!onverhaalbaar.contains ·.naam) } schade d

/-- **Kan een van drie erfgenamen niet betalen, dan dragen de andere twee ieder de helft in plaats van een derde**, ook degene die de schade leed. -/
theorem art3_188_insolvent : voorbeeldBoedel.bijdrageSchade 6000 [] { naam := "A" } = 2000 ∧ voorbeeldBoedel.bijdrageSchade 6000 ["C"] { naam := "A" } = 3000 := by decide

/-! ## Schuldeisers van bijzondere gemeenschappen (art. 3:192–3:194) -/

/-- Art. 3:192: schulden van de gemeenschap zijn op haar goederen te verhalen. Alleen voor de gemeenschappen van afdeling 2. -/
@[artikel "3:192"]
def art3_192_verhaalOpGemeenschap (s : Gemeenschapssoort) (schuldVanGemeenschap : Bool) : Bool := s.bijzonder && schuldVanGemeenschap

/-- Wat een schuldeiser tegen een dreigende verdeling kan doen (art. 3:193). -/
@[artikel "3:193" 1, artikel "3:193" 2, artikel "3:193" 3]
inductive Schuldeisersmiddel where
  /-- Lid 1 en 2: een vereffenaar laten benoemen, met de regels van Boek 4 (afdeling 3 van titel 6). -/
  | vereffenaar
  /-- Lid 3: zich tegen de verdeling verzetten; doet men dat toch, dan kan alleen hij vernietigen, en alleen voor zover nodig. -/
  | verzet
  deriving DecidableEq, Repr

/-- De feiten van art. 3:193. -/
@[artikel "3:193" 1, artikel "3:193" 2]
structure Schuldeiserspositie where
  /-- De vordering kan op de goederen van de gemeenschap worden verhaald. -/
  verhaalbaarOpGemeenschap : Bool
  /-- Lid 1: verdeling voor de opeisbare schulden zijn voldaan, of gevaar niet ten volle of niet op tijd betaald te worden om een van de genoemde redenen. -/
  verdelingVoorBetalingOfGevaar : Bool := false
  /-- Lid 2: schuldeiser van een deelgenoot wiens belangen door een gedraging van de deelgenoten ernstig worden geschaad. -/
  ernstigGeschaadDoorDeelgenoten : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:193" 1, artikel "3:193" 2, artikel "3:193" 3]
def Schuldeiserspositie.middelen (p : Schuldeiserspositie) (s : Gemeenschapssoort) : List Schuldeisersmiddel :=
  if !s.bijzonder then [] else match s with
    | .maatschapOfVennootschap _ => if p.verhaalbaarOpGemeenschap then [.verzet] else []
    | _ => if (p.verhaalbaarOpGemeenschap && p.verdelingVoorBetalingOfGevaar) || p.ernstigGeschaadDoorDeelgenoten then [.vereffenaar] else []

/-- **De privéschuldeiser van een maat heeft hier geen middel, die van een erfgenaam wel.** Art. 3:193 lid 3 schakelt lid 2 uit en zet er alleen voor schuldeisers van de gemeenschap iets voor in de plaats. -/
theorem art3_193_maat : let p : Schuldeiserspositie := { verhaalbaarOpGemeenschap := false, ernstigGeschaadDoorDeelgenoten := true }
    p.middelen (.maatschapOfVennootschap true) = [] ∧ p.middelen .nalatenschap = [.vereffenaar] := by decide

/-- Art. 3:194 lid 1: ieder kan eisen dat de verdeling begint met een boedelbeschrijving. -/
@[artikel "3:194" 1]
def art3_194_boedelbeschrijving (s : Gemeenschapssoort) (gevorderd : Bool) : Bool := s.bijzonder && gevorderd

/-- Art. 3:194 lid 2: wie opzettelijk goederen verzwijgt, wegmaakt of verbergt, verliest zijn aandeel daarin aan de anderen. Wat een deelgenoot van het verzwegen goed krijgt. -/
@[artikel "3:194" 2]
def Deelgenootschap.verzwegenGoed (g : Deelgenootschap) (waarde : Nat) (verzwijger : String) (d : Deelgenoot) : Nat :=
  if d.naam == verzwijger then 0 else Deelgenootschap.deel { g with deelgenoten := g.deelgenoten.filter (·.naam != verzwijger) } waarde d

/-- **De erfgenaam die een ring achterhoudt, krijgt er niets van; zijn aandeel in de rest houdt hij.** -/
theorem art3_194_ring : voorbeeldBoedel.verzwegenGoed 6000 "A" { naam := "A" } = 0 ∧ voorbeeldBoedel.verzwegenGoed 6000 "A" { naam := "B" } = 3000 := by decide

end Wetgeving.BurgerlijkWetboek
