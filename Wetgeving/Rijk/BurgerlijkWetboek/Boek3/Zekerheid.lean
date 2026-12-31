import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Eigendom

/-!
# Burgerlijk Wetboek Boek 3, titel 9, afdeling 1: pand en hypotheek samen (art. 3:227–3:235)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Pand en hypotheek zijn hetzelfde soort recht op een ander soort goed: `zekerheidsrecht` (in `Verkrijging.lean`) kiest op grond van art. 3:10. Een art. 3:232 bestaat niet. Pand staat verder in `Pand.lean`, hypotheek in `Hypotheek.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Pand op een huis en hypotheek op een auto bestaan niet, maar hypotheek op een schip wel.** -/
theorem art3_227_huisAutoSchip : zekerheidsrecht voorbeeldGrond = .hypotheek ∧ zekerheidsrecht voorbeeldFiets = .pand ∧ zekerheidsrecht (.zaak {} true) = .hypotheek := by decide

/-- Beide zijn beperkte en afhankelijke rechten: met de vordering gaan zij over (art. 3:7 en 3:82). Dat zij tenietgaan als de vordering weg is en er geen toekomstige meer onder valt, zegt `art3_230_rustOpGeheel`. -/
theorem art3_227_afhankelijk (g : Goed) : art3_8_beperkt (zekerheidsrecht g) = true ∧ art3_82_gaatMee (zekerheidsrecht g) true = true := by
  unfold zekerheidsrecht; split <;> decide

/-- Art. 3:227 lid 2: valt dit onder het recht op de zaak? Dat strekt zich uit over "al hetgeen de eigendom van de zaak omvat": de bestanddelen (art. 5:3 met 3:4) en, bij grond, wat art. 5:20 lid 1 noemt (`bijGrond`; `none`: het is geen grond, of het staat niet in dat lid). `wetBepaaltAnders`: het is van een ander, zoals bij
een opstalrecht of een net (art. 5:20 lid 2). -/
@[artikel "3:227" 2]
def art3_227_omvat (v : Zaakverband) (bijGrond : Option Art5_20_Onderdeel) (wetBepaaltAnders : Bool) : Bool := art5_3_vanEigenaarHoofdzaak v wetBepaaltAnders || bijGrond.any (art5_20_lid1_vanGrondeigenaar wetBepaaltAnders)

/-- **De hypotheek op de grond omvat ook de loods die erop staat, al is die zonder schade weg te halen**, en de bomen. Een schuur van een opstaller valt er niet onder, een losse maaimachine ook niet; de ingebouwde motor hoort wel bij het pandrecht op de auto. -/
theorem art3_227_loods (b : Bool) : let loods := some (Art5_20_Onderdeel.gebouwOfWerk true false)
    art3_227_omvat {} loods false = true ∧ art3_4_bestanddeel {} = false ∧ art3_227_omvat {} (some .verenigdeBeplanting) false = true ∧ art3_227_omvat {} loods true = false ∧ art3_227_omvat {} (some (.gebouwOfWerk false b)) false = false ∧ art3_227_omvat {} (some (.gebouwOfWerk true true)) false = false ∧ art3_227_omvat {} none b = false ∧
    art3_227_omvat { onderdeelNaarVerkeersopvatting := true } none b = !b := by cases b <;> decide

/-- Art. 3:228: alleen op goederen die overdraagbaar zijn. Een geldend beding dat alleen verpanding uitsluit, houdt het ook tegen (`Overdraagbaarheid.verpandbaar`, met de leeskeuze). Een beding dat aan executie niet in de weg staat, zoals het toestemmingsbeding bij erfpacht (art. 5:91 lid 1), houdt een hypotheek niet tegen: vul dan de overdraagbaarheid bij executie in, zie `art5_91_hypotheek`. -/
@[artikel "3:228"]
def art3_228_mogelijk (o : Overdraagbaarheid) (op : Dag) : Bool := o.verpandbaar op

/-- **Wie afspreekt dat zijn vordering niet mag worden overgedragen, kan haar ook niet verpanden**, als het geen handelsvordering is. Sluit de afspraak alleen verpanding uit, dan kan hij haar nog wel overdragen. -/
theorem art3_228_beding (d op : Dag) (h : d ≤ op) : let alleenPand : Overdraagbaarheid := .vordering false (some { gemaaktOp := d, strekking := .sluitVerpandingUit })
    art3_228_mogelijk (.vordering false (some { gemaaktOp := d })) op = false ∧ art3_228_mogelijk alleenPand op = false ∧ alleenPand.overdraagbaar op = true := by
  simp [art3_228_mogelijk, Overdraagbaarheid.verpandbaar, Overdraagbaarheid.overdraagbaar, Overdrachtsverbod.geldt, Overdrachtsverbod.nietig, Vorderingssoort.lid3Geldt, h]

/-- **Een ondernemer kan zijn openstaande facturen aan de bank verpanden, wat zijn klanten ook in hun inkoopvoorwaarden zetten** (sinds 1 oktober 2025 ook bij oude voorwaarden, art. 3:83 lid 3). -/
theorem art3_228_facturen (d op : Dag) (w : Verbodstrekking) (hd : d ≤ op) (ho : Datum.nr ⟨2025, 10, 1⟩ ≤ op) : art3_228_mogelijk (.vordering false (some { gemaaktOp := d, soort := .handel none, strekking := w })) op = true := by
  rw [art3_228_mogelijk, (art3_83_lid3_zonderGevolg false _ op rfl hd ho).2]; rfl

/-- **Wat art. 3:228 niet toelaat, kan men ook niet vestigen**: voor pand en hypotheek beslist bij `Overdracht` hetzelfde als hier, en niet of het goed kan worden overgedragen. Een particuliere vordering met een beding dat alleen verpanding uitsluit, kan men dus niet openbaar verpanden, wel overdragen en in vruchtgebruik geven. -/
theorem art3_228_vestiging (g : Goed) (x : Overdraagbaarheid) (op : Dag) (l : Levering) : Overdracht.overdraagbaar { goed := .beperktRecht (zekerheidsrecht g) g, handeling := .vestiging, levering := l, overdraagbaarheid := some (x, op) } = art3_228_mogelijk x op ∧
    (let o (h : Goederenhandeling) (g : Goed) : Overdracht := { goed := g, handeling := h, levering := .akteEnMededeling, overdraagbaarheid := some (.vordering false (some { gemaaktOp := 0, strekking := .sluitVerpandingUit }), 0) };
      (o .vestiging (.beperktRecht .pand (.vordering .opNaam))).geldig = false ∧ (o .overdracht (.vordering .opNaam)).geldig = true ∧ (o .vestiging (.beperktRecht .vruchtgebruik (.vordering .opNaam))).geldig = true) := by
  refine ⟨?_, by decide +kernel⟩
  cases h : g.registergoed <;> simp [Overdracht.overdraagbaar, Recht.vestigbaarOp, zekerheidsrecht, art3_8_beperkt, art3_228_mogelijk, h]

/-- Art. 3:229: het zekerheidsrecht geeft vanzelf pand op de vergoeding die in de plaats van het goed komt, boven elk ander pandrecht daarop. `anderPand`: wat andere pandhouders op die vergoeding te vorderen hebben. Uitkomst: wat de houder en de anderen van de uitkering krijgen. -/
@[artikel "3:229" 1, artikel "3:229" 2]
def art3_229_uitkering (uitkering vordering anderPand : Nat) : Nat × Nat := (min uitkering vordering, min (uitkering - vordering) anderPand)

/-- **Brandt het huis af, dan gaat de verzekeringsuitkering eerst naar de hypotheekbank**, ook als de eigenaar de polis eerder aan een ander verpandde. -/
theorem art3_229_brand (u v p : Nat) (h : u ≤ v) : art3_229_uitkering u v p = (u, 0) := by simp [art3_229_uitkering, Nat.min_eq_left h, Nat.sub_eq_zero_of_le h]

/-- **Is de uitkering hoger dan de hypotheekschuld, dan krijgt de andere pandhouder de rest**, tot wat hij te vorderen heeft. -/
theorem art3_229_rest : art3_229_uitkering 100 60 30 = (60, 30) ∧ art3_229_uitkering 100 60 50 = (60, 40) := by decide

/-- Art. 3:230: het recht is ondeelbaar: zolang er iets openstaat, rust het op het hele goed. Staat er niets meer open, dan gaat het afhankelijke recht teniet (art. 3:7), tenzij het ook voor een toekomstige vordering is gevestigd (art. 3:231 lid 1) die nog kan ontstaan (`ookVoorToekomstige`). `openstaand`: per schuldenaar of schuldeiser. -/
@[artikel "3:230", artikel "3:231" 1]
def art3_230_rustOpGeheel (openstaand : List Nat) (ookVoorToekomstige : Bool := false) : Bool := decide (0 < openstaand.sum) || ookVoorToekomstige

/-- **De erfgenaam die zijn helft van de schuld aflost, krijgt zijn helft van het huis niet vrij.** Een hypotheek voor één lening is weg als alles is betaald; een bankhypotheek die ook voor latere leningen geldt, blijft bij een saldo van nul bestaan. -/
theorem art3_230_helft (rest : Nat) (h : 0 < rest) (b : Bool) : art3_230_rustOpGeheel [0, rest] b = true ∧ art3_230_rustOpGeheel [rest, 0] b = true ∧ art3_230_rustOpGeheel [0, 0] = false ∧ art3_230_rustOpGeheel [0, 0] true = true := by simp [art3_230_rustOpGeheel, h]

/-- Voor welke vordering het recht is gevestigd (art. 3:227 lid 1 en 3:231). -/
@[artikel "3:227" 1, artikel "3:231" 1, artikel "3:231" 2]
structure GewaarborgdeVordering where
  /-- Art. 3:227 lid 1: "een vordering tot voldoening van een geldsom". Leeskeuze: voor een plicht om iets te doen of te leveren kan het recht alleen worden gevestigd voor de schadevergoeding in geld waarin zij kan overgaan; vul dan die toekomstige vordering in. Andere lezing: dat zij in geld kan overgaan, is al genoeg. -/
  geldsom : Bool
  /-- Lid 2. -/
  voldoendeBepaalbaar : Bool
  toekomstig : Bool
  vorm : Vorderingsvorm
  opEenAnderDanDePandgever : Bool
  deriving DecidableEq, Repr

/-- Kan er pand of hypotheek voor worden gegeven? Het moet om geld gaan en voldoende bepaalbaar zijn; of de vordering toekomstig is, hoe zij luidt en wie de schuldenaar is, maakt niet uit. -/
@[artikel "3:227" 1, artikel "3:231" 1, artikel "3:231" 2]
def GewaarborgdeVordering.geldig (v : GewaarborgdeVordering) : Bool := v.geldsom && v.voldoendeBepaalbaar

/-- **Zekerheid voor andermans schuld of voor een lening die nog moet komen mag, voor de plicht een schilderij te leveren niet.** Wel voor de schadevergoeding als het schilderij niet komt. Een vordering die niet voldoende bepaalbaar is, kan niet. -/
theorem art3_231_toekomstig (vorm : Vorderingsvorm) (t a b : Bool) : GewaarborgdeVordering.geldig ⟨true, true, t, vorm, a⟩ = true ∧ GewaarborgdeVordering.geldig ⟨false, b, t, vorm, a⟩ = false ∧ GewaarborgdeVordering.geldig ⟨b, false, t, vorm, a⟩ = false := by cases b <;> exact ⟨rfl, rfl, rfl⟩

/-- Art. 3:233 lid 1: voor welk bedrag is de pand- of hypotheekgever aansprakelijk als het goed minder waard wordt? Alleen als hij niet zelf de schuldenaar is, en als hem of iemand voor wie hij aansprakelijk is een verwijt treft. "Voor zover de waarborg in gevaar wordt gebracht": het deel van de vordering dat het goed eerst dekte en
nu niet meer. Wie een hogere rang heeft, gaat voor; wat die te vorderen heeft (`hogerGerangschikt`), gaat eerst van de waarde af. Leeskeuze: zolang het goed de hele vordering dekt, is de waarborg niet in gevaar. Andere lezing: ook een kleinere overwaarde kan al gevaar geven. -/
@[artikel "3:233" 1]
def art3_233_aansprakelijk (geverIsSchuldenaar verwijtAanGever verwijtAanPersoonVoorWieHijAansprakelijkIs : Bool) (vordering waardeVoor waardeNa : Nat) (hogerGerangschikt : Nat := 0) : Nat :=
  if !geverIsSchuldenaar && (verwijtAanGever || verwijtAanPersoonVoorWieHijAansprakelijkIs) then min vordering (waardeVoor - hogerGerangschikt) - min vordering (waardeNa - hogerGerangschikt) else 0

/-- **Laten ouders het huis verkommeren dat zij voor de schuld van hun kind verbonden, dan betalen zij wat de bank daardoor aan dekking verliest, en niet meer.** Dat geldt ook bij de fout van een werknemer. Is er geen verwijt, blijft de schuld gedekt of is de gever zelf de schuldenaar, dan geeft dit lid niets. De tweede bank verliest al dekking als het huis nog meer waard is dan haar eigen vordering: de eerste gaat voor. -/
theorem art3_233_verkommerd : let betaalt := art3_233_aansprakelijk
    betaalt false true false 100 500 80 = 20 ∧ betaalt false false true 100 500 80 = 20 ∧ betaalt false true false 100 80 60 = 20 ∧ betaalt false true false 100 500 100 = 0 ∧ betaalt false false false 100 500 80 = 0 ∧ betaalt true true true 100 500 80 = 0 ∧ art3_233_aansprakelijk false true false 100 300 250 250 = 50 ∧ betaalt false true false 100 300 250 = 0 ∧ art3_233_aansprakelijk false true false 100 300 200 250 = 50 ∧ art3_233_aansprakelijk false true false 100 240 200 250 = 0 := by decide

/-- Art. 3:233 lid 2: welke kosten krijgt die gever, die niet zelf de schuldenaar is, terug van de pand- of hypotheekhouder? Alleen andere kosten dan onderhoud, als de houder zich op het goed verhaalde, en voor zover zij de opbrengst "te diens bate" verhoogden: voor zover de houder zelf daardoor meer ontving, na wie een hogere rang heeft (`hogerGerangschikt`). `opbrengstZonder`:
wat het goed zonder die kosten had opgebracht. -/
@[artikel "3:233" 2]
def art3_233_terug (geverIsSchuldenaar onderhoud verhaald : Bool) (kosten vordering opbrengst opbrengstZonder : Nat) (hogerGerangschikt : Nat := 0) : Nat :=
  if !geverIsSchuldenaar && !onderhoud && verhaald then min kosten (min vordering (opbrengst - hogerGerangschikt) - min vordering (opbrengstZonder - hogerGerangschikt)) else 0

/-- **Een nieuwe keuken betaalt de bank alleen terug als zij er zelf beter van werd.** Was haar vordering al gedekt, dan krijgt de gever niets, ook al bracht het huis meer op. Onderhoud telt niet, en zonder verhaal of voor de schuldenaar zelf geldt dit lid niet. Ging de meeropbrengst naar de tweede bank, dan betaalt die, en niet de eerste. -/
theorem art3_233_keuken : let terug := art3_233_terug
    terug false false true 50 400 300 250 = 50 ∧ terug false false true 50 400 300 280 = 20 ∧ terug false false true 50 280 300 250 = 30 ∧ terug false false true 50 200 300 250 = 0 ∧ terug false true true 50 400 300 250 = 0 ∧ terug false false false 50 400 300 250 = 0 ∧ terug true false true 50 400 300 250 = 0 ∧ art3_233_terug false false true 50 100 300 250 250 = 50 ∧ terug false false true 50 100 300 250 = 0 ∧ art3_233_terug false false true 50 100 270 240 250 = 20 := by decide

/-- Een goed dat voor dezelfde vordering is verbonden (art. 3:234). -/
@[artikel "3:234" 1, artikel "3:234" 2]
structure VerbondenGoed where
  naam : String
  /-- Van een derde die niet de schuldenaar is. -/
  vanDerde : Bool := false
  /-- Lid 2: er rust een beperkt recht op dat de schuldeiser niet hoeft te eerbiedigen. -/
  metWijkendBeperktRecht : Bool := false
  deriving DecidableEq, Repr

/-- Wie verlangt dat eerst iets anders wordt verkocht (art. 3:234). -/
@[artikel "3:234" 1, artikel "3:234" 2]
inductive Verlanger where
  /-- Lid 1: de derde van wie het goed is. -/
  | derdeEigenaar
  /-- Lid 2: wie op het goed het beperkte recht heeft dat de schuldeiser niet hoeft te eerbiedigen. -/
  | beperktGerechtigde
  | schuldenaar
  deriving DecidableEq, Repr

/-- Art. 3:234 lid 1 en 2: kan hij, als de schuldeiser tot executie overgaat (`executie`), verlangen dat andere goederen worden meeverkocht en het eerst aan de beurt komen? De derde die goederen van de schuldenaar, de beperkt gerechtigde die elk ander goed dat voor dezelfde vordering is verbonden. `andere`: die andere goederen. -/
@[artikel "3:234" 1, artikel "3:234" 2]
def VerbondenGoed.magEerstAnderVerlangen (g : VerbondenGoed) (wie : Verlanger) (executie : Bool) (andere : List VerbondenGoed) : Bool := executie && match wie with
  | .derdeEigenaar => g.vanDerde && andere.any (!·.vanDerde)
  | .beperktGerechtigde => g.metWijkendBeperktRecht && !andere.isEmpty
  | .schuldenaar => false

/-- **Ouders die hun huis verbonden voor de schuld van hun kind, kunnen eisen dat eerst het huis van het kind wordt verkocht.** Is er alleen hun huis, of ook dat van een oom, dan niet, en zolang er niet wordt verkocht evenmin. -/
theorem art3_234_ouders : let huis : VerbondenGoed := { naam := "ouders", vanDerde := true }; let kind : VerbondenGoed := { naam := "kind" }; let oom : VerbondenGoed := { naam := "oom", vanDerde := true }
    huis.magEerstAnderVerlangen .derdeEigenaar true [kind] = true ∧ huis.magEerstAnderVerlangen .derdeEigenaar true [] = false ∧ huis.magEerstAnderVerlangen .derdeEigenaar true [oom] = false ∧ huis.magEerstAnderVerlangen .derdeEigenaar true [oom, kind] = true ∧ huis.magEerstAnderVerlangen .derdeEigenaar false [kind] = false ∧
    kind.magEerstAnderVerlangen .derdeEigenaar true [kind] = false := by decide

/-- **Rust op het huis een later vruchtgebruik, dan kan de vruchtgebruiker eisen dat eerst het schip wordt verkocht, de schuldenaar zelf niet.** Zonder ander goed kan het niet. -/
theorem art3_234_vruchtgebruiker (e : Bool) (andere : List VerbondenGoed) : let huis : VerbondenGoed := { naam := "huis", metWijkendBeperktRecht := true }; let schip : VerbondenGoed := { naam := "schip" }
    huis.magEerstAnderVerlangen .beperktGerechtigde true [schip] = true ∧ huis.magEerstAnderVerlangen .beperktGerechtigde false [schip] = false ∧ huis.magEerstAnderVerlangen .beperktGerechtigde true [] = false ∧ schip.magEerstAnderVerlangen .beperktGerechtigde true [huis] = false ∧
    huis.magEerstAnderVerlangen .schuldenaar e andere = false := ⟨by decide, by decide, by decide, by decide, by cases e <;> rfl⟩

/-- Wie de voorzieningenrechter vraagt te beslissen (art. 3:234 lid 3). -/
@[artikel "3:234" 3]
inductive Executieverzoeker where
  | meestGeredePartij
  /-- De notaris ten overstaan van wie de verkoop zal geschieden. -/
  | notaris
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:234 lid 3: kan dit verzoek worden gedaan? `beroepOpLid1Of2`: er is iets verlangd met een beroep op lid 1 of lid 2; `geweigerd`: de schuldeiser weigert eraan te voldoen. Of het verlangen terecht is (`VerbondenGoed.magEerstAnderVerlangen`), beslist de rechter juist op dit verzoek; dat is dus geen voorwaarde. De notaris kan het alleen bij hypotheek vragen. -/
@[artikel "3:234" 3]
def Executieverzoeker.kanVerzoeken (w : Executieverzoeker) (beroepOpLid1Of2 geweigerd hypotheek : Bool) : Bool := beroepOpLid1Of2 && geweigerd && (w == .meestGeredePartij || (w == .notaris && hypotheek))

/-- Wat het verzoek meebrengt (art. 3:234 lid 3). -/
@[artikel "3:234" 3]
inductive Verzoekgevolg where
  /-- "Het verzoek schorst de executie." -/
  | executieGeschorst
  | geenHogereVoorziening
  deriving DecidableEq, Repr

/-- Art. 3:234 lid 3: een gedaan verzoek schorst meteen, ook als het later wordt afgewezen; is er beschikt, dan is daartegen geen hogere voorziening. `verzoekVan`: wie het verzoek deed; `none`: niemand, en dan is er ook geen schorsing. -/
@[artikel "3:234" 3]
def art3_234_gevolgen (verzoekVan : Option Executieverzoeker) (beroepOpLid1Of2 geweigerd hypotheek beschikt : Bool) : List Verzoekgevolg := if !verzoekVan.any (·.kanVerzoeken beroepOpLid1Of2 geweigerd hypotheek) then [] else if beschikt then [.geenHogereVoorziening] else [.executieGeschorst]

/-- **Weigert de bank het huis van het kind eerst te verkopen, dan ligt de veiling stil zodra iemand de voorzieningenrechter inschakelt.** Bij hypotheek kan de notaris dat ook, bij pand niet. Tegen de beslissing is geen hoger beroep. Ook als de bank achteraf gelijk krijgt, lag de veiling stil; een weigering alleen, zonder verzoek, schorst niets. -/
theorem art3_234_voorzieningenrechter (g w h : Bool) : Executieverzoeker.meestGeredePartij.kanVerzoeken g w h = (g && w) ∧ Executieverzoeker.notaris.kanVerzoeken g w h = (g && w && h) ∧ Executieverzoeker.ander.kanVerzoeken g w h = false ∧
    (let gevolg (w : Option Executieverzoeker) := art3_234_gevolgen w true true; gevolg (some .meestGeredePartij) h false = [.executieGeschorst] ∧ gevolg (some .meestGeredePartij) h true = [.geenHogereVoorziening] ∧ gevolg (some .notaris) true false = [.executieGeschorst] ∧ gevolg (some .notaris) false g = [] ∧ gevolg none h g = []) ∧
    art3_234_gevolgen (some .meestGeredePartij) false w h g = [] ∧ art3_234_gevolgen (some .meestGeredePartij) g false h w = [] := by cases g <;> cases w <;> cases h <;> decide

/-- Art. 3:235: het beding dat de schuldeiser het goed zelf mag houden is nietig. Meebieden (art. 3:250 lid 3) en verblijf door de rechter (art. 3:251) kunnen wel. -/
@[artikel "3:235"]
def art3_235_toeeigeningsbeding : Geldigheid := .nietig

end Wetgeving.BurgerlijkWetboek
