import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LegitiemeVordering

/-!
# Burgerlijk Wetboek Boek 4, titel 5, afdeling 2: legaten (art. 4:118–4:129)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Wat een legaat is en wie het betaalt (art. 4:117) staat in `Erfopvolging.lean`. Hier: wat er gebeurt als de belaste wegvalt, als er te weinig
is, en welke giften als legaat gelden.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De belaste valt weg (art. 4:118) -/

/-- Wie met het legaat was belast en wegviel (art. 4:118). -/
@[artikel "4:118" 1, artikel "4:118" 2]
inductive WeggevallenBelaste where
  /-- Lid 1: een erfgenaam. -/
  | erfgenaam
  /-- Lid 2: een legataris met een sublegaat. -/
  | legataris
  deriving DecidableEq, Repr

/-- Op wie de verplichting dan komt te rusten. -/
@[artikel "4:118" 1, artikel "4:118" 2]
inductive Opvolgerbelaste where
  | verkrijgersVanErfdeel
  /-- Wie het vervallen legaat zelf moest betalen. -/
  | belastenVanHetLegaat
  deriving DecidableEq, Repr

/-- Art. 4:118: wie het (sub)legaat nu moet betalen. `none`: het testament regelt het zelf, of de aard van de plicht verzet zich. -/
@[artikel "4:118" 1, artikel "4:118" 2]
def WeggevallenBelaste.opvolger (w : WeggevallenBelaste) (testamentVoorziet aardVerzet : Bool) : Option Opvolgerbelaste :=
  if testamentVoorziet || aardVerzet then none else some (match w with | .erfgenaam => .verkrijgersVanErfdeel | .legataris => .belastenVanHetLegaat)

/-- Art. 4:118: waarmee de opvolgers kunnen volstaan: nooit meer dan wat zij in de plaats van de weggevallene krijgen. -/
@[artikel "4:118" 1, artikel "4:118" 2]
def art4_118_volstaan (legaat genotenInPlaats : Nat) : Nat := min legaat genotenInPlaats

/-- **Een legaat verdwijnt niet als de belaste erfgenaam verwerpt**; wie zijn deel krijgt moet betalen, maar legt er zelf nooit op toe. -/
theorem art4_118_verwerpt (l g : Nat) : WeggevallenBelaste.erfgenaam.opvolger false false = some .verkrijgersVanErfdeel ∧ WeggevallenBelaste.legataris.opvolger false false = some .belastenVanHetLegaat ∧
    art4_118_volstaan l g ≤ g ∧ art4_118_volstaan 5000 3000 = 3000 := ⟨rfl, rfl, Nat.min_le_right .., by decide⟩

/-- Wat degenen op wie het legaat rust en de executeur moeten doen (art. 4:119). -/
@[artikel "4:119"]
inductive Kennisgeving where
  | aanLegataris
  /-- Het adres bleef onbekend: melden bij de kantonrechter, die nasporingen of een oproeping kan gelasten. -/
  | aanKantonrechter
  deriving DecidableEq, Repr

@[artikel "4:119"]
def art4_119_kennisgeving (adresBekend : Bool) : Kennisgeving := if adresBekend then .aanLegataris else .aanKantonrechter

/-- **Een legataris die niemand kan vinden, mag niet stil worden overgeslagen.** -/
theorem art4_119_onvindbaar : art4_119_kennisgeving false = .aanKantonrechter ∧ art4_119_kennisgeving true = .aanLegataris := by decide

/-! ## Te weinig voor alle legaten (art. 4:120–4:122) -/

/-- Art. 4:120 lid 1: wat er voor legaten overblijft nadat alle andere schulden zijn betaald. -/
@[artikel "4:120" 1]
def Boedel.voorLegaten (b : Boedel) : Nat := b.na [.vanErflater, .lijkbezorging, .vereffening, .executele, .belasting, .wettelijkeRechten, .legitieme]

/-- De legaten naar de volgorde waarin zij worden verminderd (art. 4:120 lid 3 en 4:126 lid 1). -/
@[artikel "4:120" 3, artikel "4:126" 1, artikel "4:130" 3]
structure Legatenlast where
  /-- Gewone legaten en lasten die geld of een goed kosten (art. 4:130 lid 3): als eerste minder. -/
  gewoon : List Nat := []
  /-- Ter voldoening aan een natuurlijke verbintenis. -/
  natuurlijk : List Nat := []
  /-- Giften die als legaat gelden en niet meer herroepbaar waren: als laatste. -/
  giften : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 4:120 lid 2 en 3: wat ieder nog krijgt: eerst de giften, dan de natuurlijke verbintenissen, dan de gewone legaten naar evenredigheid. In dezelfde volgorde terug als `giften, natuurlijk, gewoon`. Zo ook bij sublegaten van een legataris (art. 4:121). -/
@[artikel "4:120" 2, artikel "4:120" 3, artikel "4:121" 1, artikel "4:121" 2, artikel "4:126" 1]
def Legatenlast.uitgekeerd (l : Legatenlast) (beschikbaar : Nat) : List (List Nat) := verdeelOpbrengst beschikbaar [l.giften, l.natuurlijk, l.gewoon]

/-- **Is er te weinig, dan krijgt elke gewone legataris hetzelfde deel, wie het eerst kwam ook.** De oude huishoudster aan wie de erflater moreel iets schuldig was, gaat voor. -/
theorem art4_120_teWeinig : Boedel.voorLegaten { goederen := 100, schulden := [(.vanErflater, 40), (.legitieme, 20), (.legaat, 90)] } = 40 ∧
    ({ gewoon := [30, 60] } : Legatenlast).uitgekeerd 45 = [[], [], [15, 30]] ∧ ({ gewoon := [30, 60], natuurlijk := [20] } : Legatenlast).uitgekeerd 45 = [[], [20], [8, 16]] := by decide

/-- Een legataris krijgt nooit iets ten koste van een gewone schuldeiser: samen krijgen zij hoogstens wat er na alle andere schulden is. -/
theorem art4_120_nietTenKosteVan (b : Boedel) (l : Legatenlast) : ((l.uitgekeerd b.voorLegaten).map List.sum).sum ≤ b.voorLegaten := art3_277_nietMeer _ _

/-- Art. 4:120 lid 5: wat de legataris in totaal kan vorderen. Een erfgenaam die met zijn hele vermogen aansprakelijk is, blijft voor het geheel gebonden. -/
@[artikel "4:120" 5]
def art4_120_teVorderen (legaat verminderdTot : Nat) (erfgenaamGeheelAansprakelijk : Bool) : Nat := if erfgenaamGeheelAansprakelijk then legaat else verminderdTot

/-- Art. 4:120 lid 4: wat gebeurt er met een prestatie die al vóór de vermindering is verricht? De rechtsgrond blijft; alleen terugvordering door een benoemde vereffenaar (art. 4:216) en verhaal (art. 4:220 lid 3) kunnen nog. -/
@[artikel "4:120" 4, artikel "4:87" 4]
def art4_120_onverschuldigd (_alVerricht : Bool) : Bool := false

/-- **Wie zuiver aanvaardt, moet elk legaat uit eigen zak bijpassen; wie beneficiair aanvaardt niet.** Is een legaat al betaald, dan is het niet onverschuldigd als er later te weinig blijkt. -/
theorem art4_120_zuiver (l v : Nat) (a : Bool) : art4_120_teVorderen l v true = l ∧ art4_120_teVorderen l v false = v ∧ art4_120_onverschuldigd a = false := ⟨rfl, rfl, rfl⟩

/-- Art. 4:121 lid 1: tot hoever een legataris zijn sublegaten en lasten kan verminderen: tot de waarde van wat hij zelf kreeg. -/
@[artikel "4:121" 1, artikel "4:121" 2]
def art4_121_sublegaten (gekregen : Nat) (sublegaten : Legatenlast) : List (List Nat) := sublegaten.uitgekeerd gekregen

/-- **Wie een schilderij van € 1.000 krijgt met de opdracht twee vrienden € 1.000 te betalen, hoeft hun samen niet meer dan € 1.000 te geven.** -/
theorem art4_121_nooitErbij (g : Nat) (s : Legatenlast) : ((art4_121_sublegaten g s).map List.sum).sum ≤ g ∧ art4_121_sublegaten 1000 { gewoon := [1000, 1000] } = [[], [], [500, 500]] :=
  ⟨art3_277_nietMeer _ _, by decide⟩

/-- Wat een legataris met een verminderd legaat doet (art. 4:122). -/
@[artikel "4:122" 1, artikel "4:122" 2]
inductive Verminderkeuze where
  /-- Lid 1: het hele goed, tegen bijbetaling in geld van de vermindering. -/
  | bijbetalen
  /-- Lid 2: niets doen; dan mag de ander de verminderde waarde in geld geven. -/
  | niets
  deriving DecidableEq, Repr

/-- Art. 4:122: krijgt hij het goed, en hoeveel geld gaat er? Het geldbedrag is positief als hij het krijgt, negatief als hij bijbetaalt. -/
@[artikel "4:122" 1, artikel "4:122" 2]
def Verminderkeuze.gevolg (k : Verminderkeuze) (waarde vermindering : Nat) : Bool × Int := match k with
  | .bijbetalen => (true, -(vermindering : Int))
  | .niets => (false, (waarde - vermindering : Nat))

/-- **Wie het schilderij per se wil hebben, kan het verschil bijleggen**; beide keuzes zijn even veel waard. -/
theorem art4_122_evenveel (w v : Nat) (h : v ≤ w) : (w : Int) + (Verminderkeuze.bijbetalen.gevolg w v).2 = (Verminderkeuze.niets.gevolg w v).2 ∧ (Verminderkeuze.bijbetalen.gevolg w v).1 = true := by
  refine ⟨?_, rfl⟩
  simp only [Verminderkeuze.gevolg]; omega

/-! ## De rechter, vruchten en opeisbaarheid (art. 4:123–4:125) -/

/-- Een verzoek om een legaat te wijzigen of op te heffen (art. 4:123). -/
@[artikel "4:123" 1, artikel "4:123" 2, artikel "4:123" 3]
structure Legaatwijziging where
  /-- Door de legataris of door wie met het legaat is belast. -/
  doorPartij : Bool
  /-- De omstandigheden traden na het overlijden in. -/
  naOverlijden : Bool
  /-- De ander mag naar redelijkheid en billijkheid geen ongewijzigde instandhouding verwachten. -/
  ongewijzigdOnaanvaardbaar : Bool
  /-- Lid 3 met art. 6:258 lid 2: de omstandigheden komen voor rekening van wie zich erop beroept. -/
  voorEigenRekening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:123 lid 1 en 3: kan de rechter ingrijpen? Hij houdt zoveel mogelijk rekening met de bedoeling van de erflater (lid 2). -/
@[artikel "4:123" 1, artikel "4:123" 2, artikel "4:123" 3]
def Legaatwijziging.mogelijk (l : Legaatwijziging) : Bool := l.doorPartij && l.naOverlijden && l.ongewijzigdOnaanvaardbaar && !l.voorEigenRekening

/-- **Was het probleem er al bij het overlijden, dan kan de rechter het legaat niet aanpassen.** Voor een testamentaire last is dat anders als hij door inkorting onuitvoerbaar werd (art. 4:134). -/
theorem art4_123_alBijOverlijden (o : Bool) : (Legaatwijziging.mk true false o false).mogelijk = false ∧ (Legaatwijziging.mk true true true false).mogelijk = true ∧ (Legaatwijziging.mk true true true true).mogelijk = false := by cases o <;> decide

/-- Art. 4:124: heeft de legataris van een bepaald goed of vruchtgebruik recht op deze vruchten? Alleen wat de erfgenamen inden nadat het legaat opeisbaar was, en de vordering verjaart drie jaar na het innen. -/
@[artikel "4:124"]
def art4_124_vruchten (erflaterAnders : Bool) (opeisbaar geind op : Dag) : Bool := !erflaterAnders && decide (opeisbaar ≤ geind) && decide (op ≤ jarenLater geind 3)

/-- **De huur van het vermaakte huis is voor de legataris vanaf de dag dat hij het kan opeisen**; de huur van daarvoor houden de erfgenamen. -/
theorem art4_124_huur (o g : Dag) (h : g < o) (op : Dag) : art4_124_vruchten false o g op = false ∧ art4_124_vruchten false (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 2, 1⟩) (Datum.nr ⟨2029, 2, 1⟩) = true ∧
    art4_124_vruchten false (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 2, 1⟩) (Datum.nr ⟨2029, 2, 2⟩) = false := by
  refine ⟨by simp [art4_124_vruchten, Nat.not_le.2 h], by decide +kernel, by decide +kernel⟩

/-- Art. 4:125 lid 1: vanaf welke dag een geldlegaat opeisbaar is: zodra zes maanden zijn verstreken, tenzij het testament anders zegt. -/
@[artikel "4:125" 1]
def art4_125_opeisbaar (overleden : Dag) (testament : Option Dag) : Dag := testament.getD (maandenLater overleden 6 + 1)

/-- Art. 4:125 lid 2: mag de erfgenaam die een goed tegen betaling kreeg, met betalen wachten tot de verdeling? -/
@[artikel "4:125" 2]
def art4_125_opschorten (belasteIsErfgenaam tegenVergoeding erflaterAnders alVerdeeld : Bool) : Bool := belasteIsErfgenaam && tegenVergoeding && !erflaterAnders && !alVerdeeld

/-- Art. 4:125 lid 3: is wie een geldlegaat te laat betaalt in verzuim? Niet door alleen het verstrijken van de termijn; een ingebrekestelling is dus altijd nodig, anders dan bij een gewone schuld met een termijn (art. 6:83). -/
@[artikel "4:125" 3]
def art4_125_verzuim (termijnVerstreken inGebrekeGesteld : Bool) : Bool := termijnVerstreken && inGebrekeGesteld

/-- Art. 4:125 lid 4: uitstel door de rechtbank zoals bij art. 4:5, voor "legaten van een geldsom". -/
@[artikel "4:125" 4]
def art4_125_lid4_uitstel (geldsom : Bool) (u : Uitstelverzoek) (op : Dag) : Bool := geldsom && { u with grond := .boek4 }.uitstel op

/-- **Op een geldlegaat moet je een half jaar wachten, en rente krijg je pas na een aanmaning.** Zijn er gewichtige redenen, dan kan de rechtbank nog langer uitstel geven. -/
theorem art4_125_wachten : art4_125_opeisbaar (Datum.nr ⟨2026, 1, 10⟩) none = Datum.nr ⟨2026, 7, 11⟩ ∧ art4_125_verzuim true false = false ∧ art4_125_verzuim true true = true ∧
    art4_125_opschorten true true false false = true ∧ art4_125_opschorten false true false false = false ∧
    art4_125_lid4_uitstel true { gewichtigeRedenen := true, rechterWijstToe := true } 0 = true ∧ art4_125_lid4_uitstel true { gewichtigeRedenen := false, rechterWijstToe := true } 0 = false ∧
    art4_125_lid4_uitstel false { gewichtigeRedenen := true, rechterWijstToe := true } 0 = false := by decide +kernel

/-- Vroeger dan een geldlegaat is de legitieme ook niet opeisbaar: beide wachten zes maanden (art. 4:81 lid 1). -/
theorem art4_125_alsLegitieme (d op : Dag) : ({ begin' := d } : Legitiemeopeisbaarheid).opeisbaar op = decide (art4_125_opeisbaar d none ≤ op) := rfl

/-! ## Giften die als legaat gelden (art. 4:126–4:129) -/

/-- Een handeling die pas na de dood wordt uitgevoerd (art. 4:126 lid 1 en 2). -/
@[artikel "4:126" 1, artikel "4:126" 2]
inductive GiftBijDode where
  /-- Lid 1: een schenking of andere gift die pas na het overlijden wordt uitgevoerd. -/
  | gift
  /-- Lid 2 onder a: een verblijvings- of overnemingsbeding bij overlijden; `redelijkeTegenprestatie`: dat het beding wederkerig is, telt daarvoor niet. -/
  | verblijvingsbeding (redelijkeTegenprestatie : Bool)
  /-- Lid 2 onder b: begunstiging bij een sommenverzekering, voor zover de uitkering een gift is. -/
  | verzekering (isGift : Bool)
  /-- Lid 2 onder c: omzetting van een natuurlijke verbintenis, na te komen na de dood. -/
  | omzetting
  deriving DecidableEq, Repr

/-- Art. 4:126: geldt zij als legaat voor inkorting en vermindering? `alUitgevoerd`: al tijdens het leven uitgevoerd of nagekomen. -/
@[artikel "4:126" 1, artikel "4:126" 2]
def GiftBijDode.alsLegaat (g : GiftBijDode) (alUitgevoerd : Bool) : Bool := match g with
  | .gift | .omzetting => !alUitgevoerd
  | .verblijvingsbeding t => !t
  | .verzekering b => b

/-- **"Wie het langst leeft krijgt het huis" geldt als legaat, ook als het over en weer is afgesproken**; een schenking die al is uitgevoerd niet. -/
theorem art4_126_verblijving (u : Bool) : (GiftBijDode.verblijvingsbeding false).alsLegaat u = true ∧ (GiftBijDode.verblijvingsbeding true).alsLegaat u = false ∧ GiftBijDode.gift.alsLegaat true = false ∧ GiftBijDode.gift.alsLegaat false = true := by
  cases u <;> decide

/-- Art. 4:126 lid 1: op welke plek zo'n gift in de vermindering staat. `herroepbaar`: tot het overlijden te herroepen; dan geldt de gunstige plek niet, en ook niet als bij de gift anders is bepaald. -/
@[artikel "4:126" 1]
def Legatenlast.metGift (l : Legatenlast) (waarde : Nat) (herroepbaar andersBepaald : Bool) : Legatenlast :=
  if herroepbaar || andersBepaald then { l with gewoon := waarde :: l.gewoon } else { l with giften := waarde :: l.giften }

/-- **Een onherroepelijke schenking op papier gaat voor alle legaten, een herroepbare deelt gewoon mee.** -/
theorem art4_126_herroepbaar : (({ gewoon := [40] } : Legatenlast).metGift 40 false false).uitgekeerd 40 = [[40], [], [0]] ∧ (({ gewoon := [40] } : Legatenlast).metGift 40 true false).uitgekeerd 40 = [[], [], [20, 20]] := by decide

/-- Art. 4:127: wat een begunstigde van een sommenverzekering of derdenbeding terugbetaalt bij inkorting of vermindering, en aan wie. Voor zover dat onredelijk is niet, en alleen binnen drie jaar nadat hij de prestatie ontving. -/
@[artikel "4:127"]
def art4_127_vergoeding (ingekort onredelijk : Nat) (ontvangen op : Dag) (verdeeldNaar13 : Bool) : Option (Legitiemeschuldenaar × Nat) :=
  if op ≤ jarenLater ontvangen 3 then some (inkortingDoor verdeeldNaar13, art4_90_vergoeden ingekort onredelijk) else none

/-- **De verzekeraar betaalt gewoon uit; daarna kan de begunstigde nog drie jaar worden aangesproken.** Bij een wettelijke verdeling betaalt hij terug aan de weduwe, anders aan de erfgenamen. -/
theorem art4_127_drieJaar : art4_127_vergoeding 50000 0 (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2029, 3, 1⟩) true = some (.echtgenoot, 50000) ∧
    art4_127_vergoeding 50000 20000 (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2027, 3, 1⟩) false = some (.gezamenlijkeErfgenamen, 30000) ∧
    art4_127_vergoeding 50000 0 (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2029, 3, 2⟩) true = none := by decide +kernel

/-- Art. 4:128, derde zin: kan een benoemde vereffenaar of een onbetaalde schuldeiser bij de bevoordeelde terughalen, zoals bij een legataris (art. 4:216 en 4:220 lid 3)? Bij een verzekering alleen voor zover dat niet onredelijk is; bij een verblijvingsbeding noemt de wet het niet. -/
@[artikel "4:128"]
def GiftBijDode.terugTeHalen (g : GiftBijDode) (onredelijk : Bool) : Bool := match g with
  | .gift | .omzetting => true
  | .verzekering _ => !onredelijk
  | .verblijvingsbeding _ => false

/-- **Schuldeisers kunnen de begunstigde van een polis aanspreken, maar niet wie het huis door een verblijvingsbeding kreeg.** Voor inkorting door legitimarissen gelden zij wel allebei als legataris. -/
theorem art4_128_verblijving : (GiftBijDode.verblijvingsbeding false).terugTeHalen false = false ∧ (GiftBijDode.verblijvingsbeding false).alsLegaat false = true ∧ (GiftBijDode.verzekering true).terugTeHalen false = true ∧
    (GiftBijDode.verzekering true).terugTeHalen true = false ∧ Medewerkingsplichtige.giftbevoordeelde.gebonden = true := by decide

/-- Art. 4:126 lid 3: ook hier geldt de waardering van art. 4:66 en telt een gift aan de echtgenoot niet mee voor zover zij hem niet verrijkte (art. 4:68). Art. 4:69 wordt niet genoemd: ook een gebruikelijke gift telt hier voor de volle waarde. -/
@[artikel "4:126" 3]
def art4_126_lid3_waarde (g : Gift) : Nat := g.vorm.waarde - g.zonderVerrijking

/-- Een nog niet betaalde schenking telt niet verder dan de nalatenschap reikt. -/
theorem art4_126_lid3_toereikend (w u : Nat) (d : Dag) (k : Giftkarakter) : art4_126_lid3_waarde { vorm := .nietVerricht w u, prestatie := d } ≤ u ∧ art4_126_lid3_waarde { vorm := .gewoon w, prestatie := d, zonderVerrijking := w } = 0 ∧
    art4_126_lid3_waarde { vorm := .gewoon w, prestatie := d, karakter := k } = w :=
  ⟨Nat.min_le_right .., Nat.sub_self w, rfl⟩

/-- Art. 4:129: kan de opeisbaarheid van de legitieme ook worden uitgesteld bij wie door zo'n handeling is bevoordeeld? Ja, met dezelfde voorwaarde als art. 4:82: de vriendin die het huis door een verblijvingsbeding krijgt, is zo te beschermen. -/
@[artikel "4:129"]
def art4_129_uitstel (g : GiftBijDode) (alUitgevoerd : Bool) (bevoordeelde : Uitstelgerechtigde) : Bool := g.alsLegaat alUitgevoerd && bevoordeelde.uitstelMogelijk

/-- **Ook hier is een notarieel samenlevingscontract nodig.** -/
theorem art4_129_vriendin : art4_129_uitstel (.verblijvingsbeding false) false (.levensgezel true true) = true ∧ art4_129_uitstel (.verblijvingsbeding false) false (.levensgezel true false) = false := by decide

end Wetgeving.BurgerlijkWetboek
