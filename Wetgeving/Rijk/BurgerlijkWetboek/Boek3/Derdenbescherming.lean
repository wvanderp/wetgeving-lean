import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 3, titel 4, afdeling 2: kopen van iemand die niet mocht verkopen (art. 3:86–3:88)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Art. 3:86 beschermt de koper van roerende zaken en toonderpapier, art. 3:88 die van al het andere, maar veel beperkter. `Overdracht.verkrijgt` telt de gewone overdracht (`Overdracht.geldig`) en beide beschermingen bij elkaar op. Voor registergoederen beschermen ook de openbare
registers (art. 3:24–3:26, `OpenbareRegisters.lean`).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Bescherming tegen onbevoegdheid (art. 3:86 en 3:88) -/

/-- Waarom de vervreemder onbevoegd was (art. 3:88 lid 1). -/
@[artikel "3:88" 1]
inductive OorzaakOnbevoegdheid where
  /-- Een vroegere overdracht was ongeldig, maar niet doordat de toenmalige vervreemder onbevoegd was: een gebrek in titel of levering. -/
  | gebrekInVroegereTitelOfLevering
  /-- De vroegere vervreemder was zelf onbevoegd. -/
  | vroegereVervreemderOnbevoegd
  /-- Er was geen vroegere overdracht: hij deed zich alleen voor als rechthebbende, of was failliet. -/
  | anders
  deriving DecidableEq, Repr

/-- De positie van de verkrijger. -/
@[artikel "3:86" 1, artikel "3:88" 1]
structure Verkrijgerspositie where
  wetenschap : Wetenschap := {}
  /-- Verkregen "om niet", dus gekregen. -/
  omNiet : Bool := false
  oorzaak : OorzaakOnbevoegdheid := .anders
  /-- Art. 3:87: gevraagd binnen drie jaar van wie hij het kreeg, en niet geantwoord. -/
  wegwijzersplichtGeschonden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:86 lid 1 (met 3:87 lid 1): roerende zaken en rechten aan toonder of order, geleverd volgens art. 3:90, 3:91 of 3:93, tegen een tegenprestatie en te goeder trouw. Titel en levering moeten verder kloppen: alleen de onbevoegdheid wordt gedekt. -/
@[artikel "3:86" 1, artikel "3:87" 1]
def Overdracht.beschermd86 (o : Overdracht) (v : Verkrijgerspositie) : Bool :=
  o.goed.roerendOfToonder && o.geleverd && [Levering.bezitsverschaffing, .machtsverschaffing, .papier, .papierMetEndossement].contains o.levering && !v.omNiet && v.wetenschap.teGoederTrouw && !v.wegwijzersplichtGeschonden

/-- Art. 3:88 lid 1: registergoederen, rechten op naam en andere goederen buiten art. 3:86. "Anders dan om niet" staat hier niet. -/
@[artikel "3:88" 1]
def Overdracht.beschermd88 (o : Overdracht) (v : Verkrijgerspositie) : Bool :=
  !o.goed.roerendOfToonder && o.geleverd && v.wetenschap.teGoederTrouw && v.oorzaak == .gebrekInVroegereTitelOfLevering

/-- Wordt de verkrijger rechthebbende, bevoegd geleverd of beschermd? -/
@[artikel "3:84" 1, artikel "3:86" 1, artikel "3:88" 1]
def Overdracht.verkrijgt (o : Overdracht) (v : Verkrijgerspositie) : Bool := o.geldig || (o.titel.geldig && (o.beschermd86 v || o.beschermd88 v))

/-- **Derdenbescherming herstelt alleen de onbevoegdheid.** Is de koop zelf nietig, dan helpt goede trouw niet. -/
theorem art3_86_titelNodig (o : Overdracht) (v : Verkrijgerspositie) (h : o.titel.geldig = false) : o.verkrijgt v = false := by simp [Overdracht.verkrijgt, Overdracht.geldig, h]

/-- **Wie te goeder trouw een geleende fiets koopt, wordt eigenaar; wie hem cadeau krijgt niet.** -/
theorem art3_86_geleendeFiets : Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } {} = true ∧
    Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } { omNiet := true } = false := by decide

/-- **Bij een huis is het omgekeerd: ook een geschonken huis kan beschermd zijn, maar een koper van een oplichter niet.** Beslissend is waar de fout zat: in een vroegere koop, of in wie er verkocht. -/
theorem art3_88_huis : let o : Overdracht := { goed := voorbeeldGrond, bevoegd := false, levering := .akteEnInschrijving }
    o.verkrijgt { omNiet := true, oorzaak := .gebrekInVroegereTitelOfLevering } = true ∧ o.verkrijgt { oorzaak := .anders } = false ∧ o.verkrijgt { oorzaak := .vroegereVervreemderOnbevoegd } = false := by decide

/-- **De beschermingen overlappen nooit.** -/
theorem art3_88_naast86 (o : Overdracht) (v : Verkrijgerspositie) : (o.beschermd86 v && o.beschermd88 v) = false := by
  cases h : o.goed.roerendOfToonder <;> simp [Overdracht.beschermd86, Overdracht.beschermd88, h]

/-- **Bij een stille cessie of een akte volgt nooit bescherming uit art. 3:86**: de koper van een vordering op naam moet het met art. 3:88 doen. -/
theorem art3_86_opNaam (o : Overdracht) (v : Verkrijgerspositie) (h : o.goed = .vordering .opNaam) : o.beschermd86 v = false := by simp [Overdracht.beschermd86, h, Goed.roerendOfToonder]

/-- Art. 3:94 lid 3, laatste zin: bij een stille cessie moet de goede trouw er nog zijn op het moment van mededeling. -/
@[artikel "3:94" 3]
def art3_94_goedeTrouwBeslissend (stil : Bool) (bijLevering bijMededeling : Wetenschap) : Bool := (if stil then bijMededeling else bijLevering).teGoederTrouw

/-- Art. 3:86 lid 2: een beperkt recht dat de verkrijger "kent noch behoort te kennen", vervalt; bij een levering onder opschortende voorwaarde pas als die is vervuld. Wie goede reden tot twijfel had, geldt als iemand die het behoorde te kennen (art. 3:11). -/
@[artikel "3:86" 2]
def art3_86_lid2_vervalt (o : Overdracht) (wetenschapRecht : Wetenschap) (omNiet : Bool) (voorwaardeVervuld : Bool) : Bool :=
  o.beschermd86 { wetenschap := wetenschapRecht, omNiet := omNiet } && (o.levering != .machtsverschaffing || voorwaardeVervuld)

/-- **Wie goede reden had om een pandrecht te vermoeden en niets onderzocht, koopt de machine met het pandrecht erop**, ook als onderzoek onmogelijk was (art. 3:11). Wie van niets wist of na onderzoek gerust mocht zijn, krijgt haar vrij; bij eigendomsvoorbehoud pas na de
laatste betaling. -/
theorem art3_86_lid2_twijfel (o : Overdracht) (w : Wetenschap) (omNiet v : Bool) (h : w.redenTotTwijfel = true) (hn : w.twijfelWeggenomen = false ∨ w.onderzoekOnmogelijk = true) : art3_86_lid2_vervalt o w omNiet v = false ∧
    (let koop : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing }; let voorbehoud : Overdracht := { goed := voorbeeldFiets, levering := .machtsverschaffing, omstandigheden := { opschortendeVoorwaarde := true } }
      art3_86_lid2_vervalt koop {} false false = true ∧ art3_86_lid2_vervalt koop { redenTotTwijfel := true, twijfelWeggenomen := true } false false = true ∧ art3_86_lid2_vervalt koop {} true false = false ∧
      art3_86_lid2_vervalt voorbehoud {} false false = false ∧ art3_86_lid2_vervalt voorbehoud {} false true = true) := by
  refine ⟨?_, by decide⟩
  rcases hn with hn | hn <;> simp [art3_86_lid2_vervalt, Overdracht.beschermd86, Wetenschap.teGoederTrouw, h, hn]

/-! ## Gestolen zaken (art. 3:86 lid 3 en 4) -/

/-- Een diefstal en hoe de zaak daarna is verkregen. -/
@[artikel "3:86" 3, artikel "3:86" 4]
structure Diefstal where
  gestolenOp : Dag
  /-- Onder a: verkregen door een natuurlijke persoon buiten beroep of bedrijf. -/
  doorConsument : Bool := false
  /-- Onder a: van een gewone winkelier in een bedrijfsruimte (een gebouw met erbij horende grond), geen veilinghouder, in de normale uitoefening van zijn bedrijf. -/
  vanWinkelier : Bool := false
  /-- Onder b: geld, toonder- of orderpapier. -/
  geldOfPapier : Bool := false
  /-- Lid 4: stuiting volgens art. 3:316, 3:318 en 3:319. -/
  stuitingen : List Stuiting := []
  deriving DecidableEq, Repr

/-- Art. 3:86 lid 3 en 4: kan de bestolen eigenaar de zaak op dag `op` opeisen bij een koper die lid 1 beschermt? Drie jaar vanaf de diefstal. Leeskeuze: de termijn loopt tot en met dezelfde datum drie jaar later; telt de dag van de diefstal mee, dan valt er een dag af. -/
@[artikel "3:86" 3, artikel "3:86" 4]
def Diefstal.opeisbaar (d : Diefstal) (op : Dag) : Bool := !(d.doorConsument && d.vanWinkelier) && !d.geldOfPapier && !isVerjaard (verjaringMet (jarenLater d.gestolenOp 3) 3 d.stuitingen) op

/-- **Een gestolen fiets uit de fietsenwinkel mag de consument houden, van de markt niet.** De marktkoopman heeft geen gebouwde bedrijfsruimte. Een handelaar die bij dezelfde winkel koopt, is ook niet veilig. -/
theorem art3_86_markt (d : Dag) (op : Dag) (h : op ≤ jarenLater d 3) :
    Diefstal.opeisbaar { gestolenOp := d, doorConsument := true, vanWinkelier := true } op = false ∧ Diefstal.opeisbaar { gestolenOp := d, doorConsument := true } op = true ∧
      Diefstal.opeisbaar { gestolenOp := d, vanWinkelier := true } op = true := by
  simp [Diefstal.opeisbaar, isVerjaard, verjaringMet, verlengMet, Nat.not_lt.2 h]

/-- **De drie jaar lopen vanaf de diefstal, niet vanaf de koop**: wie na drie jaar en een dag koopt, is meteen veilig. Alleen diefstal telt: wie zijn fiets uitleent of door oplichting afstaat, kan hem bij deze koper nooit terughalen. -/
theorem art3_86_naDrieJaar : Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 2, 9⟩ } (Datum.nr ⟨2024, 2, 9⟩) = true ∧ Diefstal.opeisbaar { gestolenOp := Datum.nr ⟨2021, 2, 8⟩ } (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- **Een brief is hier niet genoeg**: art. 3:86 lid 4 noemt art. 3:317 (aanmaning) niet. De eigenaar moet binnen de drie jaar procederen, of een erkenning krijgen. -/
@[artikel "3:86" 4]
def art3_86_lid4_stuit : Stuitingshandeling → Bool
  | .eis _ | .rechtsvervolging .. | .bindendAdvies .. | .erkenning => true
  | .aanmaning .. | .voorbehoud .. => false

/-! ## Wegwijzersplicht (art. 3:87) -/

/-- Art. 3:87: schendt de verkrijger zijn plicht? Vraagt iemand binnen drie jaar na de verkrijging van wie het goed kwam, dan moet hij onverwijld antwoorden met wat hij heeft of destijds genoeg mocht vinden. Niet voor geld. -/
@[artikel "3:87" 1, artikel "3:87" 2]
def art3_87_geschonden (verkregen gevraagd : Dag) (onverwijldGeantwoord geld : Bool) : Bool := decide (gevraagd ≤ jarenLater verkregen 3) && !onverwijldGeantwoord && !geld

/-- **Zwijgen kost de koper zijn eigendom**, ook al kocht hij volkomen te goeder trouw. -/
theorem art3_87_zwijgen (v : Verkrijgerspositie) (h : v.wegwijzersplichtGeschonden = true) : Overdracht.verkrijgt { goed := voorbeeldFiets, bevoegd := false, levering := .bezitsverschaffing } v = false := by
  have h1 : Goed.roerendOfToonder voorbeeldFiets = true := by decide
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, h, h1]

/-! ## Cultuurgoederen (art. 3:86a, 3:86b, 3:87a en 3:88 lid 2) -/

/-- Wie een cultuurgoed opeist, en waarop hij dat grondt. -/
@[artikel "3:86a" 1, artikel "3:86a" 2, artikel "3:86b" 1, artikel "3:88" 2]
inductive Cultuurgoedeiser where
  /-- Art. 3:86a lid 1: een EU- of EER-staat, voor een cultuurgoed volgens zijn eigen wet dat onrechtmatig buiten zijn grondgebied is gebracht. -/
  | eerStaat (cultuurgoed onrechtmatigBuitengebracht : Bool)
  /-- Art. 3:86a lid 2: de eigenaar van een goed dat bij het bezitsverlies beschermd was onder de Erfgoedwet, of dat niet zonder toestemming het land uit mocht. -/
  | eigenaarErfgoedwet (beschermdOfUitvoerverbod : Bool)
  /-- Art. 3:86b lid 1: een verdragsstaat of rechthebbende onder het Unesco-verdrag van 1970, via art. 6.7 Erfgoedwet. -/
  | unesco (grondArt6_7 : Bool)
  deriving DecidableEq, Repr

/-- De bescherming van art. 3:86 en 3:88 kan niet aan deze eiser worden tegengeworpen. -/
@[artikel "3:86a" 1, artikel "3:86a" 2, artikel "3:86b" 1, artikel "3:88" 2]
def Cultuurgoedeiser.doorbreektBescherming : Cultuurgoedeiser → Bool
  | .eerStaat a b => a && b
  | .eigenaarErfgoedwet b | .unesco b => b

/-- Art. 3:86a lid 2, tweede zin: wie in het register of op de inventarislijst als eigenaar stond, wordt vermoed dat toen te zijn geweest. -/
@[artikel "3:86a" 2]
def art3_86a_vermoedEigenaar (vermeld tegenbewijs : Bool) : Bool := vermeld && !tegenbewijs

/-- Art. 3:86a lid 3 en 4 en 3:86b lid 2 en 3: de vergoeding die de bezitter bij afgifte krijgt. `billijk`: wat de rechter vaststelt; minstens wat art. 3:120 en 3:121 geven (`minimum`). Geen vergoeding zonder zorgvuldigheid, en bij een eigenaar of verdragsstaat ook niet als art. 3:86 lid 3 al opeising zonder
vergoeding gaf. Bij een EER-staat (art. 3:86a lid 1) geldt die laatste uitzondering niet. -/
@[artikel "3:86a" 3, artikel "3:86a" 4, artikel "3:86b" 2, artikel "3:86b" 3]
def Cultuurgoedeiser.vergoeding (e : Cultuurgoedeiser) (zorgvuldig opeisbaarNaDiefstal : Bool) (billijk minimum : Nat) : Nat :=
  let uitgezonderd := match e with | .eerStaat .. => false | _ => opeisbaarNaDiefstal
  if zorgvuldig && !uitgezonderd then max billijk minimum else 0

/-- **Voor een gestolen schilderij betaalt een andere lidstaat de zorgvuldige koper, een Nederlandse eigenaar niet.** -/
theorem art3_86a_verschil (b m : Nat) : (Cultuurgoedeiser.eerStaat true true).vergoeding true true b m = max b m ∧ (Cultuurgoedeiser.eigenaarErfgoedwet true).vergoeding true true b m = 0 := by simp [Cultuurgoedeiser.vergoeding]

/-- De omstandigheden die bij de zorgvuldigheid meetellen (art. 3:87a lid 1). De weging is aan de rechter. -/
@[artikel "3:87a" 1]
inductive Zorgvuldigheidsomstandigheid where
  /-- a -/
  | documentatieHerkomst
  /-- b -/
  | uitvoervergunningen
  /-- c -/
  | hoedanigheidPartijen
  /-- d -/
  | prijs
  /-- e -/
  | registersEnInstantiesGeraadpleegd
  /-- f -/
  | overigeRedelijkeStappen
  deriving DecidableEq, Repr

/-- Wat een handelaar minstens moet doen (art. 3:87a lid 2). -/
@[artikel "3:87a" 2]
structure Handelaarscontrole where
  /-- a -/
  identiteitVerkoper : Bool
  /-- b -/
  schriftelijkeVerklaringBevoegdheid : Bool
  /-- c -/
  registerBijgehouden : Bool
  /-- d -/
  diefstalregistersGeraadpleegd : Bool
  deriving DecidableEq, Repr

/-- Art. 3:87a lid 1 en 2: `oordeelRechter` is de weging van lid 1. Bij een handelaar is elk verzuim van lid 2 beslissend; dat geldt alleen voor vorderingen van art. 3:86b, omdat lid 2 alleen "artikel 86b lid 2" noemt. -/
@[artikel "3:87a" 1, artikel "3:87a" 2]
def art3_87a_zorgvuldig (oordeelRechter : Bool) (vorderingArt86b : Bool) (handelaar : Option Handelaarscontrole) : Bool :=
  oordeelRechter && (!vorderingArt86b || handelaar.all fun c => c.identiteitVerkoper && c.schriftelijkeVerklaringBevoegdheid && c.registerBijgehouden && c.diefstalregistersGeraadpleegd)

/-- **Dezelfde slordige handelaar kan tegenover Peru onzorgvuldig zijn en tegenover Frankrijk niet.** De harde eisen gelden alleen bij het Unesco-verdrag. -/
theorem art3_87a_lid2_alleen86b (c : Handelaarscontrole) (h : c.identiteitVerkoper = false) : art3_87a_zorgvuldig true true (some c) = false ∧ art3_87a_zorgvuldig true false (some c) = true := by simp [art3_87a_zorgvuldig, h]

/-- Art. 3:87a lid 3: een veilinghouder die de eisen niet naleeft, bij het aannemen of door het goed zomaar terug te geven, handelt onrechtmatig tegenover wie teruggave kan vorderen. -/
@[artikel "3:87a" 3]
def art3_87a_lid3_onrechtmatig (aangenomenOfTeruggegeven zorgvuldig : Bool) : Bool := aangenomenOfTeruggegeven && !zorgvuldig

vereist RichtlijnCultuurgoederen art "2" lid 1 voor Cultuurgoedeiser omdat "art. 3:86a lid 1: het begrip cultuurgoed en de teruggave"
vereist Erfgoedwet art "3.11" voor art3_86a_vermoedEigenaar omdat "art. 3:86a lid 2: het register van beschermde cultuurgoederen"
vereist Erfgoedwet art "4.22" voor Cultuurgoedeiser omdat "art. 3:86a lid 2: verbod om buiten Nederland te brengen"
vereist Erfgoedwet art "6.7" voor Cultuurgoedeiser omdat "art. 3:86b lid 1: de vordering tot teruggave"
vereist WetboekVanBurgerlijkeRechtsvordering art "1011a" voor Cultuurgoedeiser omdat "art. 3:86b lid 1: de vordering tot teruggave"
vereist WetboekVanStrafrecht art "437" voor Handelaarscontrole omdat "art. 3:87a lid 2: wie een handelaar is"

end Wetgeving.BurgerlijkWetboek
