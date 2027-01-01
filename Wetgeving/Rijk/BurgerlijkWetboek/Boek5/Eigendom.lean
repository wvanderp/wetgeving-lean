import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.VerkrijgendeVerjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad

/-!
# Burgerlijk Wetboek Boek 5, titel 1: eigendom in het algemeen (art. 5:1–5:3) en vruchten (art. 5:17)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Wat een zaak, een bestanddeel en een vrucht is, komt uit Boek 3. Art. 5:17 staat hier omdat het de uitzondering op art. 5:1 lid 3 is.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat de eigenaar mag (art. 5:1) -/

/-- **Eigendom is "het meest omvattende recht" op een zaak** (art. 5:1 lid 1): op elke zaak waarop een ander recht gebruik kan geven, kan de eigendom dat ook, en zij is zelf geen beperkt recht dat uit een ruimer recht is afgeleid (art. 3:8). Andersom geldt dat niet: een losse kraam kan iemands eigendom zijn, maar niet in erfpacht worden gegeven. -/
theorem art5_1_meestOmvattend (r : Recht) (o : Object) : ((rechtsgrondVanZeggenschap r o).isSome = true → rechtsgrondVanZeggenschap .eigendom o = some .zakelijk) ∧ art3_8_beperkt .eigendom = false ∧
    (rechtsgrondVanZeggenschap .eigendom voorbeeldKraam).isSome = true ∧ rechtsgrondVanZeggenschap .erfpacht voorbeeldKraam = none := by
  refine ⟨fun h => ?_, rfl, by decide, by decide⟩
  have hz : art3_2a_zaakbepalingenGelden o = true := by
    cases r <;> simp_all [rechtsgrondVanZeggenschap, Recht.geeftGebruik, Recht.mogelijkOp, art3_3_onroerend, art3_2_zaak, art3_2a_zaakbepalingenGelden]
  simp [rechtsgrondVanZeggenschap, Recht.geeftGebruik, Recht.mogelijkOp, Recht.soort, hz]

/-- Een gebruik van de zaak door de eigenaar, met de drie grenzen van art. 5:1 lid 2. -/
@[artikel "5:1" 2]
structure Eigenaarsgebruik where
  /-- "mits dit gebruik niet strijdt met rechten van anderen": een recht dat tegen ieder werkt, zoals een erfdienstbaarheid of het eigendomsrecht van de buurman. -/
  strijdMetRechtVanAnder : Bool := false
  /-- Hetzelfde, als het recht van de ander alleen een vordering op deze eigenaar is, zoals uit een contract. -/
  strijdMetVorderingVanAnder : Bool := false
  /-- "op wettelijke voorschriften … gegronde beperkingen" -/
  strijdMetWettelijkVoorschrift : Bool := false
  /-- "regels van ongeschreven recht" (open norm) -/
  strijdMetOngeschrevenRecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:1 lid 1 en 2: het gebruik staat de eigenaar vrij, met uitsluiting van een ieder. -/
@[artikel "5:1" 1, artikel "5:1" 2]
def Eigenaarsgebruik.vrij (g : Eigenaarsgebruik) : Bool :=
  !(g.strijdMetRechtVanAnder || g.strijdMetVorderingVanAnder || g.strijdMetWettelijkVoorschrift || g.strijdMetOngeschrevenRecht)

/-- Hetzelfde gebruik, bekeken als gedraging tegenover een ander (art. 6:162 lid 2). Leeskeuze: wie alleen een contract schendt, maakt niet al daardoor "inbreuk op een recht"; dat is een tekortkoming (art. 6:74). -/
def Eigenaarsgebruik.alsGedraging (g : Eigenaarsgebruik) : Gedraging :=
  { inbreukOpRecht := g.strijdMetRechtVanAnder, strijdMetWettelijkePlicht := g.strijdMetWettelijkVoorschrift, strijdMetOngeschrevenRecht := g.strijdMetOngeschrevenRecht }

/-- **Buiten contract houdt de eigendom op waar de onrechtmatige daad begint.** De drie grenzen van art. 5:1 lid 2 zijn dan de drie gronden van art. 6:162 lid 2; alleen een rechtvaardigingsgrond kan daar nog tussen komen. -/
theorem art5_1_grensIsOnrechtmatigheid (g : Eigenaarsgebruik) (h : g.strijdMetVorderingVanAnder = false) : art6_162_lid2_onrechtmatig g.alsGedraging = !g.vrij ∧
    art6_162_lid2_onrechtmatig { g.alsGedraging with rechtvaardigingsgrond := true } = false := by
  simp [art6_162_lid2_onrechtmatig, Eigenaarsgebruik.alsGedraging, Eigenaarsgebruik.vrij, h]

/-- **Wie zijn huis gebruikt op een manier die hij de buurman contractueel had beloofd na te laten, mag dat niet, maar pleegt daarmee alleen nog geen onrechtmatige daad.** Schendt hij een erfdienstbaarheid, dan wel. -/
theorem art5_1_contract : Eigenaarsgebruik.vrij { strijdMetVorderingVanAnder := true } = false ∧ art6_162_lid2_onrechtmatig (Eigenaarsgebruik.alsGedraging { strijdMetVorderingVanAnder := true }) = false ∧
    Eigenaarsgebruik.vrij { strijdMetRechtVanAnder := true } = false ∧ art6_162_lid2_onrechtmatig (Eigenaarsgebruik.alsGedraging { strijdMetRechtVanAnder := true }) = true := by decide

/-! ## Vruchten (art. 5:1 lid 3 en 5:17) -/

/-- Art. 5:1 lid 3 en 5:17: van wie een natuurlijke vrucht is. Wie krachtens een genotsrecht recht op de vruchten heeft, zoals een vruchtgebruiker of pachter, gaat voor de eigenaar. `none`: de vrucht zit nog vast en is bestanddeel. -/
@[artikel "5:1" 3, artikel "5:17"]
def vruchtVan (eigenaar : String) (genotsgerechtigde : Option String) (afgescheiden : Bool) : Option String :=
  if Vruchtsoort.natuurlijk.zelfstandig afgescheiden false then some (genotsgerechtigde.getD eigenaar) else none

/-- **De appel is pas van iemand apart als hij van de boom is**, en dan van de vruchtgebruiker als die er is. Art. 3:216 geeft de vruchtgebruiker op dezelfde dag dezelfde vrucht, zolang zijn recht loopt. -/
theorem art5_17_vruchtgebruiker (e v : String) (afgescheiden : Bool) (d : Dag) :
    (vruchtVan e (some v) afgescheiden == some v) = ((Ontvangst.vrucht .natuurlijk (if afgescheiden then some d else none) none).toekomt d == .vruchtgebruiker) ∧
    vruchtVan e none true = some e := by
  cases afgescheiden <;> simp [vruchtVan, Vruchtsoort.zelfstandig, Ontvangst.toekomt]

/-! ## Opeisen (art. 5:2) -/

/-- Op grond waarvan iemand andermans zaak onder zich heeft (art. 5:2: "zonder recht"). -/
@[artikel "5:2"]
inductive Houdtitel where
  | geen
  /-- Een zakelijk of persoonlijk recht dat gebruik geeft; `tegenEigenaar`: het is ook tegen deze eigenaar in te roepen. Een pandhouder hoort bij `pandrecht`: pand geeft geen gebruik. -/
  | gebruiksrecht (r : Recht) (tegenEigenaar : Bool)
  /-- Een pandrecht. `inMachtGebracht`: de zaak is krachtens het pand in zijn macht gebracht, bij de vestiging (art. 3:236 lid 1) of later (art. 3:237 lid 3); bij stil pand is dat niet zo. -/
  | pandrecht (inMachtGebracht tegenEigenaar : Bool)
  /-- Een retentierecht (art. 3:290). `eigenaar`: is hij zelf de schuldenaar van de vordering, of een derde die zijn recht op een bepaalde dag verkreeg (art. 3:291)? -/
  | retentierecht (r : Retentie) (eigenaar : Afgifteiser)
  deriving DecidableEq, Repr

/-- Houdt hij de zaak met recht? Een pandhouder mag de zaak niet gebruiken, maar haar wel houden. -/
def Houdtitel.geeftRecht : Houdtitel → Bool
  | .geen => false
  | .gebruiksrecht r tegen => r.geeftGebruik && tegen
  | .pandrecht inMacht tegen => inMacht && tegen
  | .retentierecht r eigenaar => r.werktTegen eigenaar

/-- Art. 5:2: de eigenaar kan de zaak opeisen van een ieder die haar zonder recht houdt. -/
@[artikel "5:2"]
def art5_2_kanOpeisen (isEigenaar : Bool) (t : Houdtitel) : Bool := isEigenaar && !t.geeftRecht

/-- **Een hypotheek geeft geen recht om in het huis te blijven, huur wel.** -/
theorem art5_2_huurderEnBank : art5_2_kanOpeisen true (.gebruiksrecht .huur true) = false ∧ art5_2_kanOpeisen true (.gebruiksrecht .hypotheek true) = true := by decide

/-- **Een horloge in vuistpand bij een vriend die geld uitleende, kan de eigenaar pas opeisen als het pandrecht is geëindigd**, bijvoorbeeld door aflossing: de pandhouder houdt het met recht, ook al mag hij het niet dragen. Een pandhuis werkt anders: dat wordt zelf eigenaar als de belener niet op tijd betaalt, of is het al (art. 7:130 lid 1). Een stille pandhouder die het horloge zomaar meeneemt, houdt het zonder recht, net als wie zijn pand van een onbevoegde kreeg en niet wordt beschermd. -/
theorem art5_2_horloge : art5_2_kanOpeisen true (.pandrecht true true) = false ∧ Recht.pand.geeftGebruik = false ∧ art5_2_kanOpeisen true .geen = true ∧
    art5_2_kanOpeisen true (.pandrecht false true) = true ∧ art5_2_kanOpeisen true (.pandrecht true false) = true ∧ art5_2_kanOpeisen false .geen = false := by decide

/-- **Is de rekening betaald, dan moet de garage de auto teruggeven.** Tot dan houdt het retentierecht de eigenaar tegen: altijd als hij zelf de klant is, en anders als de garage niet hoefde te twijfelen (art. 3:291 lid 2). -/
theorem art5_2_garage (r : Retentie) (d : Dag) (b : Bool) (hw : r.wettelijkGeval = true) (hm : r.inMacht = true) (hz : r.zorgkosten = 0) :
    art5_2_kanOpeisen true (.retentierecht r .schuldenaar) = decide (r.openstaand = 0) ∧
    (r.grondslag = .overeenkomst b true → art5_2_kanOpeisen true (.retentierecht r (.rechthebbende d)) = decide (r.openstaand = 0)) := by
  refine ⟨?_, fun ht => ?_⟩ <;> rcases Nat.eq_zero_or_pos r.openstaand with h | h <;>
    simp_all [art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, Retentiegrondslag.tegenOuderRecht, Nat.ne_of_gt]

/-- Art. 3:295: raakt de zaak uit de macht van de retentor, dan kan hij haar opeisen "onder dezelfde voorwaarden als een eigenaar" (art. 5:2). `r`: het retentierecht voor het verlies; `t`: op grond waarvan de ander haar heeft, ook tegenover de eigenaar; `sinds`: de dag waarop de ander zijn recht op de zaak kreeg. Kwam zij bij de schuldenaar of de rechthebbende, dan is het recht geëindigd (art. 3:294).
Leeskeuze: een gebruiksrecht of pandrecht waartegen het retentierecht werkt (art. 3:291 lid 1 en 2), houdt de retentor niet tegen, ook als de eigenaar het wel moet dulden. Andere lezing: hij staat precies gelijk met de eigenaar.
Heeft de ander zelf een retentierecht, dan telt `sinds` niet: de retentor kan de zaak niet opeisen als de eigenaar dat niet kan, en ook niet als dat recht tegen hem werkt. Zijn eigen recht is dan van de dag waarop hij vordering en zaak allebei had. -/
@[artikel "3:295"]
def Retentie.kanOpeisen (r : Retentie) (m : Machtsverlies) (t : Houdtitel) (sinds : Option Dag := none) : Bool :=
  r.magOpschorten && m == .bijDerde false && match t with
    | .retentierecht ander _ => art5_2_kanOpeisen true t && !ander.werktTegen (.rechthebbende (max r.vorderingOntstaan r.inMachtSinds))
    | _ => art5_2_kanOpeisen true t || sinds.any fun d => r.werktTegen (.rechthebbende d)

/-- **Verhuurt de eigenaar de auto terwijl de garage hem vasthoudt, en haalt de huurder hem weg, dan kan de garage hem opeisen; de eigenaar kan dat niet.** Van een huurder van voor de reparatie alleen als het retentierecht ook tegen een ouder recht werkt (art. 3:291 lid 2). Vordering en macht van dag 5. -/
theorem art3_295_huurder (n : Nat) (g : Retentiegrondslag) : let r : Retentie := { openstaand := n + 1, vorderingOntstaan := 5, inMachtSinds := 5, grondslag := g }; let huur : Houdtitel := .gebruiksrecht .huur true
    art5_2_kanOpeisen true huur = false ∧ r.kanOpeisen (.bijDerde false) huur (some 6) = true ∧ r.kanOpeisen (.bijDerde false) huur (some 5) = g.tegenOuderRecht ∧ r.kanOpeisen (.bijDerde true) huur (some 6) = false ∧
    r.kanOpeisen (.bijSchuldenaarOfRechthebbende none) huur (some 6) = false ∧ ({ r with openstaand := 0 } : Retentie).kanOpeisen (.bijDerde false) huur (some 6) = false := by
  have hh : art5_2_kanOpeisen true (.gebruiksrecht .huur true) = false := by decide
  simp [Retentie.kanOpeisen, Retentie.werktTegen, Retentie.magOpschorten, hh]

/-- **Laat de dief de gestolen auto bij een tweede garage repareren die niets kon vermoeden, dan kan de eerste garage hem daar niet opeisen**, net zomin als de eigenaar (art. 3:291 lid 2 en 3:295). Kon de tweede garage het wel vermoeden, of is haar rekening betaald, dan kan de eerste dat wel. Ook als haar recht alleen tegen de eigenaar niet werkt, maar wel tegen de eerste garage, valt er niets op te eisen. Eerste garage van dag 5, tweede van dag 9. -/
theorem art3_295_tweedeGarage (e : Dag) (he : e ≤ 9) (sinds : Option Dag) : let eerste : Retentie := { openstaand := 100, vorderingOntstaan := 5, inMachtSinds := 5 }; let tweede (geenTwijfel : Bool) : Retentie := { openstaand := 100, vorderingOntstaan := 9, inMachtSinds := 9, grondslag := .overeenkomst false geenTwijfel }
    let bij (r : Retentie) : Houdtitel := .retentierecht r (.rechthebbende e); eerste.kanOpeisen (.bijDerde false) (bij (tweede true)) sinds = false ∧ art5_2_kanOpeisen true (bij (tweede true)) = false ∧ eerste.kanOpeisen (.bijDerde false) (bij (tweede false)) sinds = true ∧
    eerste.kanOpeisen (.bijDerde false) (bij { tweede true with openstaand := 0 }) sinds = true ∧
    (let vroeger : Retentie := { openstaand := 100, vorderingOntstaan := 3, inMachtSinds := 3 }; art5_2_kanOpeisen true (.retentierecht vroeger (.rechthebbende 2)) = true ∧ eerste.kanOpeisen (.bijDerde false) (.retentierecht vroeger (.rechthebbende 2)) sinds = false) := by
  have h9 : ¬ (9 : Dag) < e := Nat.not_lt.2 he
  simp [Retentie.kanOpeisen, art5_2_kanOpeisen, Houdtitel.geeftRecht, Retentie.werktTegen, Retentie.magOpschorten, Retentiegrondslag.tegenOuderRecht, h9]

/-- **Het recht van de garage is zo oud als de jongste van haar twee eisen: een rekening en de auto.** Zij had al sinds dag 5 een rekening maar kreeg de auto pas op dag 9, of andersom. Een ander van wie het retentierecht van dag 7 is, gaat dan voor, ook als de eigenaar de auto daar wel kan opeisen (hij is eigenaar sinds dag 2). Had zij op dag 5 allebei, dan kan zij de auto daar wel opeisen. -/
theorem art3_295_beideNodig : let eerste (vordering macht : Dag) : Retentie := { openstaand := 100, vorderingOntstaan := vordering, inMachtSinds := macht }
    let bijAnder : Houdtitel := .retentierecht { openstaand := 100, vorderingOntstaan := 7, inMachtSinds := 7 } (.rechthebbende 2)
    art5_2_kanOpeisen true bijAnder = true ∧ (eerste 5 9).kanOpeisen (.bijDerde false) bijAnder = false ∧ (eerste 9 5).kanOpeisen (.bijDerde false) bijAnder = false ∧ (eerste 5 5).kanOpeisen (.bijDerde false) bijAnder = true := by decide

/-- **Wordt de auto uit de garage gestolen, dan kan ook de garage hem bij de dief opeisen**, niet alleen de eigenaar. Niet als de rekening al was betaald, als zij de auto zelf aan de klant meegaf, of als zij hem al terug heeft; en net als een eigenaar niet van wie hem met recht heeft, tenzij het retentierecht tegen dat gebruiksrecht werkt (`art3_295_huurder`). Voor een ander met een retentierecht, zie `art3_295_tweedeGarage`. -/
theorem art3_295_dief (r : Retentie) (t : Houdtitel) (h : r.magOpschorten = true) (d : Option Dag) : ((∀ a e, t ≠ .retentierecht a e) → r.kanOpeisen (.bijDerde false) t = art5_2_kanOpeisen true t) ∧ r.kanOpeisen (.bijDerde false) .geen = true ∧ r.kanOpeisen (.bijDerde false) (.gebruiksrecht .huur true) = false ∧
    r.kanOpeisen (.bijSchuldenaarOfRechthebbende d) t = false ∧ r.kanOpeisen (.bijDerde true) t = false ∧ Retentie.kanOpeisen { r with wettelijkGeval := false } (.bijDerde false) t = false := by
  have ho : art5_2_kanOpeisen true .geen = true := rfl
  have hh : art5_2_kanOpeisen true (.gebruiksrecht .huur true) = false := by decide
  refine ⟨fun ht => ?_, ?_⟩
  · cases t <;> simp_all [Retentie.kanOpeisen]
  · simp [Retentie.kanOpeisen, h, ho, hh]
    simp [Retentie.magOpschorten]

/-- **De eigendom zelf verjaart niet, maar na twintig jaar is de bezitter eigenaar en valt er niets meer op te eisen** (art. 3:105). Bezit van een dief sinds 8 februari 2004: op 8 februari 2024 kan de eigenaar nog, een dag later niet meer. -/
theorem art5_2_naTwintigJaar : let nogEigenaar := fun op => !art3_105_verkrijgt (Bezitsaanspraak.vordering (.beeindigingBezit (Datum.nr ⟨2004, 2, 8⟩))).laatsteDag [{ van := Datum.nr ⟨2004, 2, 8⟩, teGoederTrouw := false }] op
    art5_2_kanOpeisen (nogEigenaar (Datum.nr ⟨2024, 2, 8⟩)) .geen = true ∧ art5_2_kanOpeisen (nogEigenaar (Datum.nr ⟨2024, 2, 9⟩)) .geen = false := by decide +kernel

/-! ## Bestanddelen (art. 5:3) -/

/-- Art. 5:3: de eigenaar van de hoofdzaak is eigenaar van wat er bestanddeel van is (art. 3:4), "voor zover de wet niet anders bepaalt", zoals bij opstal (art. 5:101) en netten (art. 5:20 lid 2). -/
@[artikel "5:3"]
def art5_3_vanEigenaarHoofdzaak (z : Zaakverband) (wetBepaaltAnders : Bool) : Bool := art3_4_bestanddeel z && !wetBepaaltAnders

/-- **Een eigendomsvoorbehoud op een ingebouwde motor is niets waard**: hij hoort naar verkeersopvatting bij de auto en is dus van de eigenaar daarvan, ook als hij er zo uit kan. Een los meegeleverde krik blijft van de leverancier. -/
theorem art5_3_motor (verbonden : Bool) : art5_3_vanEigenaarHoofdzaak { onderdeelNaarVerkeersopvatting := true, verbonden := verbonden } false = true ∧
    art5_3_vanEigenaarHoofdzaak {} false = false ∧ art5_3_vanEigenaarHoofdzaak { verbonden := true, afscheidenBeschadigt := true } true = false := by cases verbonden <;> decide

end Wetgeving.BurgerlijkWetboek
