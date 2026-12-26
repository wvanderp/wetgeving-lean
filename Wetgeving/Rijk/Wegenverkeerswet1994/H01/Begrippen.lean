import Basis.Verwijzing
import Basis.Tijd

/-!
# Wegenverkeerswet 1994, hoofdstuk I: algemene bepalingen (art. 1 en 2)

Bron: BWBR0006622, toestand 1 september 2026. <https://wetten.overheid.nl/BWBR0006622/2026-09-01>
Sinds 2024 kreeg art. 1 er drie begrippen bij, over erkenningen (`H01ba/Erkenningen.lean`). De begrippen hieronder zijn
niet veranderd. Art. 1a, over lichte elektrische voertuigen, staat wel in de tekst maar geldt nog niet; een ingangsdatum is er niet
(Stb. 2023, 377).

De APV gebruikt uit art. 1 lid 1:

* onder b, **wegen**: APV 1:1 "weg", en daarmee vrijwel alle verboden "op de weg"
  (2:11, 2:19, 4:7, 5:2–5:12, 5:32–5:33);
* onder e, **bromfiets**: APV 1:1 "bromfiets" (4:6b, 4:13, 5:32, 5:33).

Onder e steunt op onder c (motorrijtuig) en ea (fiets met trapondersteuning). Die zijn hier
ook uitgewerkt. Het RVV 1990 berust op deze wet; volgens de aanhef van art. 1 lid 1 gelden
deze definities ook daar ("in deze wet en de daarop berustende bepalingen").

Maten zijn natuurlijke getallen: snelheid in km/h, cilinderinhoud in cm³, vermogen in
**watt** (4 kW = 4000, 0,25 kW = 250), massa in kg. Feitelijke kenmerken van een voertuig
zijn velden; wat ze zijn, bepalen het voertuig en zijn papieren.

`gehandicaptenvoertuig` gebruikt de wet in onder e zonder het zelf te definiëren. Die
definitie staat in art. 1 RVV 1990 en verwijst op haar beurt naar de bromfiets. Hier is het
daarom een parameter; `Wetgeving.RVV1990.art1_gehandicaptenvoertuig_vastPunt` laat zien dat
de twee definities samen consistent zijn.
-/

namespace Wetgeving.Wegenverkeerswet1994

/-! ## Art. 1 lid 1 onder b: wegen -/

/-- De onderdelen die art. 1 lid 1 onder b tot een weg rekent. -/
inductive Wegonderdeel where
  /-- De weg of het pad zelf. -/
  | wegOfPad
  /-- Een brug of duiker die in de weg ligt. -/
  | brugOfDuiker
  /-- Een pad dat tot de weg behoort (bijv. een trottoir of vrijliggend fietspad). -/
  | bijbehorendPad
  /-- Een berm of zijkant die tot de weg behoort. -/
  | bermOfZijkant
  deriving DecidableEq, Repr

/-- Een stuk grond, voor zover art. 1 lid 1 onder b het nodig heeft. `onderdeel = none`: het
is geen (onderdeel van een) weg of pad, bijv. een plantsoen of een privéterrein zonder pad.
`openVoorOpenbaarVerkeer` betreft de weg of het pad waartoe het onderdeel behoort. -/
structure Wegvak where
  onderdeel : Option Wegonderdeel := none
  openVoorOpenbaarVerkeer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder b: "wegen: alle voor het openbaar verkeer openstaande wegen of paden met
inbegrip van de daarin liggende bruggen en duikers en de tot die wegen behorende paden en
bermen of zijkanten". -/
@[artikel "1" 1]
def art1_lid1_b_weg (w : Wegvak) : Bool :=
  w.onderdeel.isSome && w.openVoorOpenbaarVerkeer

/-- Een berm hoort bij de weg zodra de weg openstaat voor het openbaar verkeer. -/
example : art1_lid1_b_weg { onderdeel := some .bermOfZijkant, openVoorOpenbaarVerkeer := true } =
    true := by decide

/-- Een afgesloten bedrijfsweg is geen weg in de zin van de wet. -/
theorem art1_lid1_b_gesloten_geenWeg (o : Option Wegonderdeel) :
    art1_lid1_b_weg { onderdeel := o, openVoorOpenbaarVerkeer := false } = false := by
  simp [art1_lid1_b_weg]

/-! ## Voertuigkenmerken -/

/-- De motor van een voertuig ("mechanische kracht, op of aan het voertuig zelf aanwezig").
Onder e onderscheidt verbrandingsmotoren met elektrische ontsteking (vonkontsteking,
cilinderinhoud telt) van andere verbrandingsmotoren (netto vermogen telt) en elektromotoren
(nominaal continu maximumvermogen telt). -/
inductive Motor where
  | verbranding (elektrischeOntsteking : Bool) (cilinderinhoud nettoMaxVermogen : Nat)
  | elektro (nominaalContinuMaxVermogen : Nat)
  deriving DecidableEq, Repr

/-- Feitelijke kenmerken van een voertuig voor art. 1 lid 1 onder c, e en ea. -/
structure Voertuig where
  /-- Mechanische kracht op of aan het voertuig zelf (`none`: geen motor). -/
  motor : Option Motor := none
  /-- Voortbewogen door elektrische tractie met stroomtoevoer van elders (trolleybus). -/
  tractieVanElders : Bool := false
  /-- Bestemd om langs spoorstaven te worden voortbewogen (tram, trein). -/
  langsSpoorstaven : Bool := false
  /-- Het voertuig is een fiets. De wet definieert "fiets" niet. -/
  fiets : Bool := false
  /-- Onder ea: de aandrijfkracht van de hulpmotor vermindert geleidelijk en wordt onderbroken
  bij 25 km/h, of eerder als de bestuurder ophoudt met trappen. -/
  hulpmotorSchakeltAf : Bool := false
  wielen : Nat := 0
  /-- Door de constructie bepaalde maximumsnelheid (km/h). -/
  constructiesnelheid : Nat := 0
  /-- Ledige massa in kg, de massa van de batterijen van elektrische voertuigen niet
  inbegrepen (onder e, subonderdeel c). -/
  ledigeMassa : Nat := 0
  /-- Onder e, subonderdeel d: voor dit motorrijtuig is een typegoedkeuring volgens
  EU-voorschriften vereist. -/
  euTypegoedkeuringVereist : Bool := false
  /-- Slot van onder e: het afgegeven kentekenbewijs duidt het voertuig als bromfiets aan. -/
  kentekenbewijsBromfiets : Bool := false
  deriving DecidableEq, Repr

/-! ## Art. 1 lid 1 onder ea en c: fiets met trapondersteuning, motorrijtuig -/

/-- Art. 1 lid 1 onder ea: "fietsen met trapondersteuning: fietsen die zijn voorzien van een
elektrische hulpmotor met een nominaal continu vermogen van maximaal 0,25 kW en waarvan de
aandrijfkracht geleidelijk vermindert en tenslotte wordt onderbroken wanneer het voertuig een
snelheid van 25 km/h bereikt, of eerder, indien de bestuurder ophoudt met trappen". -/
@[artikel "1" 1]
def art1_lid1_ea_fietsMetTrapondersteuning (v : Voertuig) : Bool :=
  v.fiets && v.hulpmotorSchakeltAf &&
    match v.motor with
    | some (.elektro p) => decide (p ≤ 250)
    | _ => false

/-- Art. 1 lid 1 onder c: "motorrijtuigen: alle voertuigen, bestemd om anders dan langs
spoorstaven te worden voortbewogen uitsluitend of mede door een mechanische kracht, op of aan
het voertuig zelf aanwezig dan wel door elektrische tractie met stroomtoevoer van elders, met
uitzondering van fietsen met trapondersteuning". -/
@[artikel "1" 1]
def art1_lid1_c_motorrijtuig (v : Voertuig) : Bool :=
  !v.langsSpoorstaven && (v.motor.isSome || v.tractieVanElders) &&
    !art1_lid1_ea_fietsMetTrapondersteuning v

/-! ## Art. 1 lid 1 onder e: bromfiets -/

/-- Onder e, subonderdeel a: "een verbrandingsmotor met een cilinderinhoud van niet meer dan
50 cm³ of een elektromotor met een nominaal continu maximumvermogen van niet meer dan 4 kW". -/
def Motor.bromfietsTweewieler : Motor → Bool
  | .verbranding _ cil _ => decide (cil ≤ 50)
  | .elektro p => decide (p ≤ 4000)

/-- Onder e, subonderdelen b en c, 1° tot en met 3°. Interpretatiekeuze: "andere dan onder 1°
genoemde motoren" zijn verbrandingsmotoren zonder elektrische ontsteking (zoals een diesel);
een motor met elektrische ontsteking boven 50 cm³ valt dus niet alsnog onder 2°. Zo luidt
ook de Europese categorie L2e/L6e. -/
def Motor.bromfietsMeerwieler : Motor → Bool
  | .verbranding true cil _ => decide (cil ≤ 50)
  | .verbranding false _ p => decide (p ≤ 4000)
  | .elektro p => decide (p ≤ 4000)

/-- Onder e, subonderdeel d: "uitgerust met een elektromotor met een nominaal continu
maximumvermogen van niet meer dan 4 kW". -/
def Motor.elektroTot4kW : Motor → Bool
  | .elektro p => decide (p ≤ 4000)
  | _ => false

/-- Art. 1 lid 1 onder e, subonderdeel d: "een motorrijtuig met een door de constructie bepaalde
maximumsnelheid van niet meer dan 25 km/h, uitgerust met een elektromotor [≤ 4 kW], niet zijnde
een gehandicaptenvoertuig, waarvoor geen typegoedkeuring overeenkomstig in het kader van de
Europese Unie tot stand gekomen voorschriften vereist is". `gehandicapt`: zie de moduledoc. -/
@[artikel "1" 1]
def art1_lid1_e_d (gehandicapt : Bool) (v : Voertuig) : Bool :=
  art1_lid1_c_motorrijtuig v && decide (v.constructiesnelheid ≤ 25) &&
    v.motor.any Motor.elektroTot4kW && !gehandicapt && !v.euTypegoedkeuringVereist

/-- Art. 1 lid 1 onder e, subonderdeel a: motorrijtuig op twee wielen, ten hoogste 45 km/h,
motor als in `Motor.bromfietsTweewieler`, geen gehandicaptenvoertuig en niet onder d. -/
@[artikel "1" 1]
def art1_lid1_e_a (gehandicapt : Bool) (v : Voertuig) : Bool :=
  art1_lid1_c_motorrijtuig v && v.wielen == 2 && decide (v.constructiesnelheid ≤ 45) &&
    v.motor.any Motor.bromfietsTweewieler && !gehandicapt && !art1_lid1_e_d gehandicapt v

/-- Art. 1 lid 1 onder e, subonderdeel b: motorrijtuig op drie wielen, ten hoogste 45 km/h,
geen gehandicaptenvoertuig en niet onder d, met een motor als in 1°–3°. -/
@[artikel "1" 1]
def art1_lid1_e_b (gehandicapt : Bool) (v : Voertuig) : Bool :=
  art1_lid1_c_motorrijtuig v && v.wielen == 3 && decide (v.constructiesnelheid ≤ 45) &&
    v.motor.any Motor.bromfietsMeerwieler && !gehandicapt && !art1_lid1_e_d gehandicapt v

/-- Art. 1 lid 1 onder e, subonderdeel c: motorrijtuig op vier wielen, ten hoogste 45 km/h,
ledige massa (zonder batterijen) minder dan 350 kg, geen gehandicaptenvoertuig en niet onder d,
met een motor als in 1°–3°. -/
@[artikel "1" 1]
def art1_lid1_e_c (gehandicapt : Bool) (v : Voertuig) : Bool :=
  art1_lid1_c_motorrijtuig v && v.wielen == 4 && decide (v.constructiesnelheid ≤ 45) &&
    decide (v.ledigeMassa < 350) && v.motor.any Motor.bromfietsMeerwieler && !gehandicapt &&
    !art1_lid1_e_d gehandicapt v

/-- Art. 1 lid 1 onder e: bromfiets. Subonderdelen a–d, en: "In ieder geval wordt als
bromfiets aangemerkt een voertuig dat blijkens het afgegeven kentekenbewijs als bromfiets is
aangeduid". `gehandicapt` zegt of het voertuig een gehandicaptenvoertuig is (art. 1 RVV 1990). -/
@[artikel "1" 1]
def art1_lid1_e_bromfiets (gehandicapt : Bool) (v : Voertuig) : Bool :=
  art1_lid1_e_a gehandicapt v || art1_lid1_e_b gehandicapt v || art1_lid1_e_c gehandicapt v ||
    art1_lid1_e_d gehandicapt v || v.kentekenbewijsBromfiets

/-- Zonder kentekenbewijs als bromfiets is elke bromfiets een motorrijtuig. -/
theorem art1_lid1_e_bromfiets_is_motorrijtuig (g : Bool) (v : Voertuig)
    (h : art1_lid1_e_bromfiets g v = true) (hk : v.kentekenbewijsBromfiets = false) :
    art1_lid1_c_motorrijtuig v = true := by
  cases hm : art1_lid1_c_motorrijtuig v <;>
    simp_all [art1_lid1_e_bromfiets, art1_lid1_e_a, art1_lid1_e_b, art1_lid1_e_c, art1_lid1_e_d]

/-- Een gehandicaptenvoertuig is alleen een bromfiets als het kentekenbewijs dat zegt. -/
theorem art1_lid1_e_gehandicapt (v : Voertuig) :
    art1_lid1_e_bromfiets true v = v.kentekenbewijsBromfiets := by
  simp [art1_lid1_e_bromfiets, art1_lid1_e_a, art1_lid1_e_b, art1_lid1_e_c, art1_lid1_e_d]

/-- Een fiets met trapondersteuning is geen motorrijtuig, en zonder kentekenbewijs als bromfiets
dus ook geen bromfiets. -/
theorem art1_lid1_ea_geenBromfiets (g : Bool) (v : Voertuig)
    (h : art1_lid1_ea_fietsMetTrapondersteuning v = true) (hk : v.kentekenbewijsBromfiets = false) :
    art1_lid1_c_motorrijtuig v = false ∧ art1_lid1_e_bromfiets g v = false := by
  have hm : art1_lid1_c_motorrijtuig v = false := by simp [art1_lid1_c_motorrijtuig, h]
  refine ⟨hm, ?_⟩
  cases hb : art1_lid1_e_bromfiets g v
  · rfl
  · exact absurd (art1_lid1_e_bromfiets_is_motorrijtuig g v hb hk) (by simp [hm])

/-! ### Voorbeelden -/

/-- Een gewone e-bike: hulpmotor van 250 W die bij 25 km/h afschakelt. -/
def voorbeeldEbike : Voertuig :=
  { motor := some (.elektro 250), fiets := true, hulpmotorSchakeltAf := true, wielen := 2,
    constructiesnelheid := 25 }

/-- Een speed-pedelec: de trapondersteuning loopt door tot 45 km/h. -/
def voorbeeldSpeedPedelec : Voertuig :=
  { motor := some (.elektro 4000), fiets := true, wielen := 2, constructiesnelheid := 45,
    euTypegoedkeuringVereist := true }

/-- Een benzinescooter van 50 cm³ (snor- of bromscooter). -/
def voorbeeldScooter : Voertuig :=
  { motor := some (.verbranding true 50 2500), wielen := 2, constructiesnelheid := 45,
    euTypegoedkeuringVereist := true }

/-- Een elektrische step (25 km/h, 350 W) zonder Europese typegoedkeuringsplicht. -/
def voorbeeldStep : Voertuig :=
  { motor := some (.elektro 350), wielen := 2, constructiesnelheid := 25 }

/-- Een personenauto. -/
def voorbeeldAuto : Voertuig :=
  { motor := some (.verbranding true 1600 80000), wielen := 4, constructiesnelheid := 180,
    ledigeMassa := 1200, euTypegoedkeuringVereist := true }

/-- Een tram (langs spoorstaven) en een trolleybus (tractie van elders). -/
def voorbeeldTram : Voertuig :=
  { tractieVanElders := true, langsSpoorstaven := true, wielen := 8, constructiesnelheid := 70 }
def voorbeeldTrolleybus : Voertuig :=
  { tractieVanElders := true, wielen := 6, constructiesnelheid := 70,
    euTypegoedkeuringVereist := true }

example : art1_lid1_ea_fietsMetTrapondersteuning voorbeeldEbike = true ∧
    art1_lid1_c_motorrijtuig voorbeeldEbike = false ∧
    art1_lid1_e_bromfiets false voorbeeldEbike = false := by decide
/-- De speed-pedelec is geen fiets met trapondersteuning maar een bromfiets onder a. -/
example : art1_lid1_ea_fietsMetTrapondersteuning voorbeeldSpeedPedelec = false ∧
    art1_lid1_e_a false voorbeeldSpeedPedelec = true := by decide
example : art1_lid1_e_a false voorbeeldScooter = true := by decide
/-- De e-step valt onder subonderdeel d (en dus niet onder a). -/
example : art1_lid1_e_d false voorbeeldStep = true ∧ art1_lid1_e_a false voorbeeldStep = false :=
  by decide
example : art1_lid1_c_motorrijtuig voorbeeldAuto = true ∧
    art1_lid1_e_bromfiets false voorbeeldAuto = false := by decide
example : art1_lid1_c_motorrijtuig voorbeeldTram = false ∧
    art1_lid1_c_motorrijtuig voorbeeldTrolleybus = true := by decide
/-- Een 50 cm³-scooter met een motor van 60 cm³ is geen bromfiets, ook niet op drie wielen. -/
example : art1_lid1_e_bromfiets false { voorbeeldScooter with
    motor := some (.verbranding true 60 3000), wielen := 3 } = false := by decide

/-! ## Art. 2: de belangen van de verkeersregels -/

/-- De belangen waartoe regels krachtens de wet kunnen strekken (art. 2 lid 1–3). Lid 4
(uitvoering van verdragen en EU-besluiten) is hier weggelaten. Een gemeentelijke verordening
mag de verkeersregels alleen aanvullen voor zover zij andere belangen dient (vergelijk de
toelichting bij APV 4:6b en 4:7; art. 121 Gemeentewet). -/
@[artikel "2"]
inductive Art2_Belang where
  /-- Lid 1 a. -/
  | veiligheidOpDeWeg
  /-- Lid 1 b. -/
  | beschermingWeggebruikersEnPassagiers
  /-- Lid 1 c. -/
  | instandhoudingEnBruikbaarheidWeg
  /-- Lid 1 d. -/
  | vrijheidVanHetVerkeer
  /-- Lid 2 a: overlast, hinder of schade door het verkeer en milieugevolgen. -/
  | overlastHinderSchadeMilieu
  /-- Lid 2 b: aantasting van karakter of functie van objecten of gebieden. -/
  | karakterOfFunctieGebied
  /-- Lid 3 a–e. -/
  | energieTarievenRegistersFraudeZbo
  deriving DecidableEq, Repr

/-- Art. 2 lid 1: de kernbelangen van de verkeersregels. -/
@[artikel "2" 1]
def art2_lid1_kernbelang : Art2_Belang → Bool
  | .veiligheidOpDeWeg | .beschermingWeggebruikersEnPassagiers
  | .instandhoudingEnBruikbaarheidWeg | .vrijheidVanHetVerkeer => true
  | _ => false

end Wetgeving.Wegenverkeerswet1994
