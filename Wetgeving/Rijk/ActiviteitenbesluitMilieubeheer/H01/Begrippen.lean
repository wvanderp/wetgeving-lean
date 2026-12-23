import Basis.Verwijzing
import Wetgeving.Rijk.WetMilieubeheer.H01.Inrichting
import Wetgeving.Rijk.BesluitGeluidhinder.H01.Begrippen
import Wetgeving.Rijk.BesluitOmgevingsrecht.H02.Vergunningplicht
import Wetgeving.Rijk.Bouwbesluit2012.H07.BrandgevaarlijkeStoffen

/-!
# Activiteitenbesluit milieubeheer, art. 1.1–1.3c en 2.1: inrichtingtypen, gevoelige objecten, zorgplicht

Bron: BWBR0022762, toestand 1 juli 2023 (`BWBR0022762_2023-07-01_0.xml`), geldend op 31 december
2023. <https://wetten.overheid.nl/BWBR0022762/2023-12-31>

APV 4:1 neemt "inrichting type A" en "type B", "gevoelige gebouwen" en "gevoelige terreinen" uit dit
besluit over. APV 4:15 lid 2 wijkt waar het besluit in een situatie met reclame voorziet.
-/

namespace Wetgeving.ActiviteitenbesluitMilieubeheer

open WetMilieubeheer (Bedrijvigheid art1_1_lid4_inrichting)

/-! ## Type A, B en C (art. 1.2) -/

/-- Een activiteit uit hoofdstuk 3 of 4, met de feiten waarmee de lijst van "inrichting type A" onder i,
1°–16°, bepaalt of zij type A toelaat. -/
inductive ActiviteitH3H4 where
  /-- 1°: voedingsmiddelen; `alleenEigenMensen`: voor personen die in de inrichting wonen of
  werken. -/
  | voedingsmiddelen (alleenEigenMensen : Bool)
  /-- 2°: stookinstallatie, nominaal thermisch ingangsvermogen in kW; voor de verwarming van gebouwen
  of tapwater. -/
  | stookinstallatie (kW : Nat) (gebouwOfTapwater : Bool)
  /-- 3°: parkeergarage, aantal personenauto's. -/
  | parkeergarage (autos : Nat)
  /-- 4°: noodstroomaggregaat, uren in werking per jaar. -/
  | noodstroom (uren : Nat)
  /-- 5°: huishoudelijk afvalwater lozen; in een vuilwaterriool. -/
  | huishoudelijkAfvalwater (vuilwaterriool : Bool)
  /-- 6°: afvloeiend hemelwater lozen; afkomstig van een bodembeschermende voorziening. -/
  | hemelwater (vanBodembeschermendeVoorziening : Bool)
  /-- 7°: koelwater lozen; in een vuilwaterriool. -/
  | koelwater (vuilwaterriool : Bool)
  /-- 8°: grondwater lozen bij ontwatering, geen bodemsanering (art. 3.1 lid 1); op of in de bodem, of
  gedurende dit aantal uren. -/
  | grondwater (sanering opOfInBodem : Bool) (uren : Nat)
  /-- 9°: gasolie of biodiesel (ADR-klasse 3, geen bijkomend gevaar) in opslagtanks, liter. -/
  | gasolieTank (liter : Nat)
  /-- 12°: hetzelfde in verpakking, liter. -/
  | gasolieVerpakt (liter : Nat)
  /-- 10° en 13°: stoffen in opslagtanks of verpakking die niet gevaarlijk zijn en geen minerale olie
  of biodiesel. -/
  | nietGevaarlijkeStoffen
  /-- 11°: gevaarlijke stoffen als bedoeld in art. 7.6 lid 2 en 3 onder a–d Bouwbesluit 2012. -/
  | gevaarlijkeStoffen (voorraad : List Bouwbesluit2012.Stofvoorraad)
  /-- 14°: lozen bij periodiek reinigen van vaste objecten; alleen vuilafzetting. -/
  | reinigenObjecten (alleenVuilafzetting : Bool)
  /-- 15°. -/
  | acculader
  /-- 16°: inerte goederen op- en overslaan; stuifgevoelig. -/
  | inerteGoederen (stuifgevoelig : Bool)
  /-- Een andere activiteit uit hoofdstuk 3 of 4 die niet op de lijst staat, met het
  artikel dat haar regelt, zoals 3.147 (sport in de buitenlucht met terreinverlichting). -/
  | andere (artikel : String)
  deriving DecidableEq, Repr

/-- Art. 1.2, "inrichting type A", onder i, 1°–16°: de activiteit staat op de lijst. -/
@[artikel "1.2"]
def ActiviteitH3H4.opLijstTypeA : ActiviteitH3H4 → Bool
  | .voedingsmiddelen eigen => eigen
  | .stookinstallatie kW verwarming => decide (kW ≤ 1000) && verwarming
  | .parkeergarage n => decide (n ≤ 30)
  | .noodstroom uren => decide (uren ≤ 50)
  | .huishoudelijkAfvalwater riool => riool
  | .hemelwater vanVoorziening => !vanVoorziening
  | .koelwater riool => !riool
  | .grondwater sanering bodem uren => !sanering && (bodem || decide (uren ≤ 48))
  | .gasolieTank l => decide (l ≤ 1000)
  | .gasolieVerpakt l => decide (l ≤ 50)
  | .nietGevaarlijkeStoffen | .acculader => true
  | .gevaarlijkeStoffen l => Bouwbesluit2012.art7_6_lid2_lid3_toegestaan l
  | .reinigenObjecten vuil => vuil
  | .inerteGoederen stuift => !stuift
  | .andere _ => false

/-- Feiten voor de voorwaarden van "inrichting type A". -/
structure TypeAFeiten where
  /-- b: gevoelige objecten binnen 50 meter van de grens van de inrichting. -/
  gevoeligObjectBinnen50m : Bool := false
  /-- b: gemiddeld aantal transportbewegingen tussen 19.00 en 7.00 uur met motorvoertuigen boven
  3500 kg (ledig gewicht en laadvermogen samen), in tienden. -/
  zwaarTransportAvondNacht : Nat := 0
  /-- c: het hoogste equivalente muziekniveau in dB(A) dat aannemelijk is, in vertrekken in- of
  aanpandig aan gevoelige gebouwen. -/
  muziekVertrekAanpandig : Nat := 0
  /-- c: hetzelfde voor de andere vertrekken. -/
  muziekOverigVertrek : Nat := 0
  /-- d: muziek in de buitenlucht of op een open terrein. -/
  muziekBuiten : Bool := false
  /-- e: oefenterrein voor motorvoertuigen in de buitenlucht. -/
  oefenterreinMotorvoertuigen : Bool := false
  /-- f: grootste koelinstallatie, kilogram synthetisch koudemiddel. -/
  synthetischKoudemiddelKg : Nat := 0
  /-- g: activiteiten met afvalstoffen van buiten de inrichting. -/
  afvalVanBuiten : Bool := false
  /-- h: gemotoriseerde modellen in de open lucht. -/
  modellenBuiten : Bool := false
  /-- i: de activiteiten uit hoofdstuk 3 en 4 die in de inrichting worden verricht. -/
  activiteiten : List ActiviteitH3H4 := []
  deriving DecidableEq, Repr

/-- Art. 1.2, "inrichting type A", onder b–i. -/
@[artikel "1.2"]
def TypeAFeiten.voldoet (f : TypeAFeiten) : Bool :=
  (!f.gevoeligObjectBinnen50m || decide (f.zwaarTransportAvondNacht ≤ 40)) &&
  decide (f.muziekVertrekAanpandig ≤ 70) && decide (f.muziekOverigVertrek ≤ 80) &&
  !f.muziekBuiten && !f.oefenterreinMotorvoertuigen && decide (f.synthetischKoudemiddelKg ≤ 30) &&
  !f.afvalVanBuiten && !f.modellenBuiten && f.activiteiten.all (·.opLijstTypeA)

/-- Een bedrijvigheid met de feiten voor de indeling. -/
structure Inrichtingfeiten where
  bedrijvigheid : Bedrijvigheid
  /-- De feiten waarmee het Besluit omgevingsrecht (art. 2.1 lid 2) bepaalt of een
  omgevingsvergunning nodig is, voor zover zij niet uit de bedrijvigheid volgen. -/
  vergunning : BesluitOmgevingsrecht.Vergunningfeiten := {}
  typeA : TypeAFeiten := {}
  /-- Art. 2.16b lid 2: een windturbine in werking. -/
  windturbine : Bool := false
  deriving DecidableEq, Repr

/-- Omgevingsvergunning vereist voor een activiteit als bedoeld in art. 2.1 lid 1 onder e van de
Wabo. -/
def Inrichtingfeiten.vergunningplichtig (f : Inrichtingfeiten) : Bool :=
  BesluitOmgevingsrecht.art2_1_lid2_vergunningplichtig f.bedrijvigheid.kenmerken f.vergunning

inductive Inrichtingtype where
  | A | B | C
  deriving DecidableEq, Repr

/-- Art. 1.2: het type; `none` buiten een inrichting.

**Interpretatie:** type C noemt de categorieën van art. 1.1 lid 3 van de Wabo, type A en B de
vergunning van art. 2.1 lid 1 onder e van de Wabo. Dat lezen we als elkaars tegendeel. -/
@[artikel "1.2"]
def art1_2_type (f : Inrichtingfeiten) : Option Inrichtingtype :=
  if !art1_1_lid4_inrichting f.bedrijvigheid then none
  else if f.vergunningplichtig then some .C
  else if f.typeA.voldoet then some .A
  else some .B

/-! ## Gevoelige gebouwen en terreinen (art. 1.1) -/

/-- Een gebouw(deel) bij een inrichting. -/
structure Gebouw where
  soort : BesluitGeluidhinder.Gebouw := .overig
  bewoning : WetGeluidhinder.Bewoning := {}
  /-- Het gebouw hoort bij de betreffende inrichting. Art. 1.3c: ook een door een derde te bewonen
  agrarische bedrijfswoning telt als onderdeel van die inrichting. -/
  bijInrichting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1, "gevoelige gebouwen": woningen en andere geluidsgevoelige gebouwen, behalve die bij de
inrichting zelf. -/
@[artikel "1.1"]
def art1_1_gevoeligGebouw (g : Gebouw) : Bool :=
  (BesluitGeluidhinder.woning g.soort true g.bewoning ||
    BesluitGeluidhinder.art1_2_lid1_anderGeluidsgevoelig g.soort) && !g.bijInrichting

/-- Art. 1.1, "gevoelige terreinen". -/
@[artikel "1.1"]
def art1_1_gevoeligTerrein (t : BesluitGeluidhinder.Terrein) (bijInrichting : Bool) : Bool :=
  BesluitGeluidhinder.art1_2_lid3_geluidsgevoeligTerrein t && !bijInrichting

/-! ## Zorgplicht (art. 2.1) en reclame -/

/-- Art. 2.1 lid 1, voor lichthinder (lid 2 onder h). Art. 2.1a: type A en B, en type C voor zover
hoofdstuk 3 geldt. -/
@[artikel "2.1" 1]
structure Lichthinder where
  /-- De inrichting waarvan het licht komt; `none` als het licht nergens bij hoort. Het type volgt uit
  `art1_2_type`. -/
  inrichting : Option Inrichtingfeiten
  /-- Alleen voor type C: activiteiten waarop hoofdstuk 3 van toepassing is. -/
  activiteitHoofdstuk3 : Bool := false
  /-- Er ontstaat of kan lichthinder ontstaan door het in werking zijn van de inrichting. -/
  lichthinder : Bool
  /-- De drijver weet dat of had dat redelijkerwijs kunnen weten. -/
  wistOfKonWeten : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2.1a: reikwijdte van de zorgplicht. -/
@[artikel "2.1a"]
def art2_1a_reikwijdte (type : Option Inrichtingtype) (activiteitHoofdstuk3 : Bool) : Bool :=
  match type with
  | some .A | some .B => true
  | some .C => activiteitHoofdstuk3
  | none => false

/-- Koppelpunt APV 4:15 lid 2 (`voorzienBijActiviteitenbesluit`). Het besluit noemt het woord
"reclame" niet. Het voorziet daarom alleen via de zorgplicht van art. 2.1 lid 2 onder h: lichthinder,
bijvoorbeeld van een verlichte gevelreclame, die van een inrichting komt. -/
def reclame_voorziet (l : Lichthinder) : Bool :=
  art2_1a_reikwijdte (l.inrichting.bind art1_2_type) l.activiteitHoofdstuk3 && l.lichthinder && l.wistOfKonWeten

/-! ## Gevolgen -/

/-- Een café met achtergrondmuziek tot 70 dB(A) en zonder andere activiteiten. -/
def cafe : Inrichtingfeiten :=
  { bedrijvigheid := { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
                       kenmerken := { activiteiten := [.horeca none 0] } },
    typeA := { gevoeligObjectBinnen50m := true, muziekVertrekAanpandig := 70 } }

example : art1_2_type cafe = some .A := by decide

/-- Het bereiden van voedingsmiddelen voor klanten is een activiteit uit hoofdstuk 3 (art. 3.130) die
niet op de lijst onder i staat: een café met keuken is type B. Harder dan 70 dB(A) naast een woning
ook. Een keuken alleen voor het eigen personeel laat type A staan. -/
example : art1_2_type { cafe with typeA := { activiteiten := [.voedingsmiddelen false] } } = some .B ∧
    art1_2_type { cafe with typeA := { muziekVertrekAanpandig := 71 } } = some .B ∧
    art1_2_type { cafe with typeA := { activiteiten := [.voedingsmiddelen true] } } = some .A := by
  decide

/-- Een café is type C zodra het buiten optredens geeft waar meer dan 5.000 mensen tegelijk kunnen
zijn (Bor bijlage I, 19.4 onder d), en anders niet. -/
example : art1_2_type { cafe with vergunning := { muziekBuitenBezoekers := 5001 } } = some .C ∧
    art1_2_type { cafe with vergunning := { muziekBuitenBezoekers := 5000 } } = some .A := by decide

/-- Muziek op het terras sluit type A altijd uit. -/
theorem muziekBuiten_nietA (f : Inrichtingfeiten) (h : f.typeA.muziekBuiten = true) :
    art1_2_type f ≠ some .A := by
  unfold art1_2_type
  have : f.typeA.voldoet = false := by simp [TypeAFeiten.voldoet, h]
  simp only [this]
  split
  · simp
  · split <;> simp

/-- Er is een type precies als er een inrichting is. -/
theorem type_isSome (f : Inrichtingfeiten) :
    (art1_2_type f).isSome = art1_1_lid4_inrichting f.bedrijvigheid := by
  unfold art1_2_type
  cases art1_1_lid4_inrichting f.bedrijvigheid <;> simp
  split
  · rfl
  · split <;> rfl

/-- De eigen bedrijfswoning van de kroegbaas is geen gevoelig gebouw, de bovenbuur wel. -/
example : art1_1_gevoeligGebouw { bewoning := { bestemmingsplan := true }, bijInrichting := true } = false
    ∧ art1_1_gevoeligGebouw { bewoning := { bestemmingsplan := true } } = true := by decide

/-- Reclame zonder lichthinder (een doek, een bord) valt nooit onder het besluit, en reclame buiten
een inrichting evenmin. APV 4:15 blijft dan gelden. -/
theorem reclame_zonderLicht_ofInrichting (l : Lichthinder)
    (h : l.lichthinder = false ∨ l.inrichting.bind art1_2_type = none) : reclame_voorziet l = false := by
  rcases h with h | h <;> simp [reclame_voorziet, art2_1a_reikwijdte, h]

end Wetgeving.ActiviteitenbesluitMilieubeheer
