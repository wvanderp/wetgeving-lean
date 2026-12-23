import wetgeving.WetMilieubeheer.H01.Inrichting
import wetgeving.BesluitGeluidhinder.H01.Begrippen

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
  /-- i: er is een activiteit uit hoofdstuk 3 of 4 die niet op de lijst 1°–16° staat. -/
  andereActiviteitH3H4 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.2, "inrichting type A", onder b–i. -/
def TypeAFeiten.voldoet (f : TypeAFeiten) : Bool :=
  (!f.gevoeligObjectBinnen50m || decide (f.zwaarTransportAvondNacht ≤ 40)) &&
  decide (f.muziekVertrekAanpandig ≤ 70) && decide (f.muziekOverigVertrek ≤ 80) &&
  !f.muziekBuiten && !f.oefenterreinMotorvoertuigen && decide (f.synthetischKoudemiddelKg ≤ 30) &&
  !f.afvalVanBuiten && !f.modellenBuiten && !f.andereActiviteitH3H4

/-- Een bedrijvigheid met de feiten voor de indeling. -/
structure Inrichtingfeiten where
  bedrijvigheid : Bedrijvigheid
  /-- Omgevingsvergunning vereist voor een activiteit als bedoeld in art. 2.1 lid 1 onder e van de
  Wabo: een categorie die het Besluit omgevingsrecht (art. 2.1 lid 2) vergunningplichtig noemt. -/
  vergunningplichtig : Bool := false
  typeA : TypeAFeiten := {}
  /-- Art. 2.16b lid 2: een windturbine in werking. -/
  windturbine : Bool := false
  deriving DecidableEq, Repr

inductive Inrichtingtype where
  | A | B | C
  deriving DecidableEq, Repr

/-- Art. 1.2: het type; `none` buiten een inrichting.

**Interpretatie:** type C noemt de categorieën van art. 1.1 lid 3 van de Wabo, type A en B de
vergunning van art. 2.1 lid 1 onder e van de Wabo. Dat lezen we als elkaars tegendeel. -/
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
def art1_1_gevoeligGebouw (g : Gebouw) : Bool :=
  (BesluitGeluidhinder.woning g.soort true g.bewoning ||
    BesluitGeluidhinder.art1_2_lid1_anderGeluidsgevoelig g.soort) && !g.bijInrichting

/-- Art. 1.1, "gevoelige terreinen". -/
def art1_1_gevoeligTerrein (t : BesluitGeluidhinder.Terrein) (bijInrichting : Bool) : Bool :=
  BesluitGeluidhinder.art1_2_lid3_geluidsgevoeligTerrein t && !bijInrichting

/-! ## Zorgplicht (art. 2.1) en reclame -/

/-- Art. 2.1 lid 1, voor lichthinder (lid 2 onder h). Art. 2.1a: type A en B, en type C voor zover
hoofdstuk 3 geldt. -/
structure Lichthinder where
  /-- Type van de inrichting waarvan het licht komt. -/
  type : Option Inrichtingtype
  /-- Alleen voor type C: activiteiten waarop hoofdstuk 3 van toepassing is. -/
  activiteitHoofdstuk3 : Bool := false
  /-- Er ontstaat of kan lichthinder ontstaan door het in werking zijn van de inrichting. -/
  lichthinder : Bool
  /-- De drijver weet dat of had dat redelijkerwijs kunnen weten. -/
  wistOfKonWeten : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2.1a: reikwijdte van de zorgplicht. -/
def art2_1a_reikwijdte (type : Option Inrichtingtype) (activiteitHoofdstuk3 : Bool) : Bool :=
  match type with
  | some .A | some .B => true
  | some .C => activiteitHoofdstuk3
  | none => false

/-- Koppelpunt APV 4:15 lid 2 (`voorzienBijActiviteitenbesluit`). Het besluit noemt het woord
"reclame" niet. Het voorziet daarom alleen via de zorgplicht van art. 2.1 lid 2 onder h: lichthinder,
bijvoorbeeld van een verlichte gevelreclame, die van een inrichting komt. -/
def reclame_voorziet (l : Lichthinder) : Bool :=
  art2_1a_reikwijdte l.type l.activiteitHoofdstuk3 && l.lichthinder && l.wistOfKonWeten

/-! ## Gevolgen -/

/-- Een café met achtergrondmuziek tot 70 dB(A) en zonder andere activiteiten. -/
def cafe : Inrichtingfeiten :=
  { bedrijvigheid := { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
                       kenmerken := { activiteiten := [.horeca none 0] } },
    typeA := { gevoeligObjectBinnen50m := true, muziekVertrekAanpandig := 70 } }

example : art1_2_type cafe = some .A := by decide

/-- Het bereiden van voedingsmiddelen voor klanten is een activiteit uit hoofdstuk 3 (art. 3.130) die
niet op de lijst onder i staat: een café met keuken is type B. Harder dan 70 dB(A) naast een woning
ook. -/
example : art1_2_type { cafe with typeA := { andereActiviteitH3H4 := true } } = some .B ∧
    art1_2_type { cafe with typeA := { muziekVertrekAanpandig := 71 } } = some .B := by decide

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
    (h : l.lichthinder = false ∨ l.type = none) : reclame_voorziet l = false := by
  rcases h with h | h <;> simp [reclame_voorziet, art2_1a_reikwijdte, h]

end Wetgeving.ActiviteitenbesluitMilieubeheer
