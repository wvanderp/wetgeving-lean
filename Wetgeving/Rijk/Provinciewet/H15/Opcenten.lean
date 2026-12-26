import Wetgeving.Rijk.Provinciewet.H15.Verordening

/-!
# Provinciewet, hoofdstuk XV: opcenten op de motorrijtuigenbelasting (art. 222, 222a en 232g)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De provincie heft over elke honderd euro van een vast rijkstarief een aantal euro's extra. Dat tarief (lid 3) staat stil: het is niet het tarief dat de Belastingdienst nu voor het Rijk rekent. Bedragen zijn in eurocent, per tijdvak van drie
maanden; opcenten in honderdsten (144,00 is 14400).
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 222: tarief en maximum -/

/-- Art. 222 lid 3 onder a: de korting op het tarief voor bijzondere personenauto's. -/
@[artikel "222" 3]
inductive Tariefsoort where
  | gewoon
  /-- 1°: een kampeerauto (art. 23a Wet op de motorrijtuigenbelasting 1994): gedeeld door twee. -/
  | kampeerauto
  /-- 2°: uitsluitend op elektriciteit of waterstof (art. 23b lid 1 van die wet): maal het percentage van dat jaar. -/
  | uitstootvrij (procent : Nat)
  /-- 3°: kermis- of circusvoertuig, werktuig of werkplaats (art. 30 lid 1 onder b en c van die wet): gedeeld door vier. -/
  | kermisOfWerktuig
  deriving DecidableEq, Repr

/-- Waarvoor opcenten kunnen worden geheven (art. 222 lid 1 en 3). -/
@[artikel "222" 1, artikel "222" 3]
inductive Voertuig where
  /-- a: een personenauto, met de massa rijklaar in kilogram. -/
  | personenauto (massa : Nat) (soort : Tariefsoort)
  /-- b. -/
  | motorrijwiel
  /-- c: een handelaarskenteken (art. 37 lid 3 Wegenverkeerswet 1994). -/
  | handelaarskenteken
  /-- Bijvoorbeeld een bestelauto, vrachtauto of autobus. -/
  | ander
  deriving DecidableEq, Repr

vereist WetOpDeMotorrijtuigenbelasting1994 art "2" voor Voertuig omdat "wat een personenauto en een motorrijwiel is"
vereist WetOpDeMotorrijtuigenbelasting1994 art "23b" lid 1 voor Tariefsoort omdat "het percentage voor auto's zonder uitstoot"
vereist WetOpDeMotorrijtuigenbelasting1994 art "30" lid 1 voor Tariefsoort omdat "het kwarttarief"

/-- De massa op honderdtallen, waarbij vijftig naar beneden gaat. Interpretatiekeuze: art. 222 zegt niet hoe men tussen twee regels van de tabel leest; art. 232g lid 2 laat de opcenten "als motorrijtuigenbelasting" heffen, en die wet rondt zo af. -/
@[artikel "222" 3]
def massaklasse (massa : Nat) : Nat := (massa + 49) / 100 * 100

vereist WetOpDeMotorrijtuigenbelasting1994 art "22" lid 1 voor massaklasse omdat "afronden op honderd kilogram"

/-- Art. 222 lid 3 onder a: de tabel voor personenauto's, in cent. -/
@[artikel "222" 3]
def tabeltarief (massa : Nat) : Nat :=
  let m := massaklasse massa
  if m ≤ 600 then 1450 else if m = 700 then 1733 else if m = 800 then 2040 else if m = 900 then 2698 else if m = 1000 then 3412 else 4581 + 1168 * ((m - 1100) / 100)

/-- Art. 222 lid 3: het tarief waarover de opcenten worden berekend; `none`: er kunnen geen opcenten worden geheven. -/
@[artikel "222" 1, artikel "222" 3]
def Voertuig.tarief : Voertuig → Option Nat
  | .personenauto massa soort => some (match soort with
      | .gewoon => tabeltarief massa
      | .kampeerauto => tabeltarief massa / 2
      | .uitstootvrij p => tabeltarief massa * p / 100
      | .kermisOfWerktuig => tabeltarief massa / 4)
  | .motorrijwiel => some 780
  | .handelaarskenteken => some 4581
  | .ander => none

/-- De tabel naast de tekst, met de grenzen tussen de klassen. **Een auto van 1.500 kilo betaalt per kwartaal over € 92,53, een motor over € 7,80, en een bestelbus van een bedrijf niets.** -/
theorem tarief_tabel : [600, 650, 651, 700, 800, 900, 1000, 1100, 1200, 1500].map tabeltarief = [1450, 1450, 1733, 1733, 2040, 2698, 3412, 4581, 5749, 9253] ∧ (Voertuig.personenauto 1500 .gewoon).tarief = some 9253 ∧
    (Voertuig.personenauto 1500 .kampeerauto).tarief = some 4626 ∧ (Voertuig.personenauto 1500 (.uitstootvrij 70)).tarief = some 6477 ∧ (Voertuig.personenauto 1500 .kermisOfWerktuig).tarief = some 2313 ∧
    Voertuig.motorrijwiel.tarief = some 780 ∧ Voertuig.handelaarskenteken.tarief = some 4581 ∧ Voertuig.ander.tarief = none := by decide

/-- Art. 222 lid 2: ten hoogste 144,00 opcenten, volgens de tekst die op 26 december 2026 geldt. Lid 5 vervangt dit getal elk jaar. -/
@[artikel "222" 2]
def art222_lid2_maximum : Nat := 14400

/-- Art. 222 lid 2 en 6: mogen provinciale staten dit vaststellen? Niet boven het maximum, en voor alle motorrijtuigen hetzelfde aantal. -/
@[artikel "222" 2, artikel "222" 6]
def art222_aantalToegestaan (aantallenPerSoort : List Nat) : Bool := aantallenPerSoort.all fun a => a == aantallenPerSoort.headD 0 && decide (a ≤ art222_lid2_maximum)

/-- **Een provincie kan elektrische auto's of oldtimers niet met minder opcenten sparen**: het aantal is voor iedereen gelijk. Boven het maximum kan niemand gaan. -/
theorem art222_gelijk : art222_aantalToegestaan [9000, 9000] = true ∧ art222_aantalToegestaan [9000, 4500] = false ∧ art222_aantalToegestaan [14400, 14400] = true ∧ art222_aantalToegestaan [14401] = false := by decide

/-- Art. 222 lid 3: de opcenten per drie maanden, naar beneden afgerond op een cent. -/
@[artikel "222" 3]
def Voertuig.opcenten (v : Voertuig) (aantal : Nat) : Nat := v.tarief.getD 0 * aantal / 10000

/-- **Het hoogste dat een provincie voor een auto van 1.500 kilo kan vragen, is € 133,24 per kwartaal.** Zonder besluit van provinciale staten is het nul. -/
theorem opcenten_maximum (v : Voertuig) : (Voertuig.personenauto 1500 .gewoon).opcenten art222_lid2_maximum = 13324 ∧ v.opcenten 0 = 0 ∧ Voertuig.ander.opcenten art222_lid2_maximum = 0 := by
  refine ⟨by decide, by simp [Voertuig.opcenten], by decide⟩

/-- Art. 222 lid 4: komen hoofdsom en opcenten voor een oldtimer samen boven het maximum van art. 84a lid 2 Wet op de motorrijtuigenbelasting 1994, dan zijn de opcenten het maximum min de hoofdsom, die zelf niet boven het maximum telt. In
cent. -/
@[artikel "222" 4]
def art222_lid4_opcenten (hoofdsom opcenten maximum : Nat) : Nat := if maximum < hoofdsom + opcenten then maximum - min hoofdsom maximum else opcenten

vereist WetOpDeMotorrijtuigenbelasting1994 art "84a" lid 2 voor art222_lid4_opcenten omdat "het maximum voor oldtimers"

/-- **Het Rijk gaat voor.** Met het maximum van € 158 krijgt de provincie wat overblijft, en niets als de hoofdsom alleen al hoger is. Samen komt het nooit boven het maximum, als de hoofdsom daar zelf onder blijft. -/
theorem art222_lid4_rijkEerst (h o m : Nat) (hm : h ≤ m) : h + art222_lid4_opcenten h o m ≤ m ∧ art222_lid4_opcenten 10000 9000 15800 = 5800 ∧ art222_lid4_opcenten 16000 9000 15800 = 0 ∧ art222_lid4_opcenten 5000 4000 15800 = 4000 := by
  refine ⟨?_, by decide, by decide, by decide⟩
  unfold art222_lid4_opcenten; split <;> omega

/-- Art. 222 lid 5: het maximum voor het volgende jaar: (het niet afgeronde getal, in honderdduizendsten; het afgeronde getal, in tienden). De tabelcorrectiefactor is in duizendsten. Gerekend wordt steeds met het niet afgeronde getal. -/
@[artikel "222" 5]
def art222_lid5_volgendMaximum (onafgerond factor : Nat) : Nat × Nat := (onafgerond * factor / 1000, (onafgerond * factor / 1000 + 5000) / 10000)

vereist WetInkomstenbelasting2001 art "10.2" voor art222_lid5_volgendMaximum omdat "de tabelcorrectiefactor"

/-- Bij een factor van 1,020 wordt 144,00 het getal 146,88, afgerond 146,9; een jaar later rekent men verder met 146,88. Vijf honderdsten gaan naar boven. -/
theorem art222_lid5_onafgerond : art222_lid5_volgendMaximum 14400000 1020 = (14688000, 1469) ∧ art222_lid5_volgendMaximum 14688000 1020 = (14981760, 1498) ∧ (art222_lid5_volgendMaximum 14404000 1000).2 = 1440 ∧
    (art222_lid5_volgendMaximum 14405000 1000).2 = 1441 := by decide

/-- Art. 222 lid 7: het jaarlijkse overzicht van de motorrijtuigen: verstrekt vóór 1 september, naar de toestand per 1 juli. -/
@[artikel "222" 7]
def art222_lid7_tijdig (verstrekt stand : Datum) : Bool := decide (verstrekt.nr < Datum.nr ⟨verstrekt.jaar, 9, 1⟩) && stand == ⟨verstrekt.jaar, 7, 1⟩

/-- Zo weten provinciale staten op tijd voor de begroting en het besluit van 1 december hoeveel een opcent oplevert. -/
theorem art222_lid7_grenzen : art222_lid7_tijdig ⟨2026, 8, 31⟩ ⟨2026, 7, 1⟩ = true ∧ art222_lid7_tijdig ⟨2026, 9, 1⟩ ⟨2026, 7, 1⟩ = false ∧ art222_lid7_tijdig ⟨2026, 8, 31⟩ ⟨2026, 1, 1⟩ = false := by decide +kernel

/-! ## Art. 222a: invoeren, wijzigen en verdelen -/

/-- Een besluit over de opcenten (art. 222a lid 1). -/
@[artikel "222a" 1]
structure Opcentenbesluit where
  ingang : Datum
  /-- De dag waarop de minister van Financiën een afschrift kreeg. -/
  afschrift : Datum
  deriving DecidableEq, Repr

/-- Art. 222a lid 1: alleen per 1 januari, met een afschrift vóór 1 december van het jaar ervoor. -/
@[artikel "222a" 1]
def Opcentenbesluit.inOrde (b : Opcentenbesluit) : Bool := b.ingang.maand == 1 && b.ingang.dag == 1 && decide (b.afschrift.nr < Datum.nr ⟨b.ingang.jaar - 1, 12, 1⟩)

/-- 30 november is op tijd, 1 december niet, en halverwege het jaar verhogen kan nooit. -/
theorem opcentenbesluit_grenzen : (Opcentenbesluit.mk ⟨2027, 1, 1⟩ ⟨2026, 11, 30⟩).inOrde = true ∧ (Opcentenbesluit.mk ⟨2027, 1, 1⟩ ⟨2026, 12, 1⟩).inOrde = false ∧ (Opcentenbesluit.mk ⟨2027, 7, 1⟩ ⟨2026, 11, 1⟩).inOrde = false ∧
    (Opcentenbesluit.mk ⟨2027, 1, 2⟩ ⟨2026, 11, 1⟩).inOrde = false := by decide +kernel

/-- Art. 222a lid 2: het aantal voor een tijdvak: het oude als het tijdvak vóór de ingang van het besluit is begonnen. -/
@[artikel "222a" 2]
def art222a_lid2_aantal (beginTijdvak ingang : Dag) (oud nieuw : Nat) : Nat := if beginTijdvak < ingang then oud else nieuw

/-- Wie zijn kwartaal op 15 december begint, betaalt tot half maart het oude aantal. -/
theorem art222a_lid2_lopendTijdvak (o n : Nat) : art222a_lid2_aantal (Datum.nr ⟨2026, 12, 15⟩) (Datum.nr ⟨2027, 1, 1⟩) o n = o ∧ art222a_lid2_aantal (Datum.nr ⟨2027, 1, 1⟩) (Datum.nr ⟨2027, 1, 1⟩) o n = n := by
  have h1 : Datum.nr ⟨2026, 12, 15⟩ < Datum.nr ⟨2027, 1, 1⟩ := by decide +kernel
  exact ⟨by unfold art222a_lid2_aantal; rw [ite_eq_left h1], by simp [art222a_lid2_aantal]⟩

/-- Voor wie de opcenten worden berekend (art. 222a lid 3, 4 en 6). -/
@[artikel "222a" 3, artikel "222a" 4, artikel "222a" 6]
inductive Houder where
  /-- Woont of is gevestigd in deze provincie bij het begin van het tijdvak; `i`: haar plaats in de lijst. -/
  | inProvincie (i : Nat)
  /-- Lid 4: niet in Nederland gevestigd, maar wel belastingplichtig. -/
  | buitenland
  /-- Lid 3: bij naheffing. -/
  | naheffing
  deriving DecidableEq, Repr

/-- Art. 222a lid 3, 4 en 6: het aantal opcenten, met `perProvincie` de aantallen van alle provincies. Naheffing gaat naar het hoogste aantal, een buitenlandse houder betaalt het laagste. Verhuizen tijdens het tijdvak verandert niets
(`_verhuisdNaar`). -/
@[artikel "222a" 3, artikel "222a" 4, artikel "222a" 6]
def Houder.aantal (perProvincie : List Nat) (_verhuisdNaar : Option Nat) : Houder → Nat
  | .inProvincie i => perProvincie.getD i 0
  | .buitenland => perProvincie.min?.getD 0
  | .naheffing => perProvincie.max?.getD 0

vereist WetOpDeMotorrijtuigenbelasting1994 art "33" voor Houder.aantal omdat "lid 3: de feiten waarvoor wordt nageheven"

/-- **Wie wordt betrapt zonder belasting te betalen, betaalt de opcenten van de duurste provincie, waar hij ook woont.** Een belastingplichtige die niet in Nederland woont, betaalt die van de goedkoopste. -/
theorem houder_aantal (v : Option Nat) : let p := [9500, 7000, 9900]
    Houder.naheffing.aantal p v = 9900 ∧ Houder.buitenland.aantal p v = 7000 ∧ (Houder.inProvincie 0).aantal p v = 9500 ∧ (Houder.inProvincie 0).aantal p v = (Houder.inProvincie 0).aantal p none := by simp [Houder.aantal]

/-- Art. 222a lid 5: het deel van provincie `i` in wat lid 3 en 4 opbrengen: naar evenredigheid van haar aandeel in de totale opbrengst, naar beneden afgerond. -/
@[artikel "222a" 5]
def art222a_lid5_deel (teVerdelen : Nat) (opbrengsten : List Nat) (i : Nat) : Nat := teVerdelen * opbrengsten.getD i 0 / opbrengsten.sum

/-- Een grote provincie krijgt meer van de naheffingen, ook als de boosdoener in een kleine woonde. -/
theorem art222a_lid5_evenredig : art222a_lid5_deel 1000 [600, 300, 100] 0 = 600 ∧ art222a_lid5_deel 1000 [600, 300, 100] 2 = 100 := by decide

/-! ## Art. 232g: het Rijk heft en int -/

/-- Art. 232g lid 1 en 2 en 227a lid 1: wie de belasting heft en invordert: opcenten de rijksbelastingdienst, als motorrijtuigenbelasting; de andere de provincie zelf. -/
@[artikel "232g" 1, artikel "232g" 2, artikel "227a" 1]
def ProvincialeBelasting.doorRijksbelastingdienst : ProvincialeBelasting → Bool
  | .opcenten => true
  | .precario | .rechten => false

/-- Art. 232g lid 3 en 4: wat de provincie van de opcenten overhoudt: de opbrengst min de kosten van het Rijk. -/
@[artikel "232g" 3, artikel "232g" 4]
def art232g_uitkering (opbrengst kostenRijk : Nat) : Nat := opbrengst - kostenRijk

/-- **De belangrijkste belasting van de provincie int zij niet zelf**, en voor het innen betaalt zij het Rijk. -/
theorem art232g_opcenten (o k : Nat) : ProvincialeBelasting.alle.filter (·.doorRijksbelastingdienst) = [.opcenten] ∧ art232g_uitkering o k ≤ o ∧ art232g_uitkering o 0 = o := ⟨by decide, Nat.sub_le _ _, rfl⟩

end Wetgeving.Provinciewet
