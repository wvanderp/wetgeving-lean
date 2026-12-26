import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid

/-!
# Wetboek van Strafrecht, titel XIV zoals hij gold tot 1 juli 2024: misdrijven tegen de zeden

Bron: BWBR0001854, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-01-01>

Dit is **vervallen recht**. Het geldt nog voor feiten van vóór 1 juli 2024: zonder oude strafbepaling is er geen straf (art. 1 lid 1), en bij
verandering van wetgeving geldt de gunstigste bepaling (art. 1 lid 2). De Wet seksuele misdrijven (Stb. 2024, 59) heeft geen eigen overgangsrecht,
dus alleen art. 1 beslist. De nieuwe tekst staat in `Zeden.lean`. De definities hebben geen
artikellabel, want onder veel van deze nummers staat nu iets anders. De verhogingen van het oude art. 248 (een derde, of vijftien en achttien
jaar bij letsel en dood) zijn niet bewaard; geen stelling hieronder zegt daar iets over.
-/

namespace Wetgeving.WetboekVanStrafrecht.Tot2024

/-! ## De strafbepalingen -/

/-- Vervallen art. 139h lid 1 en 2 (titel V): een seksueel beeld van iemand maken of hebben, en openbaar maken. -/
def beeldmisbruik (lid : Nat) : Strafbepaling := strafbaar sr!"139h" lid (gevangenisOfBoete (jaar lid) .vierde)
/-- Oud, vervallen art. 239: schennis van de eerbaarheid. -/
def schennis : Strafbepaling := strafbaar sr!"239" 0 (gevangenisOfBoete (maand 3) .tweede)
/-- Oud, vervallen art. 240: een aanstotelijke afbeelding tonen of ongevraagd toezenden. -/
def aanstotelijkBeeld : Strafbepaling := strafbaar sr!"240" 0 (gevangenisOfBoete (maand 2) .derde)
/-- Vervallen art. 240a: een schadelijke afbeelding aan iemand onder de zestien tonen. -/
def schadelijkBeeld : Strafbepaling := strafbaar sr!"240a" 0 (gevangenisOfBoete (jaar 1) .vierde)
/-- Vervallen art. 240b lid 1: afbeeldingen van seksueel misbruik van iemand onder de achttien. -/
def kinderpornografie : Strafbepaling := strafbaar sr!"240b" 1 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Vervallen art. 240b lid 2: daarvan een beroep of gewoonte maken. -/
def kinderpornografieGewoonte : Strafbepaling := strafbaar sr!"240b" 2 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Vervallen art. 240c: middelen of kennis voor kindermisbruik verschaffen of verwerven. -/
def voorbereidenMisbruik : Strafbepaling := strafbaar sr!"240c" 0 (gevangenisOfBoete (jaar 4) .vijfde)
/-- Oud, vervallen art. 242: verkrachting: door geweld, een feitelijkheid of bedreiging gedwongen binnendringen. -/
def verkrachting : Strafbepaling := strafbaar sr!"242" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Oud, vervallen art. 243: binnendringen bij een wilsonbekwame of weerloze. -/
def binnendringenWeerloze : Strafbepaling := strafbaar sr!"243" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Oud, vervallen art. 244: binnendringen bij iemand onder de twaalf. -/
def binnendringenOnder12 : Strafbepaling := strafbaar sr!"244" 0 (gevangenisOfBoete (jaar 12) .vijfde)
/-- Oud, vervallen art. 245: binnendringen bij iemand van twaalf tot zestien, buiten echt. -/
def binnendringenOnder16 : Strafbepaling := strafbaar sr!"245" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Oud, vervallen art. 246: feitelijke aanranding van de eerbaarheid. -/
def aanranding : Strafbepaling := strafbaar sr!"246" 0 (gevangenisOfBoete (jaar 8) .vijfde)
/-- Oud, vervallen art. 247: ontucht met een weerloze of met iemand onder de zestien buiten echt. -/
def ontucht : Strafbepaling := strafbaar sr!"247" 0 (gevangenisOfBoete (jaar 6) .vierde)
/-- Vervallen art. 248a: een minderjarige door giften, overwicht of misleiding tot ontucht bewegen. -/
def verleiding : Strafbepaling := strafbaar sr!"248a" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Vervallen art. 248b: ontucht met een zestien- of zeventienjarige tegen betaling. -/
def jeugdprostitutie : Strafbepaling := strafbaar sr!"248b" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Vervallen art. 248c: aanwezig zijn bij ontucht van een minderjarige of de vertoning daarvan. -/
def aanwezigBijOntucht : Strafbepaling := strafbaar sr!"248c" 0 (gevangenisOfBoete (jaar 4) .vierde)
/-- Vervallen art. 248d: iemand onder de zestien getuige laten zijn van seksuele handelingen. -/
def getuigeLatenZijn : Strafbepaling := strafbaar sr!"248d" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Vervallen art. 248e: online een ontmoeting met iemand onder de zestien voorstellen. -/
def grooming : Strafbepaling := strafbaar sr!"248e" 0 (gevangenisOfBoete (jaar 2) .vierde)
/-- Vervallen art. 248f: ontucht van een minderjarige met een derde door dwang teweegbrengen. -/
def gedwongenMetDerde : Strafbepaling := strafbaar sr!"248f" 0 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Oud, vervallen art. 249: ontucht met een afhankelijke minderjarige (lid 1), of in ambt, instelling of zorg (lid 2). -/
def misbruikAfhankelijke (lid : Nat) : Strafbepaling := strafbaar sr!"249" lid (gevangenisOfBoete (jaar 6) .vierde)
/-- Oud, vervallen art. 252: iemand dronken maken; lid 2 met zwaar letsel, lid 3 met de dood als gevolg. -/
def dronkenMaken (gevolg : Letselgevolg) : Strafbepaling :=
  match gevolg with
  | .dood => strafbaar sr!"252" 3 (gevangenisOfBoete (jaar 9) .vijfde)
  | .zwaarLetsel => strafbaar sr!"252" 2 (gevangenisOfBoete (jaar 6) .vierde)
  | _ => strafbaar sr!"252" 1 (gevangenisOfBoete (maand 9) .derde)
/-- Oud, vervallen art. 253: een kind onder de twaalf afstaan voor bedelarij of gevaarlijk werk. -/
def kindVoorBedelarij : Strafbepaling := strafbaar sr!"253" 0 (gevangenisOfBoete (jaar 3) .vierde)
/-- Oud, vervallen art. 254: ontuchtige handelingen met een dier. -/
def ontuchtMetDier : Strafbepaling := strafbaar sr!"254" 0 (gevangenisOfBoete (jaar 1 + maand 6) .vierde)
/-- Oud, vervallen art. 254a: een afbeelding daarvan (lid 1), en als beroep of gewoonte (lid 2). -/
def dierenbeeld (lid : Nat) : Strafbepaling :=
  strafbaar sr!"254a" lid (if lid == 1 then gevangenisOfBoete (maand 6) .derde else gevangenisOfBoete (jaar 1) .vierde)

/-! ## Verkrachting, aanranding en ontucht, oud en nieuw -/

/-- De bestanddelen van de oude art. 242–247. -/
structure Zedenfeit where
  /-- De handelingen bestaan mede uit seksueel binnendringen. -/
  binnendringen : Bool
  ontuchtig : Bool := true
  /-- Dwang door geweld, een andere feitelijkheid of bedreiging daarmee. -/
  dwang : Bool := false
  /-- De dader weet dat de ander bewusteloos of onmachtig is, of door een stoornis of handicap zijn wil niet kan bepalen of uiten. -/
  weetVanOnmacht : Bool := false
  leeftijd : Nat
  /-- Met elkaar gehuwd. Alleen de oude art. 245 en 247 noemden "buiten echt". -/
  gehuwd : Bool := false
  deriving DecidableEq, Repr

/-- De oude art. 242–247: alle vervulde bepalingen, van zwaar naar licht. -/
def Zedenfeit.ladder (f : Zedenfeit) : List (Bool × Strafbepaling) :=
  [(f.binnendringen && f.dwang, verkrachting), (f.binnendringen && decide (f.leeftijd < 12), binnendringenOnder12),
   (f.binnendringen && f.weetVanOnmacht, binnendringenWeerloze),
   (f.binnendringen && f.ontuchtig && decide (12 ≤ f.leeftijd) && decide (f.leeftijd < 16) && !f.gehuwd, binnendringenOnder16),
   (f.ontuchtig && f.dwang, aanranding),
   (f.ontuchtig && (f.weetVanOnmacht || (decide (f.leeftijd < 16) && !f.gehuwd)), ontucht)]

/-- De zwaarste vervulde oude bepaling. -/
def Zedenfeit.toepasselijk (f : Zedenfeit) : Option Strafbepaling := hoogsteTrede f.ladder

/-- Hetzelfde feit in de woorden van de wet van nu. Wie dwingt, weet dat de ander niet wil. -/
def Zedenfeit.nu (f : Zedenfeit) (gelijkwaardigeLeeftijdsgenoten : Bool := false) : SeksueelFeit where
  verrichting := if f.ontuchtig || f.binnendringen then .zelf else .geen
  binnendringen := f.binnendringen
  leeftijd := f.leeftijd
  wilOntbreekt := f.dwang
  bewusteloosOfOnmachtig := f.weetVanOnmacht
  weet := f.dwang || f.weetVanOnmacht
  dwang := f.dwang
  gelijkwaardigeLeeftijdsgenoten := gelijkwaardigeLeeftijdsgenoten

/-- Het strafmaximum van een feit; 0 als het niet strafbaar is. -/
def maximum (b : Option Strafbepaling) : Nat := (b.map (·.gevangenis)).getD 0

/-- **De nieuwe wet is voor geen enkel oud zedenfeit milder, op één uitzondering na.** Wat onder de oude art. 242 tot en met 247 viel, wordt nu ten
minste even zwaar bedreigd, tenzij het om gelijkwaardige leeftijdsgenoten gaat. -/
theorem zeden_nooitMilder (f : Zedenfeit) : maximum f.toepasselijk ≤ maximum (f.nu).toepasselijk := by
  obtain ⟨b, o, d, w, l, g⟩ := f
  simp only [maximum, Zedenfeit.toepasselijk, Zedenfeit.ladder, Zedenfeit.nu, SeksueelFeit.toepasselijk, SeksueelFeit.ladder, hoogsteTrede,
    SeksueelFeit.zonderWil, SeksueelFeit.vrijgesteld, art244_wilOntbreekt, Jeugdomstandigheden.eenVan]
  by_cases h12 : l < 12
  · have h16 : l < 16 := by omega
    have h12' : ¬ 12 ≤ l := by omega
    have h16' : ¬ 16 ≤ l := by omega
    have h18 : l < 18 := by omega
    simp only [h12, h16, h18, h12', h16', decide_true, decide_false]
    cases b <;> cases o <;> cases d <;> cases w <;> cases g <;> exact Nat.le_of_ble_eq_true rfl
  · have h12' : 12 ≤ l := by omega
    by_cases h16 : l < 16
    · have h16' : ¬ 16 ≤ l := by omega
      have h18 : l < 18 := by omega
      simp only [h12, h16, h18, h12', h16', decide_true, decide_false]
      cases b <;> cases o <;> cases d <;> cases w <;> cases g <;> exact Nat.le_of_ble_eq_true rfl
    · simp only [h12, h16, h12', decide_true, decide_false, Bool.and_false, Bool.or_false]
      cases b <;> cases o <;> cases d <;> cases w <;> cases g <;> exact Nat.le_of_ble_eq_true rfl

/-- **Voor een feit van vóór 1 juli 2024 blijft dus het oude strafmaximum gelden**, ook als de rechter pas jaren later oordeelt (art. 1 lid 2). -/
theorem zeden_overgang (f : Zedenfeit) (gewijzigd : Bool) :
    art1_lid2_toepasselijk id (maximum f.toepasselijk) (maximum (f.nu).toepasselijk) gewijzigd = maximum f.toepasselijk := by
  simp [art1_lid2_toepasselijk, Nat.not_lt.2 (zeden_nooitMilder f)]

/-- **Twee vijftienjarigen die in 2023 seks hadden, gaan nu wel vrijuit.** Het oude art. 245 kende geen uitzondering voor leeftijdsgenoten; de
nieuwe is gunstiger en geldt daarom ook voor toen. -/
theorem leeftijdsgenoten_overgang :
    let f : Zedenfeit := { binnendringen := true, leeftijd := 15 }
    f.toepasselijk = some binnendringenOnder16 ∧
    art1_lid2_toepasselijk id (maximum f.toepasselijk) (maximum (f.nu true).toepasselijk) true = 0 := by decide

/-- **Seks met een echtgenoot van vijftien was niet strafbaar en is dat nu wel.** "Buiten echt" is geschrapt. Voor een feit van vóór 1 juli 2024 helpt
de nieuwe bepaling de officier niet: er was toen geen strafbepaling (art. 1 lid 1). -/
theorem kindhuwelijk : let f : Zedenfeit := { binnendringen := true, leeftijd := 15, gehuwd := true }
    f.toepasselijk = none ∧ (f.nu).toepasselijk = some art248_lid1 := by decide

/-! ## De andere misdrijven -/

/-- Waar de inhoud van een vervallen of vernummerd misdrijf nu staat: oud, nieuw. Het nieuwe artikel is soms ruimer. -/
def verhuisd : List (Strafbepaling × Strafbepaling) :=
  [(beeldmisbruik 1, art254ba_lid1), (beeldmisbruik 2, art254ba_lid2), (schennis, art254b), (aanstotelijkBeeld, art151d),
   (schadelijkBeeld, art151e), (kinderpornografie, art252), (kinderpornografieGewoonte, ({ beroepOfGewoonte := true } : Zedenverzwaring).toepassen art252),
   (voorbereidenMisbruik, art250a), (verleiding, art245_lid1), (jeugdprostitutie, art245_lid1), (aanwezigBijOntucht, art253),
   (getuigeLatenZijn, art251_lid1), (grooming, art251_lid1), (misbruikAfhankelijke 1, art245_lid1), (misbruikAfhankelijke 2, art241_lid1),
   (dronkenMaken .geen, art151f_lid1), (dronkenMaken .zwaarLetsel, art151f_lid2), (dronkenMaken .dood, art151f_lid3),
   (ontuchtMetDier, art254d), (dierenbeeld 1, art254c_lid1), (dierenbeeld 2, art254c_lid2)]

/-- Bij geen van de verhuisde misdrijven daalde de celstraf. -/
theorem verhuisd_nooitLager : verhuisd.all (fun (oud, nieuw) => decide (oud.gevangenis ≤ nieuw.gevangenis)) = true := by decide

/-- **Alleen verhuisd, niet verzwaard**: beeldmisbruik, aanstotelijke en schadelijke beelden, voorbereiding, getuige laten zijn, grooming, misbruik van
afhankelijken, dronken maken en de misdrijven met dieren. Verzwaard zijn schennis, kindermisbruikbeelden, verleiding en jeugdprostitutie, en
aanwezig zijn bij misbruik. -/
theorem verhuisd_gelijk : ((verhuisd.filter fun (oud, nieuw) => oud.straf != nieuw.straf).map fun (oud, _) => oud.plaats.artikel).eraseDups =
    [sr!"239", sr!"240b", sr!"248a", sr!"248b", sr!"248c"] := by decide

/-- **Een zeventienjarige met dwang aan een ander aanbieden is lichter geworden.** Het oude art. 248f gaf tien jaar. Nu is het gekwalificeerde
aanranding van een zestien- of zeventienjarige, met acht jaar (binnendringen: twaalf). Voor een feit van vóór 1 juli 2024 geldt dan het lagere nieuwe
maximum, tenzij het ook mensenhandel is (art. 273f). -/
theorem gedwongenMetDerde_lichter :
    let f : SeksueelFeit := { verrichting := .laatVerrichtenMetDerde, leeftijd := 17, dwang := true, jeugd := { tegenBetaling := true } }
    f.toepasselijk = some art245_lid2 ∧ ({ f with binnendringen := true } : SeksueelFeit).toepasselijk = some art246_lid2 ∧
    art1_lid2_toepasselijk id gedwongenMetDerde.gevangenis art245_lid2.gevangenis true = jaar 8 := by decide

/-- **Een kind laten bedelen heeft geen eigen artikel meer.** Onder nummer 253 staat nu iets heel anders. Bedelarij is een vorm van uitbuiting
(art. 273f lid 2); daar is wel een oogmerk van uitbuiting voor nodig, maar de straf is vijf keer zo hoog. -/
theorem kindVoorBedelarij_nu :
    (({ feit := .werven true, leeftijd := 11 } : Mensenhandel).toepasselijk.map (·.gevangenis)) = some (5 * kindVoorBedelarij.gevangenis) ∧
    Uitbuiting.gedwongenArbeid.geldt = true := by decide

end Wetgeving.WetboekVanStrafrecht.Tot2024
