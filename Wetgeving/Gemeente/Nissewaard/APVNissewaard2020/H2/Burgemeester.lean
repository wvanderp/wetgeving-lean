import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Ordeovertredingen
import Wetgeving.Gemeente.Nissewaard.AanpakWoonoverlastNissewaard.H01.Gedragsaanwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Herstelsancties
import Wetgeving.Gemeente.Nissewaard.CameratoezichtNissewaard.H01.Aanwijzing
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Gemeente.Nissewaard.VeiligheidsrisicogebiedenNissewaard.H01.Aanwijzing

/-!
# Hoofdstuk 2, afdeling 12 — Bijzondere bevoegdheden van de burgemeester (2:75–2:79)

De grenzen van deze bevoegdheden staan in art. 151b, 151c, 151d, 154a en 177 van de Gemeentewet. De
gebieden, de machtiging van de politie en het beleid komen uit de besluiten van de burgemeester van
Nissewaard.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving

/-! ## 2:75 Bestuurlijke ophouding -/

/-- APV 2:75: de groep leeft een voorschrift uit de lijst groepsgewijs niet na: er zijn ten minste twee
personen en ieder van hen overtreedt datzelfde voorschrift. `alsGroep`: zij doen dat samen (open norm). -/
@[artikel "2:75"]
def art2_75_groepsgewijs (v : Art2_75_Voorschrift) (groep : List Ordeovertreding) (alsGroep : Bool) :
    Bool :=
  alsGroep && decide (2 ≤ groep.length) &&
    groep.all fun o => o.voorschrift == some v && decide o.begaan

/-- APV 2:75: de burgemeester laat een groep die hij heeft aangewezen, tijdelijk ophouden op een plaats die
hij heeft aangewezen, "overeenkomstig artikel 154a van de Gemeentewet". Dat de raad de bevoegdheid heeft
verleend en het voorschrift heeft aangewezen, volgt uit 2:75; of de groep het niet naleeft, uit de APV. -/
@[artikel "2:75"]
def art2_75_kanOphouden (v : Art2_75_Voorschrift) (groep : List Ordeovertreding) (alsGroep : Bool)
    (o : Gemeentewet.Art154a_Ophouding) (groepEnPlaatsAangewezen : Bool) : Bool :=
  { o with
    verleendBijVerordening := true
    voorschriftAangewezen := true
    groepsgewijsNietNageleefd := art2_75_groepsgewijs v groep alsGroep }.rechtmatig &&
    groepEnPlaatsAangewezen

/-- "Tijdelijk" is ten hoogste twaalf uur (art. 154a lid 7 Gemeentewet). -/
theorem art2_75_hoogstensTwaalfUur (v : Art2_75_Voorschrift) (g : List Ordeovertreding) (s : Bool)
    (o : Gemeentewet.Art154a_Ophouding) (a : Bool) (h : art2_75_kanOphouden v g s o a = true) :
    o.duurMinuten ≤ 12 * 60 := by
  simp only [art2_75_kanOphouden, Bool.and_eq_true] at h
  exact Gemeentewet.art154a_lid7_hoogstensTwaalfUur
    { o with
      verleendBijVerordening := true
      voorschriftAangewezen := true
      groepsgewijsNietNageleefd := art2_75_groepsgewijs v g s } h.1

/-- Een ophouding van zes uur die aan de eisen van art. 154a voldoet, voor voorbeelden. -/
def voorbeeldOphouding : Gemeentewet.Art154a_Ophouding where
  verleendBijVerordening := false
  voorschriftAangewezen := false
  groepsgewijsNietNageleefd := false
  noodzakelijkEnSubsidiair := true
  opSchrift := true
  vermeldtVoorschrift := true
  gelegenheidTotNaleving := true
  duurMinuten := 6 * 60

/-- **Bevinding.** Wegens het afsteken van vuurwerk kan de burgemeester geen groep meer laten ophouden, al noemt
2:75 daarvoor nog 2:73. -/
theorem art2_75_nietVoorVuurwerk (g : List Ordeovertreding) (s : Bool) (o : Gemeentewet.Art154a_Ophouding)
    (a : Bool) : art2_75_kanOphouden .art2_73 g s o a = false := by
  have h : art2_75_groepsgewijs .art2_73 g s = false := by
    cases g with
    | nil => simp [art2_75_groepsgewijs]
    | cons x xs => simp [art2_75_groepsgewijs, (art2_73_leeg x).1]
  simp [art2_75_kanOphouden, h, Gemeentewet.Art154a_Ophouding.rechtmatig]

/-- Een groep die samenschoolt of vecht (2:1) kan worden opgehouden. Drugshandel (2:74) staat niet in de lijst. Langer dan twaalf uur kan nooit. -/
example :
    let s : Art2_1_Situatie := { plaats := H1.voorbeeldPlantsoen, samenscholing := true }
    let o := voorbeeldOphouding
    let twee (x : Ordeovertreding) := [x, x]
    art2_75_kanOphouden .art2_1_lid1 (twee (.art2_1_lid1 s)) true o true = true ∧
    art2_75_kanOphouden .art2_1_lid1
      (twee (.art2_1_lid1 { plaats := H1.voorbeeldPlantsoen, vechten := true })) true o true = true ∧
    art2_75_kanOphouden .art2_1_lid1 [.art2_1_lid1 s] true o true = false ∧
    art2_75_kanOphouden .art2_1_lid1 (twee (.art2_1_lid1 s)) true { o with duurMinuten := 721 } true
      = false ∧
    (Ordeovertreding.art2_74 ⟨H1.voorbeeldPlantsoen, voorbeeldHennep, true⟩).voorschrift = none := by
  decide +kernel

/-! ## 2:76 Veiligheidsrisicogebieden -/

/-- APV 2:76: de burgemeester mag het gebied aanwijzen "overeenkomstig artikel 151b van de Gemeentewet",
bij verstoring van de openbare orde door wapens of ernstige vrees daarvoor. De verordening die art. 151b
lid 1 eist, is 2:76 zelf. -/
@[artikel "2:76"]
def art2_76_kanAanwijzen (a : Gemeentewet.Art151b_Aanwijzing) : Bool :=
  { a with verleendBijVerordening := true }.rechtmatig && (a.verstoringDoorWapens || a.ernstigeVrees)

/-- **Bevinding.** 2:76 voegt aan art. 151b alleen de vereiste verordening toe: de grond die het artikel
herhaalt, staat al in lid 1 van de wet. -/
theorem art2_76_volgt_151b (a : Gemeentewet.Art151b_Aanwijzing) (h : a.verleendBijVerordening = true) :
    art2_76_kanAanwijzen a = a.rechtmatig := by
  have e : { a with verleendBijVerordening := true } = a := by cases a; cases h; rfl
  rw [art2_76_kanAanwijzen, e]
  cases hv : a.verstoringDoorWapens <;> cases he : a.ernstigeVrees <;>
    simp [Gemeentewet.Art151b_Aanwijzing.rechtmatig, Gemeentewet.Art151b_Aanwijzing.grond, hv, he]

/-- APV 2:76: de plek, die in de gebieden `plek` ligt, is op dag `d` een aangewezen veiligheidsrisicogebied. Ook de voor
het publiek openstaande gebouwen in het gebied met hun erven tellen mee. -/
@[artikel "2:76"]
def art2_76_veiligheidsrisicogebied (plek : List VeiligheidsrisicogebiedenNissewaard.Gebied) (d : Dag) :
    Bool :=
  VeiligheidsrisicogebiedenNissewaard.art1_aangewezen plek d

/-- De officier van justitie mag er de bevoegdheden van art. 50–52 van de Wet wapens en munitie toepassen
(art. 151b lid 1 Gemeentewet), als duur en gebied niet ruimer zijn dan strikt noodzakelijk. -/
@[artikel "2:76"]
def art2_76_officierBevoegd (plek : List VeiligheidsrisicogebiedenNissewaard.Gebied) (d : Dag)
    (striktNoodzakelijk : Bool) : Bool :=
  VeiligheidsrisicogebiedenNissewaard.besluiten.any fun a =>
    let b := VeiligheidsrisicogebiedenNissewaard.besluit151b a striktNoodzakelijk
    plek.any a.gebieden.contains && art2_76_kanAanwijzen b && b.officierBevoegdOp d

/-- **Preventief fouilleren nu.** Op de peildatum kan het in het centrum en in de nieuwe gebieden B en C, als dat strikt noodzakelijk is.
Buiten die gebieden, ook bij winkelcentrum Waterland (het oude gebied D), kan het niet. -/
theorem art2_76_peildatum (n : Bool) :
    art2_76_officierBevoegd [.a] peildatum.nr n = n ∧ art2_76_officierBevoegd [.b2026] peildatum.nr n = n ∧
    art2_76_officierBevoegd [.c2026] peildatum.nr n = n ∧ art2_76_officierBevoegd [.d] peildatum.nr n = false ∧
    art2_76_officierBevoegd [] peildatum.nr n = false := by
  cases n <;> decide +kernel

/-- **Bevinding.** Van 16 maart tot en met 27 juli 2026 was geen enkel bevel tot preventief fouilleren in Nissewaard geldig op grond van
2:76: het oude besluit was afgelopen en het nieuwe nog niet bekendgemaakt. -/
theorem art2_76_gat2026 (d : Dag) (h1 : (⟨2026, 3, 16⟩ : Datum).nr ≤ d) (h2 : d ≤ (⟨2026, 7, 27⟩ : Datum).nr)
    (n g : Bool) (bevel : WetWapensEnMunitie.Bevel) :
    ∀ a ∈ VeiligheidsrisicogebiedenNissewaard.besluiten,
      (VeiligheidsrisicogebiedenNissewaard.besluit151b a n).bevelGeldigOp bevel d g = false := by
  have hv : VeiligheidsrisicogebiedenNissewaard.besluiten.all (fun a =>
      let b := VeiligheidsrisicogebiedenNissewaard.besluit151b a n
      decide (b.tot ≤ (⟨2026, 3, 16⟩ : Datum).nr) || decide ((⟨2026, 7, 27⟩ : Datum).nr < b.van)) = true := by
    cases n <;> decide +kernel
  intro a ha
  have h := List.all_eq_true.1 hv a ha
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  refine Gemeentewet.art151b_lid1_geenBevelBuitenGebied _ _ _ _ ?_
  have : (VeiligheidsrisicogebiedenNissewaard.besluit151b a n).officierBevoegdOp d = false := by
    unfold Gemeentewet.Art151b_Aanwijzing.officierBevoegdOp
    rcases h with h | h
    · simp [Nat.not_lt.2 (Nat.le_trans h h1)]
    · simp [Nat.not_le.2 (Nat.lt_of_le_of_lt h2 h)]
  rw [this, Bool.false_and]

/-- Op 9 februari 2024 kon er in de vier oude gebieden preventief worden gefouilleerd, daarbuiten niet. -/
theorem art2_76_alleenAangewezenGebied :
    art2_76_veiligheidsrisicogebied [.d] voorbeelddag.nr = true ∧
    art2_76_veiligheidsrisicogebied [] voorbeelddag.nr = false ∧
    art2_76_officierBevoegd [.d] voorbeelddag.nr true = true ∧
    art2_76_officierBevoegd [.d] voorbeelddag.nr false = false := by
  decide +kernel

/-! ## 2:77 Cameratoezicht op openbare plaatsen -/

/-- Art. 151c lid 1 Gemeentewet laat camera's op andere plaatsen dan openbare plaatsen alleen toe als die
"bij verordening" zijn aangewezen. APV 2:77 lid 2 noemt "andere voor een ieder toegankelijke plaatsen",
zonder plaatsen te noemen. -/
@[artikel "2:77"]
inductive Art2_77_Lezing where
  /-- Lid 2 wijst al die plaatsen aan. -/
  | algemeneAanwijzing
  /-- Lid 2 noemt geen plaats en wijst dus niets aan. -/
  | geenAanwijzing
  deriving DecidableEq, Repr

/-- Een plaats binnen het cameragebied. -/
@[artikel "2:77"]
structure Art2_77_Plaats where
  plaats : H1.Plaats
  /-- Lid 2: voor een ieder toegankelijk. -/
  voorIederToegankelijk : Bool := true
  deriving DecidableEq, Repr

/-- De plaats in de termen van art. 151c Gemeentewet. -/
def Art2_77_Plaats.gemeentewet (l : Art2_77_Lezing) (p : Art2_77_Plaats) : Gemeentewet.Art151c_Plaats :=
  Gemeentewet.art151c_plaats p.plaats.openVoorPubliek p.plaats.grondwet p.voorIederToegankelijk
    (l == .algemeneAanwijzing)

/-- APV 2:77: de burgemeester mag voor een bepaalde duur camera's laten plaatsen "overeenkomstig artikel
151c van de Gemeentewet". De verordening die lid 1 van dat artikel eist, is 2:77 zelf. -/
@[artikel "2:77"]
def art2_77_kanPlaatsen (l : Art2_77_Lezing) (b : Gemeentewet.Art151c_Besluit)
    (plaatsen : List Art2_77_Plaats) : Bool :=
  { b with verleendBijVerordening := true, gebied := plaatsen.map (Art2_77_Plaats.gemeentewet l) }.rechtmatig

/-- APV 2:77: het gebied is op dag `d` aangewezen in het besluit van de burgemeester. -/
@[artikel "2:77"]
def art2_77_cameragebied (g : Option CameratoezichtNissewaard.Gebied) (d : Dag) : Bool :=
  g.any (CameratoezichtNissewaard.art1_aangewezen · (Kalender.datumVan d))

/-- **Bevinding.** Voor een openbare plaats maakt de lezing niet uit. In een voor ieder toegankelijk gebouw
mogen de camera's alleen als lid 2 een aanwijzing is. Dat raakt het besluit voor 2026–2028, dat het metro- en
busstation Spijkenisse Centrum noemt. -/
theorem art2_77_station :
    let b := CameratoezichtNissewaard.besluit151c CameratoezichtNissewaard.art1_besluit2026 true true
    let plein : Art2_77_Plaats := { plaats := H1.voorbeeldPlantsoen }
    let station : Art2_77_Plaats := { plaats := { openVoorPubliek := true, grondwet := { gebouw := true } } }
    art2_77_kanPlaatsen .geenAanwijzing b [plein] = true ∧
    art2_77_kanPlaatsen .geenAanwijzing b [plein, station] = false ∧
    art2_77_kanPlaatsen .algemeneAanwijzing b [plein, station] = true ∧
    art2_77_kanPlaatsen .geenAanwijzing { b with noodzakelijk := false } [plein] = false := by
  decide +kernel

/-- **Cameratoezicht nu.** Op de peildatum hangen er op grond van 2:77 camera's in alle vier de gebieden, elders niet. Zonder nieuw
besluit stopt dat op 1 januari 2029. -/
theorem art2_77_peildatum (g : Option CameratoezichtNissewaard.Gebied) :
    art2_77_cameragebied g peildatum.nr = g.isSome ∧
      art2_77_cameragebied g (⟨2029, 1, 1⟩ : Datum).nr = false := by
  cases g with
  | none => decide +kernel
  | some g => cases g <;> decide +kernel

/-- Op 9 februari 2024 is het metrostation Heemraadlaan een cameragebied; op 7 juni 2023 nog niet. -/
example :
    art2_77_cameragebied (some .metrostationHeemraadlaan) voorbeelddag.nr = true ∧
    art2_77_cameragebied (some .metrostationHeemraadlaan) (⟨2023, 6, 7⟩ : Datum).nr = false ∧
    art2_77_cameragebied none voorbeelddag.nr = false := by
  decide +kernel

/-! ## 2:78 Gebiedsontzeggingen -/

/-- APV 2:78 lid 1: wat de persoon heeft gedaan. -/
@[artikel "2:78" 1]
inductive Art2_78_Aanleiding where
  /-- Een overtreding van de APV die in de lijsten van 2:75 of bijlage 2 van de machtiging staat. Art. 6:1
  stelt daar straf op, of zij verstoort de openbare orde. -/
  | apv (o : Ordeovertreding)
  /-- Een ander strafbaar feit, volgens welke wet ook (een feit van de zaak). -/
  | anderStrafbaarFeit
  /-- Een andere handeling die de openbare orde verstoort (open norm). -/
  | ordeverstoring

/-- De gedraging telt mee. -/
def Art2_78_Aanleiding.telt : Art2_78_Aanleiding → Bool
  | .apv o => decide o.begaan
  | .anderStrafbaarFeit | .ordeverstoring => true

/-- De belangen van 2:78 lid 1. -/
@[artikel "2:78"]
inductive Art2_78_Belang where
  | openbareOrde | overlast | woonEnLeefklimaat | veiligheid | gezondheid | zedelijkheid
  deriving DecidableEq, Repr

/-- Een bevel van 2:78: gegeven op grond van lid 1 of lid 2. -/
@[artikel "2:78"]
structure Art2_78_Bevel where
  gegeven : Moment
  krachtensLid2 : Bool
  /-- De duur in minuten. -/
  duur : Nat

/-- APV 2:78 lid 1: de maximumduur, 72 uur. -/
@[artikel "2:78" 1]
def art2_78_lid1_maximum : Nat := 72 * 60

/-- APV 2:78 lid 2: de maximumduur, zes weken. -/
@[artikel "2:78" 2]
def art2_78_lid2_maximum : Nat := weken 6 * 1440

/-- APV 2:78 lid 3: het feit vindt plaats binnen zes maanden na het geven van een eerder bevel. -/
@[artikel "2:78" 3]
def art2_78_lid3_binnenZesMaanden (eerder : Art2_78_Bevel) (feit : Moment) : Bool :=
  decide (eerder.gegeven.tijdstip < feit.tijdstip) &&
    decide (feit.dag ≤ Kalender.maandenLater eerder.gegeven.dag 6)

/-- APV 2:78 leden 1–4: de burgemeester mag het bevel geven. `eerdere`: alle eerdere bevelen aan deze
persoon. `feit`: wanneer de gedraging plaatsvond. `persoonlijkeOmstandigheden`: lid 4, als de burgemeester
een beperking noodzakelijk oordeelt, of hij die heeft aangebracht. -/
@[artikel "2:78"]
def art2_78_kanBevelen (belangen : List Art2_78_Belang) (a : Art2_78_Aanleiding) (feit : Moment)
    (eerdere : List Art2_78_Bevel) (b : Art2_78_Bevel)
    (persoonlijkeOmstandigheden : Option Bool := none) : Bool :=
  !belangen.isEmpty && a.telt && persoonlijkeOmstandigheden.getD true &&
    if b.krachtensLid2 then
      eerdere.any (!·.krachtensLid2) && eerdere.any (art2_78_lid3_binnenZesMaanden · feit) &&
        decide (b.duur ≤ art2_78_lid2_maximum)
    else decide (b.duur ≤ art2_78_lid1_maximum)

/-- Zonder eerder bevel van lid 1 kan geen bevel van zes weken worden gegeven. -/
theorem art2_78_lid2_eerderBevel (bs : List Art2_78_Belang) (a : Art2_78_Aanleiding) (f : Moment)
    (b : Art2_78_Bevel) (h : b.krachtensLid2 = true) (p : Option Bool) :
    art2_78_kanBevelen bs a f [] b p = false := by
  simp [art2_78_kanBevelen, h]

/-- **Het feit waarvoor iemand het eerste bevel kreeg, telt niet nog eens mee voor zes weken**: lid 3 vraagt een feit
ná het geven van het eerdere bevel. -/
theorem art2_78_lid3_pasNaEerderBevel (eerder : Art2_78_Bevel) (feit : Moment)
    (h : feit.tijdstip ≤ eerder.gegeven.tijdstip) : art2_78_lid3_binnenZesMaanden eerder feit = false := by
  simp [art2_78_lid3_binnenZesMaanden, Nat.not_lt.mpr h]

/-- Na wildplassen (4:8) kan een bevel van 72 uur worden gegeven, niet langer. Plassen in een toilet is geen
aanleiding. Bij herhaling binnen zes maanden kan zes weken, daarna niet meer. -/
example :
    let plas (toilet : Bool) := Art2_78_Aanleiding.apv (.art4_8 H1.voorbeeldPlantsoen true toilet)
    let t : Moment := .op voorbeelddag 23 0
    let kort : Art2_78_Bevel := ⟨t, false, 72 * 60⟩
    let lang (m : Moment) : Art2_78_Bevel := ⟨m, true, 42 * 1440⟩
    let t1 : Moment := .op ⟨2024, 8, 9⟩ 23 0
    let t2 : Moment := .op ⟨2024, 8, 10⟩ 23 0
    art2_78_kanBevelen [.overlast] (plas false) t [] kort = true ∧
    art2_78_kanBevelen [.overlast] (plas true) t [] kort = false ∧
    art2_78_kanBevelen [.overlast] (plas false) t [] { kort with duur := 72 * 60 + 1 } = false ∧
    art2_78_kanBevelen [.overlast] (plas false) t [] kort (some false) = false ∧
    art2_78_kanBevelen [.overlast] (plas false) t1 [kort] (lang t1) = true ∧
    art2_78_kanBevelen [.overlast] (plas false) t2 [kort] (lang t2) = false := by
  decide +kernel

/-- APV 2:78 lid 1 met art. 177 Gemeentewet: het besluit van 8 mei 2023 machtigt de teamchef van de politie
om het bevel namens de burgemeester te geven, voor de gedragingen van bijlage 2. `aannemelijkBijTerugkeer`:
het is aannemelijk dat hij zo'n gedraging bij terugkeer begaat (art. 3 van het besluit). -/
@[artikel "2:78" 1]
def art2_78_namensBurgemeester (o : Ordeovertreding) (aannemelijkBijTerugkeer : Bool)
    (b : GebiedsontzeggingNissewaard.Bevel) : Bool :=
  GebiedsontzeggingNissewaard.machtiging_toegestaan b
    (o.bijlage2.isSome && (decide o.begaan || aannemelijkBijTerugkeer))

/-- De machtiging geldt alleen voor lid 1: een bevel namens de burgemeester duurt ten hoogste 72 uur. -/
theorem art2_78_namensBurgemeester_lid1 (o : Ordeovertreding) (a : Bool)
    (b : GebiedsontzeggingNissewaard.Bevel) (h : art2_78_namensBurgemeester o a b = true) :
    b.duur ≤ art2_78_lid1_maximum :=
  GebiedsontzeggingNissewaard.machtiging_hoogstens72uur b _ h

/-- De politie mag zelf optreden na wildplassen op vrijdagavond in het horecagebied. Voor gedrag op het ijs
(2:23) geldt de machtiging niet, en op donderdag ook niet. -/
example :
    let plas := Ordeovertreding.art4_8 H1.voorbeeldPlantsoen true false
    let ijs := Ordeovertreding.art2_23 .letterlijk { gedraging := .baken, oudeVerordeningVoorziet := false }
    let b : GebiedsontzeggingNissewaard.Bevel :=
      { dag := voorbeelddag.nr, minuut := klok 23 0, duur := 24 * 60 }
    art2_78_namensBurgemeester plas false b = true ∧
    art2_78_namensBurgemeester ijs false b = false ∧
    art2_78_namensBurgemeester plas false { b with dag := b.dag - 1 } = false := by
  decide +kernel

/-- APV 2:78 lid 5: op aanvraag tijdelijk ontheffing van een bevel. De ontheffing eindigt voor of met het
bevel, anders is zij niet tijdelijk. -/
@[artikel "2:78" 5]
def art2_78_lid5_kanOntheffen (aangevraagd : Bool) (b : Art2_78_Bevel) (van tot : Moment) : Bool :=
  aangevraagd && decide (b.gegeven.tijdstip ≤ van.tijdstip) && decide (van.tijdstip < tot.tijdstip) &&
    decide (tot.tijdstip ≤ b.gegeven.tijdstip + b.duur)

/-- APV 2:78 lid 6: geen beschikking van rechtswege (paragraaf 4.1.3.3 Awb) op de aanvraag van lid 5. -/
@[artikel "2:78" 6]
def art2_78_lid6_lexSilentioPositivo : Dienstenwet.Regeling := .nietVanToepassing

/-- APV 2:78 leden 1 en 2: wie een bevel heeft, houdt zich tijdens de duur ervan op een openbare plaats in
het aangewezen deel van de gemeente op, zonder ontheffing van lid 5. -/
@[artikel "2:78"]
def art2_78_overtreding (b : Art2_78_Bevel) (plaats : H1.Plaats) (inAangewezenDeel : Bool) (t : Moment)
    (ontheffing : Option (Moment × Moment) := none) : Bool :=
  decide (H1.art1_1_openbarePlaats plaats) && inAangewezenDeel &&
    decide (b.gegeven.tijdstip ≤ t.tijdstip) && decide (t.tijdstip < b.gegeven.tijdstip + b.duur) &&
    !ontheffing.any fun (van, tot) =>
      art2_78_lid5_kanOntheffen true b van tot && decide (van.tijdstip ≤ t.tijdstip) &&
        decide (t.tijdstip < tot.tijdstip)

/-- Met een bevel van 72 uur mag hij zaterdag niet in het gebied komen, dinsdag weer wel, en met ontheffing
voor zaterdagmiddag ook dan. -/
example :
    let b : Art2_78_Bevel := ⟨.op voorbeelddag 23 0, false, 72 * 60⟩
    let p := H1.voorbeeldPlantsoen
    let za : Moment := .op ⟨2024, 2, 10⟩ 14 0
    art2_78_overtreding b p true za = true ∧
    art2_78_overtreding b p false za = false ∧
    art2_78_overtreding b p true (.op ⟨2024, 2, 13⟩ 14 0) = false ∧
    art2_78_overtreding b p true za (some (.op ⟨2024, 2, 10⟩ 12 0, .op ⟨2024, 2, 10⟩ 18 0)) = false := by
  decide +kernel

/-! ## 2:79 Gedragsaanwijzing bij woonoverlast -/

/-- De limitatieve hinderbronnen in APV 2:79 lid 4. -/
@[artikel "2:79"]
inductive Art2_79_Hinderbron where
  | dieren | geluid | geur | intimidatie | vervuiling | verwaarlozing
  deriving DecidableEq, Repr

/-- De feiten van 2:79 lid 1. -/
@[artikel "2:79"]
structure Art2_79_Situatie where
  /-- De gebruiker of verhuurder. -/
  betrokkene : AanpakWoonoverlastNissewaard.Betrokkene
  /-- Waar de gedraging plaatsvindt. -/
  plek : AanpakWoonoverlastNissewaard.Plek
  /-- De hinder is ernstig (open norm). -/
  ernstig : Bool
  herhaaldelijk : Bool
  voorOmwonenden : Bool := true
  /-- Lid 4: de bronnen van de hinder uit de limitatieve lijst. -/
  bronnen : List Art2_79_Hinderbron
  deriving DecidableEq, Repr

/-- APV 2:79 lid 1: de zorgplicht "bedoeld in artikel 151d, eerste lid, van de Gemeentewet" is
geschonden. Wat onder de onmiddellijke nabijheid valt, volgt uit § 3.3 van de beleidsregels. -/
@[artikel "2:79" 1]
def art2_79_lid1_overtreding (s : Art2_79_Situatie) : Bool :=
  Gemeentewet.art151d_lid1_overtreding
    (Gemeentewet.art151d_lid1_gebruikerOfVerhuurder s.betrokkene.bewoontFeitelijk
      s.betrokkene.geeftTegenBetalingInGebruik)
    (AanpakWoonoverlastNissewaard.par3_3_binnenBereik s.plek) s.ernstig s.herhaaldelijk s.voorOmwonenden

/-- APV 2:79 lid 2 legt de last bij de burgemeester, zoals art. 151d lid 2 Gemeentewet. -/
theorem art2_79_lid2_burgemeester :
    Bestuursorgaan.vanGemeentewet Gemeentewet.art151d_lid2_orgaan = .burgemeester := rfl

/-- APV 2:79 lid 3 noemt geen duur en geen andere eisen; art. 151d lid 3 Gemeentewet wel: tien dagen, te
verlengen tot ten hoogste vier weken, alleen aan een meerderjarige en met vermelding van plaats, duur en
feiten. -/
@[artikel "2:79" 3]
def art2_79_lid3_verbodToegestaan (v : Gemeentewet.Art151d_Verbod) : Bool := v.toegestaan

/-- APV 2:79 leden 1–4: de burgemeester kan de last opleggen. De zorgplicht is geschonden, de instrumenten uit
de aanpak woonoverlast hielpen niet (lid 2), de hinder komt uit een bron van lid 4, het kan niet op een
andere geschikte wijze (art. 151d lid 2 Gemeentewet), de last voldoet aan titel 5.3 Awb en een
aanwezigheidsverbod voldoet aan art. 151d lid 3 Gemeentewet. -/
@[artikel "2:79"]
def art2_79_kanLastOpleggen (s : Art2_79_Situatie) (d : AanpakWoonoverlastNissewaard.Dossier)
    (l : Awb.Last) (verbod : Option Gemeentewet.Art151d_Verbod := none) : Bool :=
  let volgtVerordening :=
    AanpakWoonoverlastNissewaard.par3_instrumentenZonderResultaat d && !s.bronnen.isEmpty
  Gemeentewet.art151d_lid2_lastToegestaan (art2_79_lid1_overtreding s) d.geenAnderePassendeWijze
      volgtVerordening &&
    Awb.last_voldoet true { l with overtreding := art2_79_lid1_overtreding s } &&
    verbod.all art2_79_lid3_verbodToegestaan

/-- Een aanwezigheidsverbod duurt nooit langer dan 28 dagen. -/
theorem art2_79_lid3_hoogstens28 (s : Art2_79_Situatie) (d : AanpakWoonoverlastNissewaard.Dossier)
    (l : Awb.Last) (v : Gemeentewet.Art151d_Verbod) (h : art2_79_kanLastOpleggen s d l (some v) = true) :
    v.dagen ≤ 28 := by
  simp only [art2_79_kanLastOpleggen, Bool.and_eq_true, Option.all_some, art2_79_lid3_verbodToegestaan,
    Gemeentewet.Art151d_Verbod.toegestaan] at h
  exact Gemeentewet.art151d_lid3_hoogstens28 _ _ h.2.1.1

/-- APV 2:79 lid 5: er zijn op dag `op` beleidsregels van de burgemeester. -/
@[artikel "2:79" 5]
def art2_79_lid5_nageleefd (op : Datum) : Bool :=
  AanpakWoonoverlastNissewaard.par10_looptijd.geldtOp op

/-- Op 9 februari 2024 is aan lid 5 voldaan; voor 10 april 2018 waren er geen beleidsregels. -/
theorem art2_79_lid5_sindsBeleidsregels : art2_79_lid5_nageleefd voorbeelddag = true ∧ art2_79_lid5_nageleefd ⟨2018, 4, 9⟩ = false := by
  decide

/-- Aanhoudende geluidsoverlast na een waarschuwing: de burgemeester kan een last onder dwangsom opleggen,
of een aanwezigheidsverbod van tien dagen. Zonder eerdere instrumenten, bij een hinderbron buiten de lijst van
lid 4, met een verbod van dertig dagen of met een verbod voor een zeventienjarige kan het niet. -/
example :
    let s : Art2_79_Situatie :=
      { betrokkene := { bewoontFeitelijk := true }, plek := .woonruimte, ernstig := true,
        herhaaldelijk := true, bronnen := [.geluid] }
    let d : AanpakWoonoverlastNissewaard.Dossier := ⟨[.bestuurlijkeWaarschuwing], true, true⟩
    let dw : Awb.Last :=
      { soort := .dwangsom, overtreding := false, herstelmaatregelenOmschreven := true,
        begunstigingstermijn := some 7, dwangsom := some .perOvertreding, bedrag := 500,
        maximum := some 5000 }
    let bd : Awb.Last := { dw with soort := .bestuursdwang }
    let verbod : Gemeentewet.Art151d_Verbod := { opgelegd := voorbeelddag, geboren := ⟨1980, 5, 1⟩ }
    art2_79_kanLastOpleggen s d dw = true ∧
    art2_79_kanLastOpleggen s d bd (some verbod) = true ∧
    art2_79_kanLastOpleggen s d bd (some { verbod with dagen := 30, verlengdWegensErnstigeVrees := true }) = false ∧
    art2_79_kanLastOpleggen s d bd (some { verbod with geboren := ⟨2006, 5, 1⟩ }) = false ∧
    art2_79_kanLastOpleggen s { d with ingezet := [] } dw = false ∧
    art2_79_kanLastOpleggen { s with bronnen := [] } d dw = false ∧
    art2_79_kanLastOpleggen { s with plek := .elders } d dw = false := by
  decide

/-- **Bevinding.** De beleidsregels van 2018 (§ 3.4) richten zich alleen tot een verhuurder van iemand die
niet als ingezetene is ingeschreven. Dat kwam uit de oude tekst van art. 151d lid 1 Gemeentewet. Die eis is
per 1 januari 2021 vervallen, zodat de zorgplicht van 2:79 nu ruimer is dan het beleid. -/
theorem art2_79_ruimerDanBeleid :
    ∃ s : Art2_79_Situatie, art2_79_lid1_overtreding s = true ∧
      AanpakWoonoverlastNissewaard.par3_4_gebruiker s.betrokkene = false :=
  ⟨{ betrokkene := { geeftTegenBetalingInGebruik := true, gebruikerIngezeteneInGemeente := true },
     plek := .woonruimte, ernstig := true, herhaaldelijk := true, bronnen := [.geluid] },
    by decide, by decide⟩

end Wetgeving.APVNissewaard2020.H2
