import Basis.Verwijzing
import Basis.Tijd

/-!
# Binnenvaartpolitiereglement, art. 1.01: begrippen

Bron: BWBR0003628, toestand 17 juni 2026. <https://wetten.overheid.nl/BWBR0003628/2026-06-17>

Art. 1.01 heeft vier groepen, in de bron met tussenkoppen A–D: *Typen schepen*, *Samenstellen*,
*Lichten en geluidsseinen* en *Overige begrippen*. De nummering begint in elke groep opnieuw bij
1°; de namen hier volgen dat (`art1_01_A4_kleinSchip`, `art1_01_D4_varend`). Art. 3.02 lid 2
verwijst zo ("artikel 1.01, onder C.3° en C.4°").

Keuzes:
* Lengte in centimeters, snelheid in meters per uur, afstand in meters (`Nat`). Zo zijn "minder
  dan 20 m", "sneller dan 20 km per uur" en "meer dan 40 km per uur" exact te toetsen.
* Feitelijke kwalificaties die het reglement niet zelf uitwerkt (zoals "gebouwd of in het
  bijzonder geschikt om te worden geduwd", "door de bevoegde autoriteit als veerpont aangemerkt")
  zijn invoer. Zo ook de open normen (README, conventie 3).
* Hoe een schip wordt voortbewogen is één kenmerk (`Voortbeweging`). Art. 1.01 A.15 maakt een
  schip dat zeilt en tegelijk de motor gebruikt tot motorschip; dat volgt hier uit de definitie.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Eenheden -/

/-- Lengte in centimeters. -/
abbrev Cm := Nat
/-- Snelheid in meters per uur ten opzichte van het water. -/
abbrev MPerUur := Nat
/-- Afstand in meters. -/
abbrev Meter := Nat

/-- `n` km per uur in meters per uur. -/
def kmPerUur (n : Nat) : MPerUur := 1000 * n

/-! ## A. Typen schepen -/

/-- Hoe een schip zich feitelijk voortbeweegt. -/
inductive Voortbeweging where
  /-- Met de mechanische middelen tot voortbeweging (motor), met of zonder zeil. -/
  | motor
  /-- Uitsluitend door middel van de zeilen. -/
  | zeil
  /-- Door spierkracht (roeien, peddelen, trappen). -/
  | spierkracht
  /-- Geen eigen voortbeweging: gesleept, geduwd of langszij meegevoerd, of stilliggend. -/
  | geen
  deriving DecidableEq, Repr

/-- De kenmerken van een vaartuig die art. 1.01 onder A gebruikt. -/
structure Vaartuig where
  /-- A.1: gebruikt of geschikt om te worden gebruikt als middel van vervoer te water. Ook een
  vaartuig zonder waterverplaatsing en een watervliegtuig. -/
  vervoermiddelTeWater : Bool := true
  /-- A.4: lengte van de romp, zonder boegspriet, papegaaistok en trimvlak. -/
  lengte : Cm
  voortbeweging : Voortbeweging
  /-- A.2: de motor dient slechts ter verbetering van de bestuurbaarheid terwijl het schip wordt
  gesleept of geduwd. -/
  motorAlleenVoorBestuurbaarheid : Bool := false
  /-- A.15: het schip vaart (ook) onder zeil. -/
  onderZeil : Bool := false
  /-- A.4 onder a: het schip sleept, assisteert, duwt of voert langszij een groot schip mee. -/
  verplaatstGrootSchip : Bool := false
  /-- A.6: het aantal passagiers dat het schip mag vervoeren. -/
  toegestanePassagiers : Nat := 0
  /-- A.14: onderhoudt een veerdienst over de vaarweg en is door de bevoegde autoriteit als
  veerpont aangemerkt. -/
  veerpont : Bool := false
  /-- A.4 onder c: de vaarweg van de veerpont is van CEMT-klasse II of hoger. -/
  vaarwegKlasseIIOfHoger : Bool := false
  /-- A.13: vist met netten, lijnen, sleepnetten of ander vistuig die de manoeuvreerbaarheid
  beperken. -/
  vissersschip : Bool := false
  /-- A.10: gebouwd of in het bijzonder geschikt om te worden geduwd. -/
  duwbak : Bool := false
  /-- A.11: duwbak gebouwd om aan boord van een zeeschip te worden vervoerd. -/
  zeeschipbak : Bool := false
  /-- A.9: deel van een duwstel, bestemd en gebouwd of ingericht om te duwen en te sturen. -/
  duwboot : Bool := false
  /-- A.12: voorzien van werktuigen voor gebruik op vaarwegen of in havens. -/
  drijvendWerktuig : Bool := false
  /-- A.5 en A.17: de hoogste snelheid die het schip met zijn mechanische middelen tot
  voortbeweging ten opzichte van het water kan halen. -/
  maximumSnelheid : MPerUur := 0
  /-- A.7: komt van zee of vertrekt naar zee en vaart op een vaarweg van bijlage 11. -/
  vanOfNaarZeeOpBijlage11 : Bool := false
  /-- A.8: behoort tot een door de bevoegde autoriteit aangewezen categorie van schepen die
  door diepgang of lengte aan een bepaald gedeelte van de vaarweg gebonden zijn. -/
  aangewezenBovenmaats : Bool := false
  /-- A.18: gebouwd of ingericht om door een of meer personen skiënd door of over het water te
  worden voortbewogen. -/
  skiendVoortbewogen : Bool := false
  /-- A.16: vrij bewegende zeiltuigage op een in alle richtingen draaibare mastvoet, tijdens het
  zeilen niet in vaste positie ondersteund. -/
  vrijeZeiltuigage : Bool := false
  /-- Art. 1.09, 3.13 en 9.04: het schip is open (heeft geen dek of kajuit). -/
  open_ : Bool := false
  /-- Art. 2.06: het schip gebruikt vloeibaar aardgas (LNG, D.14) als brandstof. -/
  vaartOpLng : Bool := false
  deriving DecidableEq, Repr

/-- A.1: schip. -/
@[artikel "1.01"]
def art1_01_A1_schip (v : Vaartuig) : Bool := v.vervoermiddelTeWater

/-- A.2: motorschip. Een schip dat zijn mechanische middelen tot voortbeweging gebruikt, behalve
als de motor alleen de bestuurbaarheid verbetert terwijl het wordt gesleept of geduwd. -/
@[artikel "1.01"]
def art1_01_A2_motorschip (v : Vaartuig) : Bool :=
  v.voortbeweging == .motor && !v.motorAlleenVoorBestuurbaarheid

/-- A.6: passagiersschip, een schip dat meer dan 12 passagiers mag vervoeren. -/
@[artikel "1.01"]
def art1_01_A6_passagiersschip (v : Vaartuig) : Bool := decide (12 < v.toegestanePassagiers)

/-- A.13: vissersschip. -/
@[artikel "1.01"]
def art1_01_A13_vissersschip (v : Vaartuig) : Bool := v.vissersschip

/-- A.14: veerpont. -/
@[artikel "1.01"]
def art1_01_A14_veerpont (v : Vaartuig) : Bool := v.veerpont

/-- A.10: duwbak. -/
@[artikel "1.01"]
def art1_01_A10_duwbak (v : Vaartuig) : Bool := v.duwbak

/-- A.4 onder a–e: de schepen die ondanks een lengte van minder dan 20 m geen klein schip zijn. -/
@[artikel "1.01"]
def art1_01_A4_uitzondering (v : Vaartuig) : Bool :=
  v.verplaatstGrootSchip || art1_01_A6_passagiersschip v ||
    (art1_01_A14_veerpont v && v.vaarwegKlasseIIOfHoger) ||
    art1_01_A13_vissersschip v || art1_01_A10_duwbak v

/-- A.4: klein schip, lengte minder dan 20 m, behalve de uitzonderingen onder a–e. -/
@[artikel "1.01"]
def art1_01_A4_kleinSchip (v : Vaartuig) : Bool :=
  art1_01_A1_schip v && decide (v.lengte < 2000) && !art1_01_A4_uitzondering v

/-- A.3: groot schip, een schip dat geen klein schip is. -/
@[artikel "1.01"]
def art1_01_A3_grootSchip (v : Vaartuig) : Bool :=
  art1_01_A1_schip v && !art1_01_A4_kleinSchip v

/-- Een schip is groot of klein, nooit beide. -/
theorem art1_01_grootOfKlein (v : Vaartuig) (h : art1_01_A1_schip v = true) :
    (art1_01_A3_grootSchip v || art1_01_A4_kleinSchip v) = true ∧
      (art1_01_A3_grootSchip v && art1_01_A4_kleinSchip v) = false := by
  unfold art1_01_A3_grootSchip; cases art1_01_A4_kleinSchip v <;> simp [h]

/-- A.5: snel schip, een groot motorschip dat sneller dan 40 km per uur kan varen. -/
@[artikel "1.01"]
def art1_01_A5_snelSchip (v : Vaartuig) : Bool :=
  art1_01_A3_grootSchip v && art1_01_A2_motorschip v &&
    decide (kmPerUur 40 < v.maximumSnelheid)

/-- A.7: zeegaand schip. -/
@[artikel "1.01"]
def art1_01_A7_zeegaand (v : Vaartuig) : Bool :=
  art1_01_A3_grootSchip v && v.vanOfNaarZeeOpBijlage11

/-- A.8: bovenmaats schip. -/
@[artikel "1.01"]
def art1_01_A8_bovenmaats (v : Vaartuig) : Bool := v.aangewezenBovenmaats

/-- A.9: duwboot. -/
@[artikel "1.01"]
def art1_01_A9_duwboot (v : Vaartuig) : Bool := art1_01_A2_motorschip v && v.duwboot

/-- A.11: zeeschipbak. -/
@[artikel "1.01"]
def art1_01_A11_zeeschipbak (v : Vaartuig) : Bool := art1_01_A10_duwbak v && v.zeeschipbak

/-- A.12: drijvend werktuig. -/
@[artikel "1.01"]
def art1_01_A12_drijvendWerktuig (v : Vaartuig) : Bool := v.drijvendWerktuig

/-- A.15: zeilschip, uitsluitend door zijn zeilen voortbewogen. -/
@[artikel "1.01"]
def art1_01_A15_zeilschip (v : Vaartuig) : Bool := v.voortbeweging == .zeil

/-- A.15, tweede volzin: wie zeilt en tegelijk de motor gebruikt, is een motorschip en geen
zeilschip. -/
theorem art1_01_A15_motorzeilen (v : Vaartuig) (_hz : v.onderZeil = true)
    (hm : v.voortbeweging = .motor) (hb : v.motorAlleenVoorBestuurbaarheid = false) :
    art1_01_A2_motorschip v = true ∧ art1_01_A15_zeilschip v = false := by
  simp [art1_01_A2_motorschip, art1_01_A15_zeilschip, hm, hb]

/-- A.16: zeilplank. -/
@[artikel "1.01"]
def art1_01_A16_zeilplank (v : Vaartuig) : Bool :=
  art1_01_A4_kleinSchip v && art1_01_A15_zeilschip v && v.vrijeZeiltuigage

/-- A.17: snelle motorboot, een klein schip dat met zijn mechanische middelen sneller dan
20 km per uur kan varen. -/
@[artikel "1.01"]
def art1_01_A17_snelleMotorboot (v : Vaartuig) : Bool :=
  art1_01_A4_kleinSchip v && decide (kmPerUur 20 < v.maximumSnelheid)

/-- A.18: waterscooter. -/
@[artikel "1.01"]
def art1_01_A18_waterscooter (v : Vaartuig) : Bool :=
  art1_01_A17_snelleMotorboot v && v.skiendVoortbewogen

/-- Door spierkracht voortbewogen schip (art. 2.02, 3.13 lid 6, 6.04 lid 8 en 9). -/
def spierkrachtschip (v : Vaartuig) : Bool := v.voortbeweging == .spierkracht

/-- Een speedboot van 8 m die 13 passagiers mag vervoeren en 60 km per uur haalt.
Bevinding: door A.4 onder b is hij een groot schip en dus geen snelle motorboot (A.17). De
regels van hoofdstuk 8 (registratie, 20 km per uur, waterskiën) gelden niet voor hem. Wel is hij
een snel schip (A.5), met de eisen van art. 1.09 lid 3 en 4.06 lid 8. -/
def voorbeeldPassagiersspeedboot : Vaartuig :=
  { lengte := 800, voortbeweging := .motor, toegestanePassagiers := 13,
    maximumSnelheid := kmPerUur 60 }

theorem art1_01_passagiersspeedboot :
    art1_01_A17_snelleMotorboot voorbeeldPassagiersspeedboot = false ∧
      art1_01_A5_snelSchip voorbeeldPassagiersspeedboot = true := by decide

/-- Dezelfde boot met 12 toegestane passagiers is wel een snelle motorboot. -/
theorem art1_01_speedboot12 :
    art1_01_A17_snelleMotorboot { voorbeeldPassagiersspeedboot with toegestanePassagiers := 12 }
      = true := by decide

/-- Een snel schip is nooit een snelle motorboot: het eerste is groot, het tweede klein. -/
theorem art1_01_snelSchip_geenSnelleMotorboot (v : Vaartuig)
    (h : art1_01_A5_snelSchip v = true) : art1_01_A17_snelleMotorboot v = false := by
  simp only [art1_01_A5_snelSchip, art1_01_A3_grootSchip, Bool.and_eq_true,
    Bool.not_eq_true'] at h
  simp [art1_01_A17_snelleMotorboot, h.1.1.2]

/-! ## B. Samenstellen -/

/-- B.1 onder a–d: de soorten samenstellen. -/
inductive Samenstel where
  /-- B.2: motorschepen met op tros verbonden andersoortige schepen, voorwerpen of inrichtingen. -/
  | sleep
  /-- B.3: hecht samenstel van duwboten en andersoortige schepen, ten minste één voor een duwboot. -/
  | duwstel
  /-- B.4: langszij vastgemaakte schepen, geen ervan voor het motorschip dat voortbeweegt en
  stuurt. -/
  | gekoppeld
  /-- B.1 onder d en B.5: een alleenvarend motorschip, duwstel of gekoppeld samenstel dat door
  een of meer motorschepen wordt geassisteerd. -/
  | geassisteerd
  deriving DecidableEq, Repr

/-- Kenmerken bij B.3 en B.4. -/
structure SamenstelFeiten where
  /-- Aantal duwboten in het samenstel. -/
  duwboten : Nat
  /-- Aantal andersoortige schepen geplaatst vóór een duwboot. -/
  schepenVoorDuwboot : Nat
  /-- Het samenstel is hecht. -/
  hecht : Bool
  /-- Alle schepen zijn langszij van elkaar vastgemaakt. -/
  langszij : Bool
  /-- Aantal schepen voor het motorschip dat het samenstel voortbeweegt en stuurt. -/
  schepenVoorMotorschip : Nat
  deriving DecidableEq, Repr

/-- B.3: duwstel. -/
@[artikel "1.01"]
def art1_01_B3_duwstel (f : SamenstelFeiten) : Bool :=
  f.hecht && decide (0 < f.duwboten) && decide (0 < f.schepenVoorDuwboot)

/-- B.4: gekoppeld samenstel. -/
@[artikel "1.01"]
def art1_01_B4_gekoppeld (f : SamenstelFeiten) : Bool :=
  f.langszij && f.schepenVoorMotorschip == 0

/-- Een samenstel kan niet tegelijk duwstel en gekoppeld samenstel zijn als de duwboot het
motorschip is dat voortbeweegt: B.3 eist een schip ervoor, B.4 verbiedt dat. -/
theorem art1_01_B3_B4_uitsluitend (f : SamenstelFeiten)
    (h : f.schepenVoorDuwboot = f.schepenVoorMotorschip) :
    (art1_01_B3_duwstel f && art1_01_B4_gekoppeld f) = false := by
  unfold art1_01_B3_duwstel art1_01_B4_gekoppeld
  rw [h]
  cases f.schepenVoorMotorschip <;> simp

/-! ## C. Lichten en geluidsseinen -/

/-- C.1 en C.2: dag en nacht. Een tijdstip met de zonsopgang en zonsondergang van die dag,
alles in minuten sinds middernacht. -/
structure Tijdstip where
  minuut : Nat
  zonsopgang : Nat
  zonsondergang : Nat
  deriving DecidableEq, Repr

/-- C.2: overdag, tussen zonsopgang en zonsondergang. **Interpretatie:** halfopen, het moment
van zonsopgang hoort bij de dag, dat van zonsondergang bij de nacht. -/
@[artikel "1.01"]
def art1_01_C2_overdag (t : Tijdstip) : Bool :=
  decide (t.zonsopgang ≤ t.minuut) && decide (t.minuut < t.zonsondergang)

/-- C.1: 's nachts, tussen zonsondergang en zonsopgang. -/
@[artikel "1.01"]
def art1_01_C1_snachts (t : Tijdstip) : Bool := !art1_01_C2_overdag t

/-- Met de halfopen lezing is elk moment precies overdag of 's nachts. -/
theorem art1_01_C_dagOfNacht (t : Tijdstip) :
    (art1_01_C1_snachts t != art1_01_C2_overdag t) = true := by
  unfold art1_01_C1_snachts; cases art1_01_C2_overdag t <;> rfl

/-- C.3: de kleuren van lichten (en, in hoofdstuk 3, van dagtekens). -/
inductive Kleur where
  | wit | rood | groen | geel | blauw | zwart | lichtblauw
  deriving DecidableEq, Repr

/-- C.4: lichtsterkte. Volgorde krachtig > helder > gewoon (art. 3.06). De eisen aan kleur (C.3) en sterkte staan sinds 2025 in ES-TRIN. -/
inductive Sterkte where
  | gewoon | helder | krachtig
  deriving DecidableEq, Repr

/-- Rangorde van de sterkte. -/
def Sterkte.rang : Sterkte → Nat
  | .gewoon => 0 | .helder => 1 | .krachtig => 2

/-- C.5 en C.6: flikkeringen per minuut. -/
@[artikel "1.01"]
def art1_01_C5_flikkerlicht (perMinuut : Nat) : Bool := decide (50 ≤ perMinuut ∧ perMinuut ≤ 60)

/-- C.6: een licht dat snel flikkert. Tot 2025 heette dit "snel flikkerlicht". -/
@[artikel "1.01"]
def art1_01_C6_lichtDatSnelFlikkert (perMinuut : Nat) : Bool :=
  decide (100 ≤ perMinuut ∧ perMinuut ≤ 150)

/-- Flikkerlicht en licht dat snel flikkert overlappen niet. -/
theorem art1_01_C5_C6_disjunct (n : Nat) :
    (art1_01_C5_flikkerlicht n && art1_01_C6_lichtDatSnelFlikkert n) = false := by
  unfold art1_01_C5_flikkerlicht art1_01_C6_lichtDatSnelFlikkert
  by_cases h : 50 ≤ n ∧ n ≤ 60 <;> simp [h] <;> omega

/-- Bijlage 8 onder 1: het snelflikkerlicht (VQ) van de betonning, "100 á 120 per minuut". -/
def bijlage8_snelflikkerlicht (perMinuut : Nat) : Bool :=
  decide (100 ≤ perMinuut ∧ perMinuut ≤ 120)

/-- **Elk snelflikkerlicht van een boei is een licht dat snel flikkert, maar niet andersom.** Beide heetten tot 2025 bijna hetzelfde, terwijl een
licht met 130 flikkeringen alleen onder C.6 valt. De wetgever heeft daarom C.6 hernoemd (Stb. 2024, 443); de getallen zijn gebleven. -/
theorem art1_01_C6_bijlage8_verschil :
    (∀ n, bijlage8_snelflikkerlicht n = true → art1_01_C6_lichtDatSnelFlikkert n = true) ∧
      art1_01_C6_lichtDatSnelFlikkert 130 = true ∧ bijlage8_snelflikkerlicht 130 = false := by
  refine ⟨fun n h => ?_, by decide, by decide⟩
  simp only [bijlage8_snelflikkerlicht, art1_01_C6_lichtDatSnelFlikkert, decide_eq_true_eq] at h ⊢
  omega

/-- C.7 en C.8: de bouwstenen van een geluidssein, met de duur in kwartseconden. -/
inductive Stoot where
  /-- C.7 onder a: ongeveer 1 seconde. -/
  | kort
  /-- C.7 onder b: ongeveer 4 seconden. -/
  | lang
  /-- C.8: ongeveer ¼ seconde, in een reeks van ten minste 6. -/
  | zeerKort
  /-- Art. 4.01 lid 5: een reeks klokslagen van ongeveer 4 seconden (of slagen metaal op
  metaal, lid 6). -/
  | klokslagen
  deriving DecidableEq, Repr

/-- C.7 en C.8: duur van een stoot in kwartseconden ("ongeveer"). -/
def Stoot.duurKwartseconden : Stoot → Nat
  | .kort => 4 | .lang => 16 | .zeerKort => 1 | .klokslagen => 16

/-- C.8: een reeks zeer korte stoten heeft er ten minste 6. -/
@[artikel "1.01"]
def art1_01_C8_reeksZeerKort (n : Nat) : List Stoot := List.replicate (max n 6) .zeerKort

theorem art1_01_C8_tenminste6 (n : Nat) : 6 ≤ (art1_01_C8_reeksZeerKort n).length := by
  simp [art1_01_C8_reeksZeerKort]; omega

/-! ## D. Overige begrippen -/

/-- D.1 en D.2: wat zich op het water bevindt. -/
inductive Object where
  | schip (v : Vaartuig)
  /-- D.1: bouwsel geschikt gemaakt om te water te worden verplaatst, geen schip of drijvende
  inrichting (zoals een vlot of een ponton dat wordt verplaatst). -/
  | drijvendVoorwerp
  /-- D.2: drijvend bouwsel dat vanwege zijn bestemming in de regel niet wordt verplaatst
  (zoals een badhuis, dok of steiger). -/
  | drijvendeInrichting
  deriving DecidableEq, Repr

/-- D.3 en D.4: de ligging van een schip. -/
inductive Toestand where
  | varend
  | tenAnker
  | gemeerd
  | vastgevaren
  deriving DecidableEq, Repr

/-- D.3: stilliggend, ten anker of gemeerd. -/
@[artikel "1.01"]
def art1_01_D3_stilliggend : Toestand → Bool
  | .tenAnker | .gemeerd => true
  | _ => false

/-- D.4: varend, niet ten anker, gemeerd of vastgevaren. -/
@[artikel "1.01"]
def art1_01_D4_varend : Toestand → Bool
  | .varend => true
  | _ => false

/-- Een vastgevaren schip is varend noch stilliggend. Daarom noemt art. 3.01 lid 3 het apart;
voor de vaarregels van hoofdstuk 6 die "een varend schip" noemen, valt het erbuiten. -/
theorem art1_01_D_vastgevaren :
    art1_01_D3_stilliggend .vastgevaren = false ∧ art1_01_D4_varend .vastgevaren = false :=
  ⟨rfl, rfl⟩

/-- D.5 en D.6: vaarweg en vaarwater. -/
structure Water where
  /-- D.5: openstaand voor het openbaar verkeer met schepen. -/
  openbaarVerkeer : Bool
  /-- D.6: het gedeelte dat feitelijk door de scheepvaart kan worden gebruikt. -/
  feitelijkBevaarbaar : Bool
  deriving DecidableEq, Repr

@[artikel "1.01"]
def art1_01_D5_vaarweg (w : Water) : Bool := w.openbaarVerkeer

@[artikel "1.01"]
def art1_01_D6_vaarwater (w : Water) : Bool := art1_01_D5_vaarweg w && w.feitelijkBevaarbaar

/-- D.7: exploitant. -/
inductive Exploitant where
  | eigenaar | rompbevrachter | anderMetZeggenschap
  deriving DecidableEq, Repr

/-- D.9: de vaarbevoegdheidsbewijzen. -/
inductive Vaarbevoegdheidsbewijs where
  /-- Art. 13–16 Binnenvaartbesluit. -/
  | vaarbewijs
  /-- Art. 32 lid 1 en 2 Binnenvaartwet. -/
  | bewijsVanBekwaamheid
  /-- Kwalificatiecertificaat schipper, art. 11.01 lid 1 Reglement betreffende het scheepvaartpersoneel op de Rijn. -/
  | kwalificatiecertificaatSchipper
  /-- Patent, art. 11.02 van dat reglement. -/
  | patent
  /-- Als gelijkwaardig erkend patent, art. 11.01 lid 2 van dat reglement. -/
  | gelijkwaardigPatent
  deriving DecidableEq, Repr

/-- Waaruit blijkt dat iemand op radar mag varen (art. 4.06 lid 1 onder b en 6.32 lid 1). -/
@[artikel "4.06" 1, artikel "6.32" 1]
inductive Radarkwalificatie where
  /-- Radarpatent volgens het Reglement betreffende het scheepvaartpersoneel op de Rijn. -/
  | radarpatent
  /-- Sinds 2025: specifieke vergunning voor het varen met behulp van een radar, volgens dat reglement of de Binnenvaartregeling. -/
  | specifiekeVergunning
  deriving DecidableEq, Repr

/-- D.16: vergaand geautomatiseerd varen. Een of meer geautomatiseerde toepassingen nemen "bepaalde menselijke taken" over; hoeveel dat er zijn,
maakt niet uit. -/
@[artikel "1.01"]
def art1_01_D16_vergaandGeautomatiseerd (overgenomenTaken : List String) : Bool := !overgenomenTaken.isEmpty

/-- D.13: CEMT-klasse van een vaarweg, in oplopende volgorde. -/
inductive CemtKlasse where
  | geen | I | II | III | IV | Va | Vb | VIa | VIb | VIc | VII
  deriving DecidableEq, Repr

def CemtKlasse.rang : CemtKlasse → Nat
  | .geen => 0 | .I => 1 | .II => 2 | .III => 3 | .IV => 4 | .Va => 5 | .Vb => 6
  | .VIa => 7 | .VIb => 8 | .VIc => 9 | .VII => 10

/-- "Klasse `k` of hoger". -/
def CemtKlasse.tenMinste (v k : CemtKlasse) : Bool := decide (k.rang ≤ v.rang)

/-- D.12: uitluisteren. -/
structure Uitluisteren where
  luisterenNaarGesprekken : Bool
  oproepenBeantwoorden : Bool
  /-- "voor zover nodig" deelnemen aan de communicatie. -/
  deelnemenVoorZoverNodig : Bool
  deriving DecidableEq, Repr

@[artikel "1.01"]
def art1_01_D12_uitluisteren (u : Uitluisteren) : Bool :=
  u.luisterenNaarGesprekken && u.oproepenBeantwoorden && u.deelnemenVoorZoverNodig

/-- De bevoegde autoriteit. Wie dat is, volgt uit art. 5 van het Vaststellingsbesluit
Binnenvaartpolitiereglement en hangt af van de vaarweg (Rijk, provincie, gemeente of
waterschap); hier is dat invoer. -/
inductive Autoriteit where
  | bevoegdeAutoriteit
  /-- Art. 8.01 lid 1 en 3. -/
  | minister
  /-- Art. 8.01 lid 1: de door de minister aangewezen registratie-instelling. -/
  | registratieInstelling
  deriving DecidableEq, Repr

end Wetgeving.Binnenvaartpolitiereglement
