import ApvNissewaard.H1.Algemeen
import wetgeving.Zondagswet.H01.Verboden

/-!
# Hoofdstuk 4, afdelingen 1 (rest) t/m 5 — hinder, verontreiniging, houtopstanden, ontsiering,
# kamperen (4:6 t/m 4:19)

Brontekst: `bron/tekst/H4.md`.

De meeste artikelen hier zijn verboden met een **open norm** ("geluidhinder", "gevaar voor de
veiligheid", "ernstige hinder"). Die oordelen zijn velden van een situatie (`Bool`): het
bestuursorgaan of de rechter stelt ze vast; de formalisering legt alleen de structuur vast
(README, conventie 3). Daardoor zijn alle verboden beslisbaar en toetsbaar met `decide`.

Interpretatiekeuzes en bronverwijzingen staan in `BEVINDINGEN_H4.md`.
-/

namespace Apv.H4

open Apv

/-! ## Gedeelde begrippen voor dit bestand -/

/-- Mate van hinder. 4:6 eist dat hinder "wordt veroorzaakt"; 4:6a–4:6c laten ook genoeg zijn
dat hinder "kan worden veroorzaakt" / "kan ontstaan". -/
inductive Hinder where
  | geen
  /-- Hinder kan ontstaan (dreigend), maar is er (nog) niet. -/
  | mogelijk
  /-- Hinder wordt feitelijk veroorzaakt. -/
  | feitelijk
  deriving DecidableEq, Repr

/-- Hinder die feitelijk optreedt. -/
def Hinder.feitelijkBool : Hinder → Bool
  | .feitelijk => true
  | _ => false

/-- Hinder die optreedt of kan optreden. -/
def Hinder.minstensMogelijk : Hinder → Bool
  | .geen => false
  | _ => true

/-- Regelingen waarop de uitzonderingen in hoofdstuk 4 verwijzen ("niet van toepassing op
situaties waarin wordt voorzien bij of krachtens …"). -/
inductive Regeling where
  | omgevingswet
  | zondagswet
  | wetOpenbareManifestaties
  | vuurwerkbesluit
  | zuidHollandseOmgevingsverordening
  | activiteitenbesluit
  deriving DecidableEq, Repr

/-- APV 4:6 lid 2, 4:6c lid 2 en 4:18 lid 3 wijzen het college aan voor ontheffingen. -/
def art4_6_lid2_ontheffingsorgaan : Bestuursorgaan := .college
def art4_6c_lid2_ontheffingsorgaan : Bestuursorgaan := .college
def art4_18_lid3_ontheffingsorgaan : Bestuursorgaan := .college

/-! ## 4:6 Overige geluidhinder -/

/-- Situatie bij 4:6. -/
structure Art4_6_Situatie where
  /-- De handeling vindt buiten een inrichting plaats. -/
  buitenInrichting : Bool
  /-- Toestellen of geluidsapparaten in werking, of handelingen verricht. -/
  toestelOfHandeling : Bool := true
  /-- Open norm: geluidhinder voor een omwonende of de omgeving. -/
  hinder : Hinder
  /-- Lid 2: ontheffing van het college. -/
  ontheffing : Bool := false
  /-- Lid 3: regelingen die in de situatie voorzien. -/
  voorzienBij : List Regeling := []
  deriving DecidableEq, Repr

/-- APV 4:6 lid 3: het verbod geldt niet als voorzien wordt bij of krachtens de Omgevingswet,
de Zondagswet, de Wet openbare manifestaties, het Vuurwerkbesluit of de Zuid-Hollandse
Omgevingsverordening. -/
def art4_6_lid3_uitgezonderd (l : List Regeling) : Bool :=
  l.any fun r => r == .omgevingswet || r == .zondagswet || r == .wetOpenbareManifestaties ||
    r == .vuurwerkbesluit || r == .zuidHollandseOmgevingsverordening

/-- APV 4:6 lid 1–3: overtreding van het verbod op overige geluidhinder. Lid 1 eist dat
geluidhinder "wordt veroorzaakt": alleen feitelijke hinder telt. -/
def art4_6_overtreding (s : Art4_6_Situatie) : Bool :=
  s.buitenInrichting && s.toestelOfHandeling && s.hinder.feitelijkBool && !s.ontheffing &&
    !art4_6_lid3_uitgezonderd s.voorzienBij

/-- APV 4:6 lid 3 met Zondagswet art. 3 en 4: de Zondagswet voorziet in het geluid als het op
zondag (Zondagswet art. 1 lid 1) op meer dan 200 meter hoorbaar is, of bij een openbare
vermakelijkheid hoort die art. 4 regelt. Zie bevinding 4:6 in `BEVINDINGEN_H4.md`. -/
def art4_6_lid3_voorzienBijZondagswet (geluid : Wetgeving.Zondagswet.Art3_Feiten)
    (vermaak : Option Wetgeving.Zondagswet.Art4_Feiten := none) : List Regeling :=
  if Wetgeving.Zondagswet.art3_voorziet geluid ||
      (vermaak.map Wetgeving.Zondagswet.art4_voorziet).getD false then [.zondagswet]
  else []

/-- Zondagochtend, buiten een inrichting, muziek die op 150 meter nog hoorbaar is: de
Zondagswet voorziet er niet in, dus 4:6 geldt. Op 300 meter voorziet de Zondagswet wel, en is
4:6 niet van toepassing, ook als de burgemeester ontheffing van art. 3 heeft verleend. Het
gemeentelijk verbod valt dus weg precies waar het geluid verder draagt. -/
theorem art4_6_zondagswet_afstand :
    let t : Wetgeving.Zondagswet.Tijdstip := { zondag := true, minuut := 14 * 60 }
    let s (m : Nat) : Art4_6_Situatie :=
      { buitenInrichting := true, hinder := .feitelijk,
        voorzienBij := art4_6_lid3_voorzienBijZondagswet
          { tijdstip := t, hoorbaarTotMeter := m, ontheffing := true } }
    art4_6_overtreding (s 150) = true ∧ art4_6_overtreding (s 300) = false := by
  decide

/-! ## 4:6a, 4:6b, 4:6c (Geluid)hinder door dieren, bromfietsen, vrachtauto's -/

/-- APV 4:6a lid 1–2: wie buiten een inrichting de zorg heeft voor een dier, moet voorkomen
dat dit (geluid)hinder "veroorzaakt of kan worden veroorzaakt". -/
def art4_6a_overtreding (buitenInrichting zorgVoorDier : Bool) (h : Hinder)
    (voorzienBijOmgevingswet : Bool) : Bool :=
  buitenInrichting && zorgVoorDier && h.minstensMogelijk && !voorzienBijOmgevingswet

/-- APV 4:6b lid 1–2: gedrag met een motorvoertuig of bromfiets waardoor (geluid)hinder
"ontstaat of kan ontstaan". -/
def art4_6b_overtreding (voertuig : H1.Vervoermiddel) (h : Hinder)
    (voorzienBijOmgevingswet : Bool) : Bool :=
  decide (H1.art1_1_motorvoertuig voertuig ∨ H1.art1_1_bromfiets voertuig) &&
    h.minstensMogelijk && !voorzienBijOmgevingswet

/-- APV 4:6c lid 1 verwijst naar de definitie ‘vrachtauto’ in art. 1 RVV 1990. -/
def art4_6c_vrachtauto (v : H1.Vervoermiddel) (ingerichtVoorPersonen : Bool)
    (toegestaneMaximummassaKg : Nat) : Bool :=
  decide (H1.art1_1_motorvoertuig v) && !ingerichtVoorPersonen &&
    decide (3500 < toegestaneMaximummassaKg)

/-- APV 4:6c volgt art. 1 RVV 1990: met de kenmerken van het voertuig zelf is
`art4_6c_vrachtauto` precies de RVV-vrachtauto. Dat geldt dus ook voor APV 5:8a. -/
theorem art4_6c_vrachtauto_rvv (v : H1.Vervoermiddel) :
    art4_6c_vrachtauto v v.rvv.ingerichtVoorPersonenvervoer v.rvv.toegestaneMaximumMassa =
      Wetgeving.RVV1990.art1_vrachtauto v.rvv := by
  simp [art4_6c_vrachtauto, H1.art1_1_motorvoertuig, Wetgeving.RVV1990.art1_vrachtauto]

/-- APV 4:6c lid 1–2: (geluid)hinder bij laden of lossen van een vrachtauto, behoudens ontheffing. -/
def art4_6c_overtreding (v : H1.Vervoermiddel) (personenvervoer : Bool) (maximummassa : Nat)
    (ladenOfLossen : Bool) (h : Hinder) (ontheffing : Bool) : Bool :=
  art4_6c_vrachtauto v personenvervoer maximummassa && ladenOfLossen && h.minstensMogelijk &&
    !ontheffing

/-- 4:6 is strenger voor de overheid dan 4:6b: bij alleen *dreigende* hinder is 4:6
niet overtreden, 4:6b wel. Wie met een brommer hinder dreigt te veroorzaken, overtreedt 4:6b;
wie met een bladblazer hetzelfde doet, overtreedt 4:6 niet. -/
theorem art4_6_vs_art4_6b_dreigende_hinder :
    art4_6_overtreding { buitenInrichting := true, hinder := .mogelijk } = false ∧
    art4_6b_overtreding { rvv := Wetgeving.RVV1990.voorbeeldScooter } .mogelijk false = true := by
  decide

/-- Geen hinder, geen overtreding (voor alle vier de hinderartikelen). -/
theorem art4_6_geen_hinder_geen_overtreding (s : Art4_6_Situatie) (h : s.hinder = .geen)
    (b z v p l o : Bool) (m : H1.Vervoermiddel) (massa : Nat) :
    art4_6_overtreding s = false ∧ art4_6a_overtreding b z .geen v = false ∧
    art4_6b_overtreding m .geen v = false ∧ art4_6c_overtreding m p massa l .geen o = false := by
  simp [art4_6_overtreding, h, Hinder.feitelijkBool, art4_6a_overtreding, art4_6b_overtreding,
    art4_6c_overtreding, Hinder.minstensMogelijk]

/-- Een ontheffing (lid 2) sluit een overtreding van 4:6 altijd uit. -/
theorem art4_6_lid2_ontheffing (s : Art4_6_Situatie) (h : s.ontheffing = true) :
    art4_6_overtreding s = false := by
  simp [art4_6_overtreding, h]

/-! ## 4:7 Straatvegen -/

/-- Een aanwijzing van een weggedeelte door het college, met de aangeduide tijdsperiode
(als predicaat op een tijdstip, bijvoorbeeld minuten in de week). -/
structure Art4_7_Aanwijzing where
  weggedeelte : Nat
  periode : Nat → Bool

/-- APV 4:7: verboden op een aangewezen weggedeelte een voertuig te parkeren of een ander
voorwerp te laten staan gedurende de aangeduide tijdsperiode. -/
def art4_7_overtreding (a : Option Art4_7_Aanwijzing) (plaats : H1.Plaats) (weggedeelte : Nat)
    (stilstand : Option H1.Stilstand) (anderVoorwerpLatenStaan : Bool) (t : Nat) : Bool :=
  decide (H1.art1_1_weg plaats) &&
    a.any (fun aanwijzing => aanwijzing.weggedeelte == weggedeelte && aanwijzing.periode t) &&
    (anderVoorwerpLatenStaan || stilstand.any (fun s =>
      decide (H1.art1_1_voertuig s.vervoermiddel ∧ H1.art1_1_parkeren s)))

/-- Buiten de aangeduide periode is parkeren op het aangewezen weggedeelte niet verboden. -/
theorem art4_7_buiten_periode (a : Art4_7_Aanwijzing) (plaats : H1.Plaats)
    (weggedeelte t : Nat) (stilstand : Option H1.Stilstand) (anderVoorwerp : Bool)
    (h : a.periode t = false) :
    art4_7_overtreding (some a) plaats weggedeelte stilstand anderVoorwerp t = false := by
  simp [art4_7_overtreding, h]

/-! ## 4:8 Natuurlijke behoefte doen -/

/-- APV 4:8: verboden op een openbare plaats zijn natuurlijke behoefte te doen buiten de
daarvoor bestemde toiletgelegenheden. -/
def art4_8_overtreding (plaats : H1.Plaats) (doetNatuurlijkeBehoefte inBestemdToilet : Bool) : Bool :=
  doetNatuurlijkeBehoefte && decide (H1.art1_1_openbarePlaats plaats) && !inBestemdToilet

/-! ## 4:9 Toestand van sloten, wateren, riolen en putten -/

/-- De objecten van 4:9. -/
inductive Art4_9_Object where
  | sloot | anderWater
  /-- niet openbaar riool buiten gebouwen -/
  | nietOpenbaarRiool
  /-- put buiten gebouwen -/
  | put
  deriving DecidableEq, Repr

/-- APV 4:9: het object bevindt zich in een verboden toestand als het gevaar oplevert voor de
veiligheid, nadeel voor de gezondheid of hinder voor de gebruikers van de gebouwen of anderen.
Open normen als parameters. Het artikel noemt **geen normadressaat** (wie moet zorgen dat het
object niet in die toestand is?). -/
def art4_9_verbodenToestand (_o : Art4_9_Object) (gevaar nadeelGezondheid hinder : Bool) : Bool :=
  gevaar || nadeelGezondheid || hinder

/-! ## 4:9a Bestrijding van de groei en verspreiding van planten -/

/-- De planten die 4:9a noemt. -/
inductive Plant where
  | akkerdistel           -- Cirsium arvense
  | perzischeBereklauw    -- Heracleum persicum
  | reuzenbereklauw       -- Heracleum mantegazzianum
  | jakobskruiskruid      -- Jacobaea vulgaris
  | japanseDuizendknoop   -- Fallopia japonica
  | andere
  deriving DecidableEq, Repr

/-- APV 4:9a onder a: de vier soorten die niet tot bloei mogen komen. -/
def art4_9a_onderA_soort : Plant → Bool
  | .akkerdistel | .perzischeBereklauw | .reuzenbereklauw | .jakobskruiskruid => true
  | _ => false

/-- APV 4:9a onder a: "akker- of landbouwgronden, met inbegrip van daaraan grenzende stroken
grond van 50 m". Interpretatie: grond op ten hoogste 50 meter van akker- of
landbouwgrond (grens inbegrepen). -/
def art4_9a_onderA_gebied (akkerOfLandbouw : Bool) (afstandTotAkkerM : Nat) : Bool :=
  akkerOfLandbouw || decide (afstandTotAkkerM ≤ 50)

/-- Situatie op een stuk grond. -/
structure Art4_9a_Situatie where
  /-- De betrokkene is grondeigenaar of heeft een recht op gebruik van de grond. -/
  eigenaarOfGebruiker : Bool := true
  plant : Plant
  akkerOfLandbouw : Bool
  /-- Afstand tot de dichtstbijzijnde akker- of landbouwgrond, in meters. -/
  afstandTotAkkerM : Nat
  /-- De plant komt tot bloei. -/
  bloeit : Bool
  deriving DecidableEq, Repr

/-- APV 4:9a: de plicht is geschonden als (a) een van de vier soorten in het gebied tot bloei
komt, of (b) de grond niet gezuiverd is van Japanse duizendknoop (overal). -/
def art4_9a_overtreding (s : Art4_9a_Situatie) : Bool :=
  s.eigenaarOfGebruiker &&
    ((art4_9a_onderA_soort s.plant && art4_9a_onderA_gebied s.akkerOfLandbouw s.afstandTotAkkerM
        && s.bloeit) ||
     s.plant == .japanseDuizendknoop)

/-- Japanse duizendknoop moet overal weg (onder b), ook ver van akkers en ook als hij niet
bloeit; een bloeiende reuzenbereklauw op 60 meter van een akker valt buiten onder a. -/
theorem art4_9a_voorbeelden :
    art4_9a_overtreding { plant := .japanseDuizendknoop, akkerOfLandbouw := false,
                          afstandTotAkkerM := 5000, bloeit := false } = true ∧
    art4_9a_overtreding { plant := .reuzenbereklauw, akkerOfLandbouw := false,
                          afstandTotAkkerM := 60, bloeit := true } = false ∧
    art4_9a_overtreding { plant := .reuzenbereklauw, akkerOfLandbouw := false,
                          afstandTotAkkerM := 50, bloeit := true } = true := by decide

/-- Onder a gaat het om bloei: een niet-bloeiende akkerdistel op een akker schendt 4:9a niet. -/
theorem art4_9a_onderA_alleen_bloei (s : Art4_9a_Situatie) (h : s.bloeit = false)
    (hp : s.plant ≠ .japanseDuizendknoop) : art4_9a_overtreding s = false := by
  cases hpl : s.plant <;> simp_all [art4_9a_overtreding]

/-! ## 4:9b Verbod oplaten ballonnen -/

/-- APV 4:9b lid 2: wat een ballon is. -/
inductive Ballonsoort where
  | feest | geluks | papier | wens | sfeer | herdenking | reclame | lampion
  /-- "en dergelijke" -/
  | dergelijke
  deriving DecidableEq, Repr

/-- Waarmee de ballon gevuld is. -/
inductive Vulling where
  | helium
  /-- ander gas dat lichter is dan lucht (bijvoorbeeld waterstof) -/
  | anderLichtGas
  /-- verwarmde lucht (wensballon, lampion) -/
  | warmeLucht
  /-- gewone lucht -/
  | lucht
  deriving DecidableEq, Repr

/-- Situatie bij 4:9b. -/
structure Art4_9b_Situatie where
  soort : Ballonsoort
  vulling : Vulling
  laatOp : Bool := true
  inBuitenlucht : Bool := true
  verbondenMetAardoppervlak : Bool := false
  /-- Lid 3: het gaat om een (lucht)vaartuig in de zin van de Wet luchtvaart. -/
  luchtvaartuig : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:9b lid 1: "door middel van helium of enig ander gas dat lichter dan lucht is".
Of **warme lucht** daaronder valt, zegt de tekst niet: we maken het een parameter. -/
def art4_9b_lid1_lichterDanLucht (warmeLuchtTelt : Bool) : Vulling → Bool
  | .helium | .anderLichtGas => true
  | .warmeLucht => warmeLuchtTelt
  | .lucht => false

/-- APV 4:9b lid 1–3: overtreding van het verbod om ballonnen op te laten. -/
def art4_9b_overtreding (warmeLuchtTelt : Bool) (s : Art4_9b_Situatie) : Bool :=
  s.laatOp && art4_9b_lid1_lichterDanLucht warmeLuchtTelt s.vulling && s.inBuitenlucht &&
    !s.verbondenMetAardoppervlak && !s.luchtvaartuig

/-- Lid 2 noemt wensballon en lampion uitdrukkelijk als ballon, maar die stijgen
meestal op met warme lucht. Bij een strikte lezing van lid 1 ("gas lichter dan lucht") is het
oplaten van een wensballon dan **niet** verboden; alleen bij de ruime lezing wel. -/
theorem art4_9b_wensballon_hangt_af_van_lezing :
    art4_9b_overtreding false { soort := .wens, vulling := .warmeLucht } = false ∧
    art4_9b_overtreding true { soort := .wens, vulling := .warmeLucht } = true := by decide

/-- Een heliumballon aan een touwtje is nooit verboden. -/
theorem art4_9b_verbonden_toegestaan (w : Bool) (s : Art4_9b_Situatie)
    (h : s.verbondenMetAardoppervlak = true) : art4_9b_overtreding w s = false := by
  simp [art4_9b_overtreding, h]

/-! ## 4:10 Definities (houtopstanden) -/

/-- Soort beplanting. -/
inductive Beplanting where
  | boom | houtwal | struik
  deriving DecidableEq, Repr

/-- Een boom, houtwal of struik. -/
structure Gewas where
  soort : Beplanting
  /-- Stamdiameter in centimeters, gemeten op 130 cm boven het maaiveld. -/
  stamdiameterCm : Nat := 0
  /-- Door het college als waardevol aangewezen (4:10 lid 3). -/
  aangewezenWaardevol : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:10 lid 1 onder a: "een boom met een stamdiameter van 70 centimeter of meer, gemeten
op 130 centimeter boven het maaiveld". -/
def art4_10_lid1a (g : Gewas) : Bool := g.soort == .boom && decide (70 ≤ g.stamdiameterCm)

/-- APV 4:10 lid 1 onder b (met lid 3): een als waardevol aangewezen boom, houtwal of struik. -/
def art4_10_lid1b (g : Gewas) : Bool := g.aangewezenWaardevol

def art4_10_lid3_aanwijzingsorgaan : Bestuursorgaan := .college

/-- APV 4:10 lid 1: houtopstand. -/
def art4_10_lid1_houtopstand (g : Gewas) : Bool := art4_10_lid1a g || art4_10_lid1b g

/-- Een houtwal of struik is alleen een houtopstand als het college hem als waardevol heeft
aangewezen; de diameter speelt dan geen rol. -/
theorem art4_10_houtwal_alleen_door_aanwijzing (g : Gewas) (h : g.soort ≠ .boom) :
    art4_10_lid1_houtopstand g = g.aangewezenWaardevol := by
  cases hs : g.soort <;> simp_all [art4_10_lid1_houtopstand, art4_10_lid1a, art4_10_lid1b]

/-- Grenswaarde: 70 cm telt mee, 69 cm niet. -/
example : art4_10_lid1_houtopstand { soort := .boom, stamdiameterCm := 70 } = true := by decide
example : art4_10_lid1_houtopstand { soort := .boom, stamdiameterCm := 69 } = false := by decide

/-- Handelingen aan een houtopstand. -/
inductive Handeling where
  | kappen | rooien | verplanten | knotten | kandelaberen
  /-- een handeling die de dood of ernstige beschadiging of ontsiering ten gevolge kan hebben -/
  | ernstigBeschadigen
  /-- gewoon onderhoudssnoei zonder zulke gevolgen -/
  | lichtSnoeien
  deriving DecidableEq, Repr

/-- APV 4:10 lid 2: "onder vellen mede verstaan: rooien, met inbegrip van verplanten, knotten,
kandelaberen, kandelaren, en het verrichten van handelingen die de dood of ernstige
beschadiging of ontsiering … ten gevolge kunnen hebben". "Kandelaberen" en "kandelaren" zijn
synoniemen. -/
def art4_10_lid2_vellen : Handeling → Bool
  | .lichtSnoeien => false
  | _ => true

/-! ## 4:11 Kappen houtopstand -/

/-- De waarden van 4:11 lid 2. -/
inductive Houtwaarde where
  | beeldbepalend | cultuurhistorisch | dendrologisch | ecologisch | monumentaal
  deriving DecidableEq, Repr

/-- Weigeringsgronden die in hoofdstuk 4 een rol spelen. -/
inductive Weigeringsgrond where
  /-- De algemene gronden van APV 1:8. -/
  | apv1_8 (b : H1.Belang)
  /-- 4:11 lid 2. -/
  | houtwaarde (w : Houtwaarde)
  /-- 4:18 lid 4 onder a. -/
  | natuurEnLandschap
  /-- 4:18 lid 4 onder b. -/
  | stadsgezicht
  deriving DecidableEq, Repr

/-- APV 4:11 lid 2: "In afwijking van artikel 1:8 kan de vergunning worden geweigerd op grond
van" de vijf waarden. Lezing: "in afwijking van" betekent dat **alleen** deze gronden
gelden, niet die van 1:8. -/
def art4_11_lid2_grond : Weigeringsgrond → Bool
  | .houtwaarde _ => true
  | _ => false

/-- APV 4:18 lid 4: "Onverminderd het bepaalde in artikel 1:8 kan de ontheffing worden
geweigerd in het belang van de bescherming van: a. natuur en landschap; of b. een
stadsgezicht." De gronden van 1:8 blijven dus gelden. -/
def art4_18_lid4_grond : Weigeringsgrond → Bool
  | .apv1_8 _ | .natuurEnLandschap | .stadsgezicht => true
  | .houtwaarde _ => false

/-- Door "in afwijking van" (4:11) tegenover "onverminderd" (4:18) kan een
kapvergunning niet om redenen van openbare veiligheid worden geweigerd, een
kampeerontheffing wel. -/
theorem art4_11_vs_art4_18_openbare_veiligheid :
    art4_11_lid2_grond (.apv1_8 .openbareVeiligheid) = false ∧
    art4_18_lid4_grond (.apv1_8 .openbareVeiligheid) = true := by decide

/-- Situatie bij 4:11. -/
structure Art4_11_Situatie where
  object : Gewas
  /-- De handeling die de betrokkene verricht of laat verrichten. -/
  handeling : Handeling
  vergunning : Bool := false
  /-- Lid 3 onder a: het vellen is noodzakelijk voor het onderhoud. -/
  noodzakelijkVoorOnderhoud : Bool := false
  /-- Lid 3 onder b: toestemming van de burgemeester (spoedeisend belang openbare orde of
  direct gevaar voor personen of goederen). -/
  toestemmingBurgemeester : Bool := false
  spoedeisendBelangOpenbareOrde : Bool := false
  directGevaarPersonenOfGoederen : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:11 lid 3: wanneer lid 1 niet van toepassing is. Onder a verwijst naar "de in
artikel 4:10, eerste lid, aanhef en onder b, bedoelde houtopstand" (de als waardevol
aangewezen houtopstand): die verwijzing bestaat en klopt. -/
def art4_11_lid3_uitgezonderd (s : Art4_11_Situatie) : Bool :=
  (art4_10_lid1b s.object && s.noodzakelijkVoorOnderhoud) ||
    (s.toestemmingBurgemeester && (s.spoedeisendBelangOpenbareOrde || s.directGevaarPersonenOfGoederen))

/-- APV 4:11 lid 1 (met 4:10 en lid 3): vellen of doen vellen zonder vergunning van het
bevoegd gezag. -/
def art4_11_overtreding (s : Art4_11_Situatie) : Bool :=
  art4_10_lid1_houtopstand s.object && art4_10_lid2_vellen s.handeling && !s.vergunning &&
    !art4_11_lid3_uitgezonderd s

/-- APV 4:11 lid 4: het bevoegd gezag kan herplant voorschrijven onder nader te stellen
voorwaarden. De bevoegdheid voor de betrokken activiteit volgt uit APV 1:1. -/
def art4_11_lid4_magHerplantOpleggen {Omgevingsvergunning : Type}
    (gezag : H1.art1_1_BevoegdGezag Omgevingsvergunning)
    (vergunning : Omgevingsvergunning) (orgaan : H1.Overheidsorgaan) : Prop :=
  orgaan = gezag.bevoegdGezag vergunning

/-- Een gewone boom (dunner dan 70 cm, niet aangewezen) mag zonder vergunning gekapt worden. -/
theorem art4_11_dunne_boom_vrij (s : Art4_11_Situatie) (hb : s.object.stamdiameterCm < 70)
    (ha : s.object.aangewezenWaardevol = false) : art4_11_overtreding s = false := by
  have : decide (70 ≤ s.object.stamdiameterCm) = false := by simp; omega
  simp [art4_11_overtreding, art4_10_lid1_houtopstand, art4_10_lid1a, art4_10_lid1b, ha, this]

/-- De onderhoudsuitzondering (lid 3 onder a) geldt alleen voor aangewezen
waardevolle houtopstand. Knotten van een dikke, niet-aangewezen boom voor onderhoud vereist
dus wél een vergunning, knotten van een aangewezen waardevolle boom niet. De zwaarder
beschermde categorie krijgt zo het lichtere regime. -/
theorem art4_11_onderhoud_paradox :
    art4_11_overtreding { object := { soort := .boom, stamdiameterCm := 80 },
                          handeling := .knotten, noodzakelijkVoorOnderhoud := true } = true ∧
    art4_11_overtreding { object := { soort := .boom, stamdiameterCm := 80,
                                      aangewezenWaardevol := true },
                          handeling := .knotten, noodzakelijkVoorOnderhoud := true } = false := by
  decide

/-! ## 4:12, 4:14, 4:16 (vervallen) -/

/-- APV 4:12 "Vergunning van rechtswege": **vervallen** (geen norm). -/
def art4_12_vervallen : Bool := true

/-- APV 4:14 "Stankoverlast door gebruik van meststoffen": **vervallen** (geen norm). -/
def art4_14_vervallen : Bool := true

/-- APV 4:16 "Vergunningsplicht lichtreclame": **vervallen** (geen norm). -/
def art4_16_vervallen : Bool := true

/-! ## 4:17 Kampeermiddel -/

/-- Een onderkomen of voertuig. -/
structure Onderkomen where
  grondgebonden : Bool := false
  isVoertuig : Bool := false
  /-- Motorvoertuig (voor 4:13 onder b). -/
  isMotorvoertuig : Bool := false
  /-- Bestemd of opgericht voor recreatief nachtverblijf. -/
  bestemdOfOpgericht : Bool := false
  /-- Feitelijk gebruikt voor recreatief nachtverblijf. -/
  gebruikt : Bool := false
  /-- Kan worden gebruikt voor recreatief nachtverblijf. -/
  kanWordenGebruikt : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:17: "een niet-grondgebonden onderkomen of voertuig, dat bestemd of opgericht is dan
wel gebruikt wordt of kan worden gebruikt voor recreatief nachtverblijf". -/
def art4_17_kampeermiddel (o : Onderkomen) : Bool :=
  !o.grondgebonden && (o.bestemdOfOpgericht || o.gebruikt || o.kanWordenGebruikt)

/-- "of kan worden gebruikt" maakt de definitie zeer ruim: een gewone personenauto
waarin je zou kunnen slapen is al een kampeermiddel. -/
theorem art4_17_personenauto_is_kampeermiddel :
    art4_17_kampeermiddel { isVoertuig := true, isMotorvoertuig := true,
                            kanWordenGebruikt := true } = true := by decide

/-! ## 4:13 Opslag voertuigen, vaartuigen, mest, afvalstoffen -/

/-- Wat er wordt opgeslagen of aanwezig is. -/
structure Art4_13_Voorwerp where
  /-- Onder a: onbruikbaar of aan de oorspronkelijke bestemming onttrokken voer- of vaartuig
  (of onderdeel). -/
  onbruikbaarVoerOfVaartuig : Bool := false
  /-- Het voorwerp als onderkomen/voertuig (voor onder b en c). -/
  onderkomen : Onderkomen := {}
  /-- Onder b: bromfiets (motorvoertuigen staan in `onderkomen.isMotorvoertuig`). -/
  isBromfiets : Bool := false
  /-- Losse onderdelen vallen zelfstandig onder onderdeel b respectievelijk c. -/
  onderdeelVanBromfietsOfMotorvoertuig : Bool := false
  onderdeelVanKampeermiddel : Bool := false
  /-- Onder c: voor verkoop, verhuur of een ander commercieel doel. -/
  commercieel : Bool := false
  /-- Onder d: mest, gier, vuil, kuilgras, loof, pulp, afbraakmateriaal, oude metalen. -/
  mestOfAfval : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:13 lid 1 onder a–d. Onder c verwijst naar "kampeermiddelen als bedoeld in artikel
4:17": die verwijzing bestaat; 4:17 definieert het begrip "in deze afdeling" (afd. 5), maar de
uitdrukkelijke verwijzing maakt het ook in afd. 4 bruikbaar. -/
def art4_13_lid1_categorie (v : Art4_13_Voorwerp) : Bool :=
  v.onbruikbaarVoerOfVaartuig ||
  (v.isBromfiets || v.onderkomen.isMotorvoertuig || v.onderdeelVanBromfietsOfMotorvoertuig) ||
  ((art4_17_kampeermiddel v.onderkomen || v.onderdeelVanKampeermiddel) && v.commercieel) ||
  v.mestOfAfval

/-- Situatie bij 4:13. -/
structure Art4_13_Situatie where
  voorwerp : Art4_13_Voorwerp
  opgeslagenGeplaatstOfAanwezig : Bool := true
  /-- Door het college aangewezen plaats. -/
  aangewezenPlaats : Bool
  /-- Buiten een inrichting in de zin van de (oude) Wet milieubeheer. -/
  buitenInrichting : Bool := true
  inOpenlucht : Bool := true
  plaats : H1.Plaats := {}
  /-- Lid 3: voorzien bij of krachtens Omgevingswet of Zuid-Hollandse Omgevingsverordening. -/
  voorzienBij : List Regeling := []
  deriving DecidableEq, Repr

/-- APV 4:13 lid 1 en 3: overtreding van het opslagverbod. -/
def art4_13_overtreding (s : Art4_13_Situatie) : Bool :=
  s.opgeslagenGeplaatstOfAanwezig && s.aangewezenPlaats && s.buitenInrichting &&
    (s.inOpenlucht || !decide (H1.art1_1_weg s.plaats)) &&
    art4_13_lid1_categorie s.voorwerp &&
    !(s.voorzienBij.any fun r => r == .omgevingswet || r == .zuidHollandseOmgevingsverordening)

/-- APV 4:13 lid 1–2. De nadere regels horen bij een aanwijzing van het college voor ten
minste één genoemd belang. De concrete regels komen uit het aanwijzingsbesluit. -/
def art4_13_lid2_magNadereRegelsStellen (orgaan : Bestuursorgaan)
    (bijAanwijzing uiterlijkAanzien overlast openbareGezondheid : Bool) : Prop :=
  orgaan =.college ∧ bijAanwijzing = true ∧ (uiterlijkAanzien || overlast || openbareGezondheid) = true

/-- Een caravan (geen motorvoertuig) voor eigen gebruik valt niet onder 4:13: onder c eist een
commercieel doel. -/
theorem art4_13_caravan_eigen_gebruik_toegestaan :
    art4_13_overtreding
      { voorwerp := { onderkomen := { isVoertuig := true, bestemdOfOpgericht := true } },
        aangewezenPlaats := true } = false := by decide

/-- Een camper is een motorvoertuig. Hij valt daardoor onder b, ook als hij voor
eigen gebruik staat: de beperking "voor een commercieel doel" van onder c werkt voor campers
niet. -/
theorem art4_13_camper_altijd_onder_b :
    art4_13_overtreding
      { voorwerp := { onderkomen := { isVoertuig := true, isMotorvoertuig := true,
                                      bestemdOfOpgericht := true } },
        aangewezenPlaats := true } = true := by decide

/-- Buiten een aangewezen plaats is opslag nooit in strijd met 4:13. -/
theorem art4_13_alleen_aangewezen (s : Art4_13_Situatie) (h : s.aangewezenPlaats = false) :
    art4_13_overtreding s = false := by
  simp [art4_13_overtreding, h]

/-! ## 4:15 Hinderlijke of gevaarlijke reclame -/

/-- APV 4:15 lid 1–2: handelsreclame op of aan een onroerende zaak waardoor het verkeer in
gevaar wordt gebracht of ernstige hinder voor de omgeving ontstaat, tenzij het
Activiteitenbesluit erin voorziet. -/
def art4_15_overtreding (reclame : H1.Aanprijzing) (opOfAanOnroerendeZaak
    doorOpschriftAankondigingOfAfbeelding verkeersgevaar ernstigeHinder
    voorzienBijActiviteitenbesluit : Bool) : Prop :=
  H1.art1_1_handelsreclame reclame ∧ opOfAanOnroerendeZaak = true ∧
    doorOpschriftAankondigingOfAfbeelding = true ∧ (verkeersgevaar || ernstigeHinder) = true ∧
    voorzienBijActiviteitenbesluit = false

/-! ## 4:18 en 4:19 Kamperen buiten kampeerterreinen -/

/-- Situatie bij 4:18. -/
structure Art4_18_Situatie where
  middel : Onderkomen
  /-- Geplaatst (of geplaatst gehouden) ten behoeve van recreatief nachtverblijf. -/
  voorRecreatiefNachtverblijf : Bool := true
  /-- Op een kampeerterrein dat als zodanig in het omgevingsplan is bestemd. -/
  opKampeerterrein : Bool := false
  /-- Lid 2: geplaatst voor eigen gebruik door de rechthebbende op het terrein. -/
  eigenGebruikRechthebbende : Bool := false
  /-- Lid 3: ontheffing van het college. -/
  ontheffing : Bool := false
  /-- 4:19 lid 1: door het college aangewezen plaats. -/
  aangewezenKampeerplaats : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:18 lid 2 gebruikt de rechtsgrond uit APV 1:1 voor het terrein in kwestie. -/
def art4_18_lid2_eigenGebruik {Persoon Terrein : Type}
    (zeggenschap : List (H1.Zeggenschap Persoon Terrein)) (persoon : Persoon)
    (terrein : Terrein) (voorEigenGebruik : Bool) : Prop :=
  voorEigenGebruik = true ∧ H1.art1_1_rechthebbende zeggenschap persoon terrein

/-- APV 4:19 lid 1: "Artikel 4:18, eerste lid, is niet van toepassing op door het college
aangewezen plaatsen." (Verwijzing bestaat en klopt.) -/
def art4_19_lid1_uitgezonderd (s : Art4_18_Situatie) : Bool := s.aangewezenKampeerplaats

/-- APV 4:18 lid 1–3 met 4:19 lid 1: overtreding van het kampeerverbod. -/
def art4_18_overtreding (s : Art4_18_Situatie) : Bool :=
  art4_17_kampeermiddel s.middel && s.voorRecreatiefNachtverblijf && !s.opKampeerterrein &&
    !s.eigenGebruikRechthebbende && !s.ontheffing && !art4_19_lid1_uitgezonderd s

/-- APV 4:19 lid 2: het college kan nadere regels stellen "ter bescherming van de belangen
genoemd in artikel 4:18, vierde lid". Die verwijzing bestaat en wijst precies natuur en
landschap en stadsgezicht aan (niet de 1:8-belangen, die 4:18 lid 4 "onverminderd" laat). -/
def art4_19_lid2_belang : Weigeringsgrond → Bool
  | .natuurEnLandschap | .stadsgezicht => true
  | _ => false

/-- APV 4:18 lid 4 neemt ook de algemene indieningsgrond uit APV 1:8 lid 2 mee. -/
def art4_18_lid4_magOntheffingWeigeren (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (beschermtNatuurEnLandschap beschermtStadsgezicht : Bool) : Prop :=
  H1.Art1_8_Grond a o ∨ (beschermtNatuurEnLandschap || beschermtStadsgezicht) = true

/-- APV 4:19 lid 2: het college kan bij de aanwijzing regels stellen voor de genoemde belangen. -/
def art4_19_lid2_magNadereRegelsStellen (orgaan : Bestuursorgaan)
    (bijAanwijzing : Bool) (grond : Weigeringsgrond) : Prop :=
  orgaan =.college ∧ bijAanwijzing = true ∧ art4_19_lid2_belang grond = true

/-- De belangen van 4:19 lid 2 zijn deelverzameling van de weigeringsgronden van 4:18 lid 4. -/
theorem art4_19_lid2_binnen_art4_18_lid4 (g : Weigeringsgrond) :
    art4_19_lid2_belang g = true → art4_18_lid4_grond g = true := by
  cases g <;> simp [art4_19_lid2_belang, art4_18_lid4_grond]

/-- Een tent in de eigen tuin voor eigen gebruik is toegestaan (lid 2). -/
theorem art4_18_eigen_tuin :
    art4_18_overtreding { middel := { bestemdOfOpgericht := true },
                          eigenGebruikRechthebbende := true } = false := by decide

/-- Elk van de uitzonderingen (kampeerterrein, eigen gebruik, ontheffing, aanwijzing) sluit
een overtreding uit. -/
theorem art4_18_uitzonderingen (s : Art4_18_Situatie)
    (h : s.opKampeerterrein || s.eigenGebruikRechthebbende || s.ontheffing ||
      s.aangewezenKampeerplaats) : art4_18_overtreding s = false := by
  simp only [Bool.or_eq_true] at h
  rcases h with ((ht | he) | ho) | ha <;>
    simp [art4_18_overtreding, art4_19_lid1_uitgezonderd, *]

/-- Slapen in een geparkeerde personenauto buiten een kampeerterrein valt onder 4:18
(gevolg van de ruime definitie in 4:17, ). -/
theorem art4_18_slapen_in_auto :
    art4_18_overtreding
      { middel := { isVoertuig := true, isMotorvoertuig := true, kanWordenGebruikt := true,
                    gebruikt := true } } = true := by decide

/-
Kruisverwijzingen in 4:6–4:19 (gecontroleerd):
* 4:11 lid 2 → 1:8: bestaat (H1). "In afwijking van" tegenover 4:18 lid 4 "onverminderd".
* 4:11 lid 3 onder a → "artikel 4:10, eerste lid, aanhef en onder b": bestaat, klopt.
* 4:13 lid 1 onder c → 4:17: bestaat, klopt.
* 4:19 lid 1 → 4:18 lid 1: bestaat, klopt. 4:19 lid 2 → 4:18 lid 4: bestaat, klopt.
* 4:18 lid 4 → 1:8: bestaat.
* 4:6c → art. 1 RVV 1990, trefwoord "vrachtauto"; de APV-verwijzing "onder a" is verouderd.
* 4:9b lid 3 → "vaartuigen als bedoeld in de Wet luchtvaart": de Wet luchtvaart spreekt van
  *luchtvaartuigen*.
-/

end Apv.H4
