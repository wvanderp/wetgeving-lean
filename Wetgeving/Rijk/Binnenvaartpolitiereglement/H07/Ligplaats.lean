import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H05.Verkeerstekens
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H06.KunstwerkenSlechtZicht

/-!
# Binnenvaartpolitiereglement, hoofdstuk 7: ligplaats nemen

Bron en keuzes: zie `H01/Begrippen`. "Ligplaats nemen" is ankeren of meren (art. 7.02, kop).
Een teken geldt "aan de zijde van de vaarweg waar het is aangebracht"; de feiten zeggen of het
schip aan die zijde ligt.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Art. 7.01: algemene beginselen -/

/-- Art. 7.01 lid 1–4. -/
@[artikel "7.01"]
structure Art7_01_Feiten where
  /-- Lid 1: de scheepvaart wordt belemmerd (schip of drijvend voorwerp). -/
  belemmertScheepvaart : Bool
  /-- Lid 2: een drijvende inrichting laat het vaarwater niet vrij. -/
  vaarwaterNietVrij : Bool := false
  /-- Lid 3: zo verankerd of gemeerd dat verandering van positie (wind, stroom, waterstand,
  zuiging, golfslag) geen gevaar, hinder of schade kan geven. -/
  deugdelijkVastgemaakt : Bool
  /-- Lid 4: onnodig waterbeweging met kans op gevaar of schade, zonder toestemming. -/
  onnodigeWaterbeweging : Bool := false
  toestemmingWaterbeweging : Bool := false
  deriving DecidableEq, Repr

@[artikel "7.01"]
def art7_01_overtreding (f : Art7_01_Feiten) : Bool :=
  f.belemmertScheepvaart || f.vaarwaterNietVrij || !f.deugdelijkVastgemaakt ||
    (f.onnodigeWaterbeweging && !f.toestemmingWaterbeweging)

/-- Art. 7.01 lid 5: een niet-vrijvarende veerpont buiten dienst ligt op de aangewezen plaats, of
anders zo dat het vaarwater vrij blijft, en is niet langer in het vaarwater dan voor de dienst
nodig. -/
@[artikel "7.01" 5]
def art7_01_lid5_nageleefd (buitenDienst opAangewezenPlaats plaatsAangewezen vaarwaterVrij
    langerDanNodig : Bool) : Bool :=
  (!buitenDienst || (if plaatsAangewezen then opAangewezenPlaats else vaarwaterVrij)) &&
    !langerDanNodig

/-- **Is er een plaats aangewezen, dan is een vrij vaarwater niet genoeg**: de pont moet op die plaats liggen. Alleen zonder aanwijzing mag hij elders liggen (lid 5). -/
theorem art7_01_lid5_aanwijzingGaatVoor :
    art7_01_lid5_nageleefd true false true true false = false ∧ art7_01_lid5_nageleefd true false false true false = true ∧
      art7_01_lid5_nageleefd true true true false false = true := by decide

/-! ## Art. 7.02: verboden ligplaatsen -/

/-- Art. 7.02 lid 1 onder a–k: de plaatsen waar geen ligplaats mag worden genomen. -/
@[artikel "7.02" 1]
inductive VerbodenLigplaats where
  /-- a: bij algemene regeling of bekendmaking verboden. -/
  | algemeneRegeling
  /-- b: aangewezen door de bevoegde autoriteit. -/
  | aangewezen
  /-- c: A.5, aan de zijde van het teken. -/
  | tekenA5
  /-- d: onder een brug of hoogspanningslijn. -/
  | onderBrugOfHoogspanningslijn
  /-- e: in of nabij een engte, of waar door het stilliggen een engte zou ontstaan. -/
  | engte
  /-- f: bij de uitmonding van een andere vaarweg of haven. -/
  | uitmonding
  /-- g: in het traject van een veerpont. -/
  | veerponttraject
  /-- h: in de route van schepen naar of van een aanlegplaats. -/
  | routeAanlegplaats
  /-- i: op een keerplaats (E.8). -/
  | keerplaats
  /-- j: evenwijdig aan een schip met het bord van art. 3.33, binnen de aangegeven afstand. -/
  | bord3_33 (afstand toegestaan : Meter)
  /-- k: A.5.1, binnen de op het teken aangegeven afstand. -/
  | tekenA5_1 (afstand toegestaan : Meter)
  deriving DecidableEq, Repr

/-- Of de plaats daadwerkelijk verboden is (bij j en k: binnen de afstand). -/
def VerbodenLigplaats.geldt : VerbodenLigplaats → Bool
  | .bord3_33 a t | .tekenA5_1 a t => decide (a < t)
  | _ => true

/-- Art. 7.02 lid 2, 7.05 en 7.06: een bijzondere ligplaats (E.5–E.7). -/
@[artikel "7.02" 2]
inductive BijzondereLigplaats where
  /-- 7.05 lid 1: E.5, aan de zijde van het teken. -/
  | E5
  /-- 7.05 lid 2: E.5.1, binnen de aangegeven breedte vanaf het teken. -/
  | E5_1 (afstand breedte : Meter)
  /-- 7.05 lid 3: E.5.2, tussen de twee aangegeven afstanden. -/
  | E5_2 (afstand van tot : Meter)
  /-- 7.05 lid 5: E.5.3, ten hoogste het aangegeven aantal schepen langszij. -/
  | E5_3 (aantalNa maximum : Nat)
  /-- 7.06: E.5.4–E.5.15, voor een categorie naar de blauwe tekens en duwvaart. -/
  | E5_categorie (duwvaart : Option Bool) (blauw : Nat)
  /-- 7.03 lid 2: E.6, ankeren. -/
  | E6
  /-- 7.03 lid 3: E.6.1, spudpalen. -/
  | E6_1
  /-- 7.04 lid 2: E.7, meren. -/
  | E7
  deriving DecidableEq, Repr

/-- Art. 7.05 en 7.06 lid 1: het schip past op de bijzondere ligplaats. Bij E.5.4–E.5.15 geeft
`duwvaart` aan voor welke vaart het teken is (`some true` duwvaart, `some false` andere schepen,
`none` beide) en `blauw` het aantal blauwe kegels of lichten. -/
@[artikel "7.05"]
def BijzondereLigplaats.toegestaan (schipIsDuwvaart : Bool) (schipBlauw : Nat) :
    BijzondereLigplaats → Bool
  | .E5 | .E6 | .E6_1 | .E7 => true
  | .E5_1 a b => decide (a ≤ b)
  | .E5_2 a v t => decide (v ≤ a ∧ a ≤ t)
  | .E5_3 n m => decide (n ≤ m)
  | .E5_categorie d b => (d.map (· == schipIsDuwvaart)).getD true && b == schipBlauw

/-- Bijlage 7: het teken van een categorie-ligplaats. E.5.4–E.5.7 voor duwvaart met 0–3 blauwe
tekens, E.5.8–E.5.11 voor andere schepen, E.5.12–E.5.15 voor beide. -/
def BijzondereLigplaats.categorieteken (duwvaart : Option Bool) (blauw : Nat) : String :=
  let basis := match duwvaart with | some true => 4 | some false => 8 | none => 12
  "E.5." ++ toString (basis + min blauw 3)

theorem categorieteken_voorbeelden :
    BijzondereLigplaats.categorieteken (some true) 0 = "E.5.4" ∧
      BijzondereLigplaats.categorieteken none 3 = "E.5.15" := by decide

/-- Art. 7.02 lid 1 en 2: ligplaats nemen is verboden. Lid 2: op een deel waar het verboden is
(onder a–k), mag het toch op een bijzondere ligplaats (E.5–E.7, met art. 7.03–7.06).
**Interpretatie:** de bijzondere ligplaats heft alle verboden van lid 1 op, ook die onder d–k. -/
@[artikel "7.02"]
def art7_02_overtreding (verboden : List VerbodenLigplaats) (bijzonder : Option BijzondereLigplaats)
    (schipIsDuwvaart : Bool) (schipBlauw : Nat) : Bool :=
  verboden.any VerbodenLigplaats.geldt &&
    !(bijzonder.map (BijzondereLigplaats.toegestaan schipIsDuwvaart schipBlauw)).getD false

/-- Bevinding: lid 2 laat een bijzondere ligplaats letterlijk ook voorgaan op de verboden onder d
(onder een brug) en g (in het traject van een veerpont). Een E.5-bord onder een brug maakt
ligplaats nemen daar dus toegestaan. -/
theorem art7_02_lid2_onderBrug :
    art7_02_overtreding [.onderBrugOfHoogspanningslijn] (some .E5) false 0 = false := rfl

/-- Art. 7.02 lid 3: wie noodgedwongen op een verboden plaats ligt, meldt dat onverwijld aan de
dichtstbijzijnde bevoegde autoriteit. -/
@[artikel "7.02" 3]
def art7_02_lid3_meldplicht (noodgedwongen opVerbodenPlaats : Bool) : Option Meldplicht :=
  if noodgedwongen && opVerbodenPlaats then some .noodgedwongenLigplaats else none

/-- **Wie in nood op een verboden plaats ligt, meldt dat; op een bijzondere ligplaats hoeft het niet**, want daar is liggen niet verboden (lid 2). -/
theorem art7_02_lid3_melden (v : VerbodenLigplaats) (h : v.geldt = true) (duw : Bool) (n : Nat) :
    art7_02_lid3_meldplicht true (art7_02_overtreding [v] none duw n) = some .noodgedwongenLigplaats ∧
      art7_02_lid3_meldplicht true (art7_02_overtreding [v] (some .E5) duw n) = none := by
  simp [art7_02_lid3_meldplicht, art7_02_overtreding, h, BijzondereLigplaats.toegestaan]

/-! ## Art. 7.03 en 7.04: ankeren, spudpalen en meren -/

/-- Art. 7.03: ankeren en spudpalen. Lid 1: verboden waar een algemene regeling dat verbiedt
(onder a) of bij A.6 (onder b). Lid 2 en 3: bij een algemeen verbod (onder a) toch toegestaan bij
E.6 (ankeren) of E.6.1 (spudpalen). -/
@[artikel "7.03"]
def art7_03_overtreding (spudpalen algemeenVerbod tekenA6 tekenE6 tekenE6_1 : Bool) : Bool :=
  tekenA6 || (algemeenVerbod && !(if spudpalen then tekenE6_1 else tekenE6))

/-- Bevinding: E.6 en E.6.1 heffen alleen het verbod onder a (algemene regeling) op, niet het
verbod van A.6. Staan A.6 en E.6 aan dezelfde zijde, dan is ankeren verboden. -/
theorem art7_03_A6_E6 : art7_03_overtreding false false true true false = true := rfl

/-- Art. 7.04 lid 1 en 2: meren is verboden bij een algemene regeling of bekendmaking, of bij
A.7; bij een verbod toegestaan bij E.7. Lid 3: niet meren of verhalen aan voorwerpen die daar
niet voor bestemd zijn. -/
@[artikel "7.04"]
def art7_04_overtreding (algemeenVerbod tekenA7 tekenE7 nietBestemdVoorwerp : Bool) : Bool :=
  ((algemeenVerbod || tekenA7) && !tekenE7) || nietBestemdVoorwerp

/-- Bevinding: anders dan bij ankeren (7.03) heft E.7 bij meren ook het verbod van A.7 op (lid 2:
"op een gedeelte van de vaarweg, waar meren is verboden"). -/
theorem art7_04_A7_E7 : art7_04_overtreding false true true false = false := rfl

/-! ## Art. 7.06: gereserveerde ligplaatsen -/

/-- Art. 7.06 lid 2: op een bijzondere ligplaats liggen schepen, tenzij anders voorgeschreven,
langszij van elkaar en zo dicht mogelijk bij de oever aan de zijde van het teken. -/
@[artikel "7.06" 2]
def art7_06_lid2_nageleefd (andereVoorschriften langszijEnBijOever : Bool) : Bool :=
  andereVoorschriften || langszijEnBijOever

/-! ## Art. 7.06a: walstroom -/

/-- Art. 7.06a: feiten over een stilliggend schip op een ligplaats met het teken B.12. -/
@[artikel "7.06a"]
structure Art7_06a_Feiten where
  /-- Lid 1: het teken op de ligplaats. -/
  teken : Option Verkeersteken
  /-- Lid 1: er is een walstroomaansluiting, beschikbaar en bedrijfsklaar. -/
  aansluitingBedrijfsklaar : Bool
  /-- Lid 2: een wit bord onder B.12 maakt voor dit schip een uitzondering. -/
  uitzonderingOnderbord : Bool := false
  /-- Lid 3: de eigen energievoorziening geeft geen geluid, schadelijke gassen of luchtverontreinigende deeltjes. -/
  eigenEnergieStilEnSchoon : Bool := false
  /-- Lid 1: aangesloten, en de volledige behoefte komt uit de walstroom. -/
  volledigOpWalstroom : Bool
  deriving DecidableEq, Repr

/-- Art. 7.06a lid 1–3: het schip gebruikt ten onrechte geen walstroom. -/
@[artikel "7.06a"]
def art7_06a_overtreding (f : Art7_06a_Feiten) : Bool :=
  f.teken == teken? "B.12" && f.aansluitingBedrijfsklaar && !f.uitzonderingOnderbord && !f.eigenEnergieStilEnSchoon && !f.volledigOpWalstroom

/-- **Alleen het nieuwe teken B.12 verplicht tot walstroom.** Eerst stond er vaak een bord E.25, maar dat is een aanwijzingsteken: art. 5.01 geeft daar geen
plicht aan. B.12 is een gebod. -/
theorem art7_06a_B12_E25 (f : Art7_06a_Feiten) :
    (teken? "B.12").map (art5_01_moetGevolgGeven ·.groep.strekking) = some true ∧
      (teken? "E.25").map (art5_01_moetGevolgGeven ·.groep.strekking) = some false ∧
      art7_06a_overtreding { f with teken := teken? "E.25" } = false := by
  refine ⟨by decide, by decide, ?_⟩
  have : (teken? "E.25" == teken? "B.12") = false := by decide
  simp [art7_06a_overtreding, this]

/-- Een stille batterij aan boord volstaat; een generator niet. Is de walkast kapot, dan mag de generator aan. -/
theorem art7_06a_generator :
    let f : Art7_06a_Feiten := { teken := teken? "B.12", aansluitingBedrijfsklaar := true, volledigOpWalstroom := false }
    art7_06a_overtreding f = true ∧ art7_06a_overtreding { f with eigenEnergieStilEnSchoon := true } = false ∧
      art7_06a_overtreding { f with aansluitingBedrijfsklaar := false } = false := by decide

/-! ## Art. 7.07: afstand tot schepen met gevaarlijke stoffen -/

/-- Art. 7.07 lid 1: de minimumafstand in meters tot een schip met 1, 2 of 3 blauwe tekens. -/
@[artikel "7.07" 1]
def art7_07_lid1_afstand : Nat → Meter
  | 0 => 0
  | 1 => 10
  | 2 => 50
  | _ => 100

/-- De afstand neemt toe met het aantal blauwe tekens. -/
theorem art7_07_monotoon : art7_07_lid1_afstand 1 < art7_07_lid1_afstand 2 ∧
    art7_07_lid1_afstand 2 < art7_07_lid1_afstand 3 := by decide

/-- Een schip, duwstel of gekoppeld samenstel dat ligplaats neemt of al ligt. -/
@[artikel "7.07"]
structure Liggend where
  /-- Het aantal blauwe tekens (art. 3.14). -/
  blauw : Nat := 0
  /-- Lid 2 onder b: het certificaat van goedkeuring, en het voldoet aan de eisen voor een schip met één teken. -/
  certificaat : Bool := false
  /-- Lid 3: patrouillevaartuig (art. 8 lid 3 van bijlage 3.9 Binnenvaartregeling). -/
  patrouille : Bool := false
  /-- Lid 4: van een categorie die bij ministeriële regeling is aangewezen. Dat is de Regeling gemengd afmeren. -/
  aangewezenCategorie : Bool := false
  deriving DecidableEq, Repr

/-- Lid 2 en 3: tussen het schip met de tekens (`drager`) en `ander` geldt geen afstand. -/
@[artikel "7.07" 2, artikel "7.07" 3]
def art7_07_lid2_3_vrij (drager ander : Liggend) : Bool :=
  (drager.blauw == 1 && (ander.blauw == 1 || ander.certificaat)) || ander.patrouille

/-- Art. 7.07 lid 1–4 en 6: de afstand die `eigen` tot `ander` in acht neemt. Lid 1 kijkt naar de tekens van het andere schip, lid 6 "van overeenkomstige
toepassing" naar de eigen tekens. Lid 4 heft de afstand bij één en twee tekens op voor een schip van een aangewezen categorie, op een ligplaats die
daarvoor is aangewezen. -/
@[artikel "7.07"]
def art7_07_afstand (aangewezenLigplaats : Bool) (eigen ander : Liggend) : Meter :=
  let nodig (drager bezoeker : Liggend) : Meter :=
    if art7_07_lid2_3_vrij drager bezoeker || (aangewezenLigplaats && eigen.aangewezenCategorie && decide (drager.blauw ≤ 2)) then 0
    else art7_07_lid1_afstand drager.blauw
  max (nodig ander eigen) (nodig eigen ander)

/-- Art. 7.07: `eigen` ligt te dicht bij `ander`. Lid 7: buiten de aangewezen ligplaatsen kan de bevoegde autoriteit een kleinere afstand toestaan. -/
@[artikel "7.07"]
def art7_07_overtreding (aangewezenLigplaats : Bool) (eigen ander : Liggend) (a : Meter) (toegestaneAfstand : Option Meter) : Bool :=
  let eis := art7_07_afstand aangewezenLigplaats eigen ander
  decide (a < if aangewezenLigplaats then eis else toegestaneAfstand.getD eis)

vereist RegelingGemengdAfmeren art "2" lid 1 voor art7_07_overtreding omdat "lid 4: de aangewezen categorieën schepen"

/-- Twee tankschepen met één blauwe kegel mogen naast elkaar liggen. -/
example : art7_07_overtreding false { blauw := 1 } { blauw := 1 } 0 none = false := rfl

/-- Een jacht mag niet op 30 m van een schip met twee blauwe kegels ligplaats nemen, en dat schip niet op 30 m van het jacht. -/
theorem art7_07_lid6_omgekeerd :
    art7_07_overtreding false {} { blauw := 2 } 30 none = true ∧ art7_07_overtreding false { blauw := 2 } {} 30 none = true := by decide

/-- **Gemengd afmeren mag alleen als beide schepen eraan mogen meedoen.** Liggen een schip met twee kegels en een vrachtschip op een aangewezen ligplaats
tegen elkaar aan en overtreedt geen van beide de regel, dan horen ze beide tot een aangewezen categorie. -/
theorem art7_07_beideAangewezen (x y : Liggend) (hx : x.blauw = 2) (hq : y.patrouille = false)
    (h : art7_07_overtreding true x y 0 none = false ∧ art7_07_overtreding true y x 0 none = false) :
    x.aangewezenCategorie = true ∧ y.aangewezenCategorie = true := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · cases hc : x.aangewezenCategorie with
    | true => rfl
    | false =>
      simp [art7_07_overtreding, art7_07_afstand, art7_07_lid2_3_vrij, art7_07_lid1_afstand, hx, hq, hc] at h1
  · cases hc : y.aangewezenCategorie with
    | true => rfl
    | false =>
      simp [art7_07_overtreding, art7_07_afstand, art7_07_lid2_3_vrij, art7_07_lid1_afstand, hx, hq, hc] at h2

/-- **Bij drie blauwe tekens blijft het 100 m**, ook op een ligplaats voor gemengd afmeren; alleen een patrouillevaartuig mag dichterbij. -/
theorem art7_07_drieTekens (l : Bool) (eigen ander : Liggend) (h : ander.blauw = 3) (hp : eigen.patrouille = false) :
    100 ≤ art7_07_afstand l eigen ander := by
  simp only [art7_07_afstand, art7_07_lid2_3_vrij, h, hp]
  exact Nat.le_trans (by simp [art7_07_lid1_afstand]) (Nat.le_max_left ..)

/-- **Bij een sluis en op een ligplaats geldt dezelfde afstand.** Op de wachtplaats van een sluis (art. 6.28 lid 11) houdt een schip evenveel afstand tot
gevaarlijke stoffen als op een gewone ligplaats: 10, 50 of 100 meter. Tot juli 2025 noemde art. 6.28 bij de wachtplaats alleen de 10 meter. In de sluis zelf
is dat nog steeds zo. -/
theorem art7_07_art6_28_zelfdeAfstand :
    (∀ n, art6_28_lid11_afstand .wachtplaats n = art7_07_lid1_afstand n) ∧ [1, 2, 3].map art7_07_lid1_afstand = [10, 50, 100] ∧
      art6_28_lid11_afstand .inSluis 1 = 10 := by
  refine ⟨fun n => ?_, by decide, by decide⟩
  match n with
  | 0 | 1 | 2 => rfl
  | n + 3 => rfl

/-! Bevindingen bij art. 7.07. Lid 2 onder b noemt het certificaat nog "ADN, nr. 8.1.8.1"; art. 3.14 lid 7 is in 2025 aangepast aan de verplaatsing in het
ADN ("nr. 1.16.1.1.1"), art. 7.07 niet. En lid 7 laat kleinere afstanden toe op "andere ligplaatsen dan bedoeld in het vierde en zesde lid", maar lid 6 gaat
niet over ligplaatsen. Het model leest lid 7 als: overal buiten de ligplaatsen van lid 4. -/

/-! ## Art. 7.08: bewaking en toezicht -/

/-- Wie er bij een stilliggend schip moet zijn. -/
@[artikel "7.08" 1]
inductive Art7_08_Plicht where
  | wachtsman | toezicht | geen
  deriving DecidableEq, Repr

/-- Art. 7.08 lid 3: een stilliggend schip dat het LNG-kenteken van art. 2.06 voert. -/
@[artikel "7.08" 3]
structure Art7_08_Lng where
  /-- Onder a, omgekeerd: aan boord wordt LNG als brandstof verbruikt. -/
  verbruiktLng : Bool
  /-- Onder b: de operationele gegevens van de installatie worden op afstand uitgelezen. -/
  opAfstandUitgelezen : Bool
  /-- Onder c: iemand die zo nodig snel kan ingrijpen, houdt toezicht. -/
  toezicht : Bool
  /-- Lid 5: ontheffing of vrijstelling. -/
  ontheffing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7.08 lid 3 en 5: er moet voortdurend een ter zake kundige wachtsman aan boord zijn. Lid 4: dat is een bemanningslid met een
kwalificatiecertificaat volgens art. 15.02 van het Reglement betreffende het Scheepvaartpersoneel op de Rijn. -/
@[artikel "7.08" 3, artikel "7.08" 5]
def art7_08_lid3_wachtsman (l : Art7_08_Lng) : Bool := !l.ontheffing && !(!l.verbruiktLng && l.opAfstandUitgelezen && l.toezicht)

/-- Art. 7.08 lid 1: een stilliggend schip met stoffen van ADN 7.1.5.0.1 of 7.2.5.0.2 (of nog niet
ontgast) staat onder een voortdurend aan boord aanwezige deskundige wachtsman, behalve in een haven
met vrijstelling of ontheffing. Lid 2: een ander stilliggend schip zonder schipper staat onder
toezicht van iemand die snel kan ingrijpen, tenzij vrijstelling of gedogen; ook voor drijvende
voorwerpen en inrichtingen. Lid 3: zie `art7_08_lid3_wachtsman`. -/
@[artikel "7.08"]
def art7_08_plicht (gevaarlijkeLading inHavenMetVrijstelling heeftSchipper
    vrijstellingOfGedogen : Bool) (lng : Option Art7_08_Lng := none) : Art7_08_Plicht :=
  if (gevaarlijkeLading && !inHavenMetVrijstelling) || lng.any art7_08_lid3_wachtsman then .wachtsman
  else if !heeftSchipper && !vrijstellingOfGedogen then .toezicht
  else .geen

/-- Bevinding: een schip met gevaarlijke lading dat in een haven vrijstelling van de wachtsman
heeft, valt onder lid 2 ("een ander stilliggend schip"): zonder schipper is dan toezicht nodig. -/
theorem art7_08_vrijstellingHaven : art7_08_plicht true true false false = .toezicht := rfl

/-- **Zolang de motor of generator op LNG draait, blijft er een wachtsman aan boord**, wat de haven ook over gevaarlijke lading of toezicht heeft
vrijgesteld. Alleen een ontheffing op grond van lid 5 helpt. -/
theorem art7_08_lngWachtsman (g h s v : Bool) (l : Art7_08_Lng) (hv : l.verbruiktLng = true) (ho : l.ontheffing = false) :
    art7_08_plicht g h s v (some l) = .wachtsman := by
  simp [art7_08_plicht, art7_08_lid3_wachtsman, hv, ho]

/-- Staat de installatie uit, dan moeten uitlezen op afstand én toezicht beide geregeld zijn; één van de twee is niet genoeg. -/
theorem art7_08_lngUit :
    art7_08_lid3_wachtsman ⟨false, true, true, false⟩ = false ∧ art7_08_lid3_wachtsman ⟨false, false, true, false⟩ = true ∧
      art7_08_lid3_wachtsman ⟨false, true, false, false⟩ = true := by decide

/-! ## Art. 7.09–7.11: verdraagzaamheid tussen liggende schepen -/

/-- Art. 7.09: een aan een aanlegplaats gemeerd schip gedoogt dat een ander langszij komt, vastmaakt
en eroverheen gemeenschap met de wal heeft, anders dan om te laden of te lossen. -/
@[artikel "7.09"]
def art7_09_moetGedogen (voorLadenOfLossen : Bool) : Bool := !voorLadenOfLossen

/-- Art. 7.10: bij langszij liggende schepen verleent elk medewerking aan vertrekken, verhalen of
ruimte maken voor overslag. Art. 7.11: een gemeerd schip dat er niet hoeft te laden of te lossen,
verhaalt als een ander er moet laden of lossen. -/
@[artikel "7.11"]
def art7_11_moetVerhalen (zelfLadenOfLossen anderMoetLadenOfLossen : Bool) : Bool :=
  !zelfLadenOfLossen && anderMoetLadenOfLossen

/-- **Wie aan een aanlegplaats zelf niets te laden heeft, maakt altijd plaats**: voor een schip dat moet laden of lossen verhaalt het (7.11), elk ander schip duldt het
langszij (7.09). Wie zelf laadt of lost, hoeft voor een ladend schip niet weg. -/
theorem art7_09_11_plaatsMaken (laden : Bool) :
    (art7_09_moetGedogen laden || art7_11_moetVerhalen false laden) = true ∧ art7_11_moetVerhalen true laden = false := by cases laden <;> decide

end Wetgeving.Binnenvaartpolitiereglement
