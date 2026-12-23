import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H05.Verkeerstekens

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

/-- Art. 7.07: ligplaats nemen op een afstand `a` van een ander schip. Lid 2: het verbod van 10 m
geldt niet voor een schip dat ook één blauw teken voert of het ADN-certificaat heeft en aan de
eisen voldoet. Lid 3: de bevoegde autoriteit kan kleinere afstanden toestaan. Lid 4: het geldt ook
andersom, voor het schip met blauwe tekens tegenover andere schepen. -/
@[artikel "7.07"]
def art7_07_overtreding (blauwAnder blauwEigen : Nat) (certificaatEigen : Bool) (a : Meter)
    (toegestaneAfstand : Option Meter) : Bool :=
  let nodig (b : Nat) (blauwX : Nat) (certX : Bool) : Meter :=
    if b == 1 && (blauwX == 1 || certX) then 0 else art7_07_lid1_afstand b
  let eis := max (nodig blauwAnder blauwEigen certificaatEigen) (nodig blauwEigen blauwAnder false)
  decide (a < (toegestaneAfstand.getD eis))

/-- Twee tankschepen met één blauwe kegel mogen naast elkaar liggen. -/
example : art7_07_overtreding 1 1 false 0 none = false := rfl

/-- Een jacht mag niet op 30 m van een schip met twee blauwe kegels ligplaats nemen. -/
example : art7_07_overtreding 2 0 false 30 none = true := rfl

/-- Bevinding: lid 2 onder b noemt het certificaat "ADN, nr. 8.1.8.1", art. 3.14 lid 7 "ADN, nr.
8.1.8"; bedoeld is hetzelfde certificaat van goedkeuring. Lid 4 past de vrijstelling van lid 2
"overeenkomstig" toe; het model vraagt bij de omgekeerde richting geen certificaat van het
andere schip. -/
theorem art7_07_lid4_omgekeerd : art7_07_overtreding 0 2 false 30 none = true := rfl

/-! ## Art. 7.08: bewaking en toezicht -/

/-- Art. 7.08 lid 1: een stilliggend schip met stoffen van ADN 7.1.5.0.1 of 7.2.5.0.2 (of nog niet
ontgast) staat onder een voortdurend aan boord aanwezige deskundige wachtsman, behalve in een haven
met vrijstelling of ontheffing. Lid 2: een ander stilliggend schip zonder schipper staat onder
toezicht van iemand die snel kan ingrijpen, tenzij vrijstelling of gedogen; ook voor drijvende
voorwerpen en inrichtingen. -/
@[artikel "7.08" 1]
inductive Art7_08_Plicht where
  | wachtsman | toezicht | geen
  deriving DecidableEq, Repr

@[artikel "7.08"]
def art7_08_plicht (gevaarlijkeLading inHavenMetVrijstelling heeftSchipper
    vrijstellingOfGedogen : Bool) : Art7_08_Plicht :=
  if gevaarlijkeLading && !inHavenMetVrijstelling then .wachtsman
  else if !heeftSchipper && !vrijstellingOfGedogen then .toezicht
  else .geen

/-- Bevinding: een schip met gevaarlijke lading dat in een haven vrijstelling van de wachtsman
heeft, valt onder lid 2 ("een ander stilliggend schip"): zonder schipper is dan toezicht nodig. -/
theorem art7_08_vrijstellingHaven : art7_08_plicht true true false false = .toezicht := rfl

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

end Wetgeving.Binnenvaartpolitiereglement
