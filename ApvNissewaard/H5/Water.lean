import ApvNissewaard.H5.Gemeenschappelijk
import ApvNissewaard.H1.Definities
import wetgeving.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen
import wetgeving.Binnenvaartpolitiereglement.H08.AanvullendeBepalingen

/-!
# Hoofdstuk 5, afdeling "5." — Openbaar water en waterstaatswerken (art. 5:24 – 5:31)

Brontekst: `bron/tekst/H5.md`. Art. 5:26 en 5:27 zijn vervallen. (De afdeling heeft hetzelfde
nummer als "Snuffelmarkten"; zie BEVINDINGEN.md #9.)

"openbaar water" is gedefinieerd in art. 1:1 ("wateren die voor het publiek bevaarbaar of op
andere wijze toegankelijk zijn"); "vaartuig" niet (zie BEVINDINGEN_H5).
-/

namespace Apv.H5

open Apv

/-! ## APV 5:24 Voorwerpen op, in of boven openbaar water -/

/-- Samenloopbronnen van APV 5:24 lid 4, 5:25 lid 3, 5:28 lid 2 en 5:30 lid 2.
Een bron telt mee als zij in de concrete situatie voorziet. -/
inductive Waterregeling where
  | omgevingswet | zuidHolland | waterschap | strafrecht | scheepvaartverkeerswet
  | binnenvaartpolitiereglement | telecommunicatiewet | bouwwerkenLeefomgeving | milieubeheer
  deriving DecidableEq, Repr

/-- APV 5:24 lid 4 en 5:25 lid 3, eerste route. De toepasselijke bron stelt regels
voor de betrokken beperkingengebiedactiviteit bij een waterstaatswerk. -/
def regelsBeperkingengebiedWater (regelingen : List Waterregeling) : Bool :=
  regelingen.any fun r => r == .omgevingswet || r == .zuidHolland || r == .waterschap

/-- APV 5:24 lid 4. -/
def art5_24_lid4_uitgezonderd (beperkingengebied overige : List Waterregeling) : Bool :=
  regelsBeperkingengebiedWater beperkingengebied ||
    overige.any fun r => r == .strafrecht || r == .scheepvaartverkeerswet ||
      r == .binnenvaartpolitiereglement || r == .telecommunicatiewet

/-- Feiten bij APV 5:24 lid 1. -/
structure Art5_24_Situatie where
  /-- Een voorwerp, niet zijnde een vaartuig, op, in of boven openbaar water geplaatst,
  aangebracht of aanwezig. -/
  voorwerpBijOpenbaarWater : Bool
  /-- Gevaar voor bruikbaarheid of doelmatig en veilig gebruik, of belemmering voor beheer en
  onderhoud, door omvang, vormgeving, constructie of bevestiging (open norm). -/
  gevaarOfBelemmering : Bool
  /-- Lid 4: regels voor de beperkingengebiedactiviteit bij het waterstaatswerk. -/
  beperkingengebied : List Waterregeling
  /-- Lid 4: regelgeving die anderszins in de situatie voorziet. -/
  overigeRegelingen : List Waterregeling
  deriving Repr

/-- APV 5:24 lid 1 en 4: overtreding. Er is geen ontheffing. -/
def art5_24_lid1_overtreding (s : Art5_24_Situatie) : Bool :=
  s.voorwerpBijOpenbaarWater && s.gevaarOfBelemmering &&
    !art5_24_lid4_uitgezonderd s.beperkingengebied s.overigeRegelingen

/-- APV 5:24 lid 3: inhoud van de melding ("in ieder geval"). -/
structure Art5_24_Melding where
  naam : Option String
  adres : Option String
  contactgegevens : Option String
  /-- Beschrijving van aard en omvang van het voorwerp. -/
  beschrijving : Option String
  /-- Dag waarop de melding is gedaan. -/
  dag : Dag
  ontvanger : Bestuursorgaan := .college
  deriving Repr

/-- APV 5:24 lid 3: de melding bevat de verplichte gegevens. -/
def art5_24_lid3_volledig (m : Art5_24_Melding) : Bool :=
  m.naam.isSome && m.adres.isSome && m.contactgegevens.isSome && m.beschrijving.isSome

/-- APV 5:24 lid 2: een steiger, meerpaal of ander voorwerp met een permanent karakter wordt
"uiterlijk twee weken tevoren" gemeld. **Interpretatie:** `meldingsdag + 14 ≤ plaatsingsdag`. -/
def art5_24_lid2_tijdig (m : Art5_24_Melding) (plaatsingsdag : Dag) : Bool :=
  decide (m.dag + weken 2 ≤ plaatsingsdag)

/-- APV 5:24 lid 2 en 3. De voorgenomen plaatsing betreft een steiger, meerpaal
of ander permanent voorwerp op, in of boven openbaar water. -/
def art5_24_meldplichtNageleefd (voorgenomenPlaatsingLid2 : Bool) (m : Option Art5_24_Melding)
    (plaatsingsdag : Dag) : Bool :=
  !voorgenomenPlaatsingLid2 || (match m with
    | some m => m.ontvanger == .college && art5_24_lid2_tijdig m plaatsingsdag &&
        art5_24_lid3_volledig m
    | none => false)

/-- Een melding heft het verbod van lid 1 niet op: lid 1 hangt niet af van de melding. Een
gevaarlijke steiger blijft verboden, ook als hij keurig op tijd is gemeld. -/
theorem art5_24_melding_heft_verbod_niet_op (s : Art5_24_Situatie)
    (h : art5_24_lid1_overtreding s = true) (m : Art5_24_Melding) (d : Dag)
    (_hm : art5_24_meldplichtNageleefd true (some m) d = true) :
    art5_24_lid1_overtreding s = true := h

/-- Een melding 14 dagen vooraf is op tijd, 13 dagen niet. -/
example : art5_24_lid2_tijdig ⟨some "A", some "B", some "C", some "steiger", 0, .college⟩ 14 = true := by
  decide
example : art5_24_lid2_tijdig ⟨some "A", some "B", some "C", some "steiger", 1, .college⟩ 14 = false := by
  decide

/-! ## APV 5:25 Ligplaats vaartuigen -/

/-- Feiten bij APV 5:25. -/
structure Art5_25_Situatie where
  /-- Met een vaartuig een ligplaats innemen of hebben, of er een beschikbaar stellen. -/
  ligplaats : Bool
  water : H1.Plaats
  /-- Op een door het college krachtens lid 1 aangewezen gedeelte van openbaar water. -/
  aangewezenGedeelte : Bool
  beperkingengebied : List Waterregeling
  overigeRegelingen : List Waterregeling
  deriving Repr

/-- APV 5:25 lid 3. -/
def art5_25_lid3_uitgezonderd (s : Art5_25_Situatie) : Bool :=
  regelsBeperkingengebiedWater s.beperkingengebied ||
    s.overigeRegelingen.any fun r => r == .bouwwerkenLeefomgeving || r == .omgevingswet ||
      r == .milieubeheer || r == .binnenvaartpolitiereglement

/-- APV 5:25 lid 1 en 3: overtreding. Er is geen ontheffing. -/
def art5_25_lid1_overtreding (s : Art5_25_Situatie) : Bool :=
  s.ligplaats && decide (H1.art1_1_openbaarWater s.water) &&
    s.aangewezenGedeelte && !art5_25_lid3_uitgezonderd s

/-- APV 5:25 lid 2: het college kan nadere regels en beperkingen stellen voor ligplaatsen op
**niet** aangewezen gedeelten. -/
def art5_25_lid2_nadereRegelsMogelijk (s : Art5_25_Situatie) : Bool :=
  s.ligplaats && decide (H1.art1_1_openbaarWater s.water) && !s.aangewezenGedeelte

/-- APV 5:25 lid 2 onder a en lid 4. -/
inductive Ligplaatsbelang where
  | openbareOrde | volksgezondheid | veiligheid | milieuhygiene | uiterlijkAanzien
  deriving DecidableEq, Repr

/-- APV 5:25 lid 2 onder a–b. -/
inductive Ligplaatsregel where
  | nadereRegel (belang : Ligplaatsbelang)
  | beperkingNaarSoort | beperkingNaarAantal

/-- APV 5:25 lid 2. -/
def art5_25_lid2_magRegelen (orgaan : Bestuursorgaan) (s : Art5_25_Situatie)
    (_regel : Ligplaatsregel) : Bool :=
  orgaan == .college && art5_25_lid2_nadereRegelsMogelijk s

/-- APV 5:25 leden 4–5. -/
inductive Ligplaatsaanwijzing where
  | innemen | veranderen | gebruiken
  deriving DecidableEq, Repr

/-- APV 5:25 lid 4. De aanwijzing richt zich tot de rechthebbende op het vaartuig. -/
def art5_25_lid4_magAanwijzen (orgaan : Bestuursorgaan) (rechthebbende : Bool)
    (_onderwerp : Ligplaatsaanwijzing) (_belang : Ligplaatsbelang) : Bool :=
  orgaan == .college && rechthebbende

/-- APV 5:25 lid 4 en 5: een rechthebbende op een vaartuig moet gegeven aanwijzingen opvolgen. -/
def art5_25_lid5_overtreding (rechthebbende : Bool) (collegeAanwijzingenOpgevolgd : List Bool) : Bool :=
  rechthebbende && !(collegeAanwijzingenOpgevolgd.all id)

/-- Lid 1 (verbod) en lid 2 (nadere regels) hebben gescheiden werkingsgebieden: op een
aangewezen gedeelte geldt het verbod, elders kunnen nadere regels gelden, nooit beide. -/
theorem art5_25_lid1_lid2_disjunct (s : Art5_25_Situatie) :
    !(art5_25_lid1_overtreding s && art5_25_lid2_nadereRegelsMogelijk s) = true := by
  cases h : s.aangewezenGedeelte <;>
    simp [art5_25_lid1_overtreding, art5_25_lid2_nadereRegelsMogelijk, h]

/-! ## APV 5:28 Beschadigen van waterstaatswerken -/

/-- APV 5:28 lid 1. -/
inductive GemeentelijkWaterwerk where
  | openbaarWater | haven | dijk | wal | kade | trekpad | beschoeiing | oeverbegroeiing
  | brug | zet | duiker | pomp | waterleiding | gording | aanlegpaal | stootpaal | baken | sluis
  deriving DecidableEq, Repr

/-- Feiten bij APV 5:28. -/
structure Art5_28_Situatie where
  werk : Option GemeentelijkWaterwerk
  /-- Schade toebrengen aan, of de toestand veranderen van, het werk. -/
  schadeOfVerandering : Bool
  /-- Het werk is bij de gemeente in beheer. -/
  gemeentelijkBeheer : Bool
  /-- Lid 2: voorzien door Wetboek van Strafrecht, Binnenvaartpolitiereglement of de
  provinciale omgevingsverordening. -/
  regelingen : List Waterregeling
  deriving Repr

/-- APV 5:28 lid 1 en 2. Geen ontheffing. -/
def art5_28_overtreding (s : Art5_28_Situatie) : Bool :=
  s.werk.isSome && s.schadeOfVerandering && s.gemeentelijkBeheer &&
    !(s.regelingen.any fun r => r == .strafrecht || r == .binnenvaartpolitiereglement || r == .zuidHolland)

/-! ## APV 5:29 Reddingsmiddelen -/

/-- APV 5:29: verboden een reddingsmiddel voor een ander doel te gebruiken of voor dadelijk
gebruik ongeschikt te maken. -/
def art5_29_overtreding (reddingsmiddel anderDoel ongeschiktGemaakt : Bool) : Bool :=
  reddingsmiddel && (anderDoel || ongeschiktGemaakt)

/-! ## APV 5:30 Veiligheid op het water -/

/-- APV 5:30 lid 1 en 2: een bader of zwemmer in openbaar water mag zich niet zo gedragen dat
het scheepvaartverkeer hinder of gevaar **kan** ondervinden (gevaarzettingsdelict: feitelijke
hinder is niet nodig). -/
def art5_30_overtreding (baderOfZwemmerInOpenbaarWater kanHinderOfGevaar : Bool)
    (regelingen : List Waterregeling) : Bool :=
  baderOfZwemmerInOpenbaarWater && kanHinderOfGevaar &&
    !(regelingen.any fun r => r == .binnenvaartpolitiereglement || r == .zuidHolland || r == .omgevingswet)

/-- Koppeling APV 5:30 lid 2 met BPR art. 8.08: voorziet het Binnenvaartpolitiereglement in het
gedrag (zwemmen zonder voldoende afstand of op een zwemverbodsplaats), dan telt het als
samenloopbron. -/
def art5_30_lid2_bpr (f : Wetgeving.Binnenvaartpolitiereglement.Art8_08_Feiten) :
    List Waterregeling :=
  if Wetgeving.Binnenvaartpolitiereglement.art8_08_overtreding f then [.binnenvaartpolitiereglement]
  else []

/-- Is het gedrag al een overtreding van BPR 8.08, dan is APV 5:30 niet van toepassing. -/
theorem art5_30_wijkt_voor_bpr8_08 (f : Wetgeving.Binnenvaartpolitiereglement.Art8_08_Feiten)
    (b k : Bool) (h : Wetgeving.Binnenvaartpolitiereglement.art8_08_overtreding f = true) :
    art5_30_overtreding b k (art5_30_lid2_bpr f) = false := by
  simp [art5_30_lid2_bpr, art5_30_overtreding, h]

/-- Koppeling APV 5:24 lid 4 met BPR art. 1.15 lid 1 (voorwerpen te water die de scheepvaart in
gevaar kunnen brengen). -/
def art5_24_lid4_bpr (vanafObject teWaterGedaan kanScheepvaartBrengenInGevaar : Bool) :
    List Waterregeling :=
  if Wetgeving.Binnenvaartpolitiereglement.art1_15_lid1_overtreding vanafObject teWaterGedaan
      kanScheepvaartBrengenInGevaar then [.binnenvaartpolitiereglement] else []

theorem art5_24_lid4_bpr_uitgezonderd (b : List Waterregeling) :
    art5_24_lid4_uitgezonderd b (art5_24_lid4_bpr true true true) = true := by
  simp [art5_24_lid4_bpr, art5_24_lid4_uitgezonderd,
    Wetgeving.Binnenvaartpolitiereglement.art1_15_lid1_overtreding]

/-! ## APV 5:31 Overlast van vaartuigen -/

/-- APV 5:31 lid 1: zonder redelijk doel (open norm) zich vasthouden aan, klimmen op, of zich
begeven of bevinden op of in een vaartuig in openbaar water. -/
def art5_31_lid1_overtreding (handeling redelijkDoel : Bool) : Bool :=
  handeling && !redelijkDoel

/-- APV 5:31 lid 2: onbevoegd een vaartuig losmaken. -/
def art5_31_lid2_overtreding (losmakenVaartuigInOfAanOpenbaarWater bevoegd : Bool) : Bool :=
  losmakenVaartuigInOfAanOpenbaarWater && !bevoegd

/-- De eigenaar die zijn eigen boot losmaakt, overtreedt lid 2 niet. -/
example : art5_31_lid2_overtreding true true = false := rfl

end Apv.H5
