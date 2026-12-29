import Basis.Verwijzing
import Basis.Kalender

/-!
# Algemene wet op het binnentreden: woningen (§ 1 en § 2) en bijzondere plaatsen (§ 3)

Bron: BWBR0006763, toestand 2010-07-01_0, geldend op 9 februari 2024. H01 bevat art. 1–12.

De bevoegdheid om zonder toestemming binnen te treden komt uit een andere wet of verordening
(APV 6:3 op grond van art. 149a Gemeentewet). Deze wet regelt legitimatie, machtiging, tijd en
verslag.
-/

namespace Wetgeving.AlgemeneWetOpHetBinnentreden

/-- Wie een machtiging kan geven. -/
inductive Gever where
  | advocaatGeneraal | officierVanJustitie | hulpofficierVanJustitie | burgemeester
  /-- Een bestuursorgaan dat bestuursdwang toepast (Awb 5:27 lid 2). -/
  | bestuursorgaanBestuursdwang
  deriving DecidableEq, Repr

/-- Het doel van het binnentreden, voor zover art. 3 lid 2 en art. 11 dat onderscheiden. -/
inductive Doel where
  | strafvordering | bestuursdwang | overig
  deriving DecidableEq, Repr

/-- Art. 3 leden 1–2, met Awb 5:27 lid 2 als afwijkende wet in de zin van lid 2: bij
bestuursdwang geeft het bestuursorgaan dat die toepast de machtiging. -/
@[artikel "3"]
def art3_bevoegd (doel : Doel) (woningBinnenGemeente : Bool) : Gever → Bool
  | .advocaatGeneraal | .officierVanJustitie | .hulpofficierVanJustitie => true
  | .burgemeester => woningBinnenGemeente && doel == .overig
  | .bestuursorgaanBestuursdwang => doel == .bestuursdwang

/-- Een machtiging tot binnentreden (art. 5–8). Woningen zijn genummerd. -/
structure Machtiging where
  gever : Gever
  gegevenOp : Dag
  /-- Art. 5 lid 1: de genoemde woningen. -/
  woningen : List Nat
  /-- Art. 6 lid 1: ondertekend, met alle voorgeschreven vermeldingen. -/
  volledig : Bool := true
  /-- Art. 7 lid 1: binnentreden tussen middernacht en 6 uur uitdrukkelijk bepaald. -/
  nacht : Bool := false
  /-- Art. 7 lid 2: binnentreden bij afwezigheid uitdrukkelijk bepaald. -/
  bijAfwezigheid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5 lid 1: één woning, en zo nodig ten hoogste drie andere. De ruimere machtigingen van
leden 2 en 3 (misdrijven, aanhouding, inbeslagneming) vallen buiten het model. -/
@[artikel "5" 1]
def art5_lid1_aantalWoningen (m : Machtiging) : Bool :=
  decide (1 ≤ m.woningen.length) && decide (m.woningen.length ≤ 4)

/-- Art. 6 lid 2: van kracht tot en met de derde dag na die waarop zij is gegeven. De Algemene
termijnenwet geldt niet, dus de termijn schuift niet op bij een weekend of feestdag. -/
@[artikel "6" 2]
def art6_lid2_vanKracht (m : Machtiging) (d : Dag) : Bool :=
  decide (m.gegevenOp ≤ d) && decide (d ≤ m.gegevenOp + 3)

/-- De feiten over één keer binnentreden in een woning zonder toestemming van de bewoner. -/
structure Binnentreding where
  woning : Nat
  dag : Dag
  /-- Kloktijd in minuten sinds middernacht. -/
  minuut : Nat
  doel : Doel
  woningBinnenGemeente : Bool := true
  /-- Een wettelijk voorschrift geeft de bevoegdheid zonder toestemming binnen te treden (art. 4). -/
  bevoegdheid : Bool
  /-- Art. 2 lid 1: de wet geeft de bevoegdheid aan de binnentreder zelf als rechter,
  OM-lid, burgemeester of deurwaarder. -/
  uitgezonderdAmbt : Bool := false
  machtiging : Option Machtiging := none
  /-- Art. 3 lid 3: het doel vereist het binnentreden redelijkerwijs. -/
  redelijkerwijsVereist : Bool := true
  /-- Art. 2 lid 3: ernstig en onmiddellijk gevaar vergt terstond binnentreden. -/
  terstondWegensGevaar : Bool := false
  /-- Art. 1 lid 1: vooraf gelegitimeerd en het doel meegedeeld. -/
  gelegitimeerdEnDoelGemeld : Bool := true
  /-- Art. 1 lid 2: naleving daarvan kon in de omstandigheden niet worden gevergd. -/
  legitimatieNietTeVergen : Bool := false
  bewonerAfwezig : Bool := false
  /-- Art. 7: het nachtelijk binnentreden of dat bij afwezigheid is dringend noodzakelijk. -/
  dringendNoodzakelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 leden 1–2. -/
@[artikel "1"]
def art1_legitimatie (b : Binnentreding) : Bool :=
  b.gelegitimeerdEnDoelGemeld || b.legitimatieNietTeVergen

/-- Art. 7 lid 1: tussen middernacht en 6 uur 's morgens. -/
@[artikel "7" 1]
def art7_lid1_nacht (b : Binnentreding) : Bool := decide (b.minuut < 6 * 60)

/-- Art. 2 lid 1, 3, 5 lid 1 en 6: de machtiging dekt dit binnentreden. -/
@[artikel "2" 1]
def machtigingDekt (b : Binnentreding) (m : Machtiging) : Bool :=
  art3_bevoegd b.doel b.woningBinnenGemeente m.gever && m.volledig &&
    art5_lid1_aantalWoningen m && m.woningen.contains b.woning && art6_lid2_vanKracht m b.dag

/-- Art. 2: een dekkende machtiging, of een geval waarin die niet nodig is (lid 1, slot; lid 3). -/
@[artikel "2"]
def art2_machtigingInOrde (b : Binnentreding) : Bool :=
  b.uitgezonderdAmbt || b.terstondWegensGevaar ||
    b.machtiging.any (fun m => machtigingDekt b m && b.redelijkerwijsVereist)

/-- Art. 7: 's nachts of bij afwezigheid alleen als dat dringend noodzakelijk is en de
machtiging, als krachtens een machtiging wordt binnengetreden, dit uitdrukkelijk bepaalt. -/
@[artikel "7"]
def art7_tijdEnAfwezigheid (b : Binnentreding) : Bool :=
  let krachtensMachtiging := !b.uitgezonderdAmbt && !b.terstondWegensGevaar
  (!art7_lid1_nacht b || (b.dringendNoodzakelijk &&
    (!krachtensMachtiging || b.machtiging.any (·.nacht)))) &&
  (!b.bewonerAfwezig || (b.dringendNoodzakelijk &&
    (!krachtensMachtiging || b.machtiging.any (·.bijAfwezigheid))))

/-- Art. 1, 2, 4 en 7 samen: het binnentreden zonder toestemming voldoet aan deze wet. -/
@[artikel "1"]
def rechtmatigZonderToestemming (b : Binnentreding) : Bool :=
  b.bevoegdheid && art1_legitimatie b && art2_machtigingInOrde b && art7_tijdEnAfwezigheid b

/-- Art. 10 en 11 leden 1–2: na binnentreden zonder toestemming wordt het verslag uiterlijk op
de vierde dag erna toegezonden, en in afschrift aan de bewoner uitgereikt of toegezonden. Het
uitstel voor de bewoner (lid 2) blijft buiten deze berekening. -/
@[artikel "11"]
def art11_uitersteVerslag (b : Binnentreding) : Dag := b.dag + 4

/-- Art. 11 lid 1: wie het verslag krijgt. Bij een hulpofficier ook de officier van justitie. -/
@[artikel "11" 1]
def art11_lid1_ontvangers (b : Binnentreding) : List Gever :=
  if b.terstondWegensGevaar then
    [if b.doel == .strafvordering then .officierVanJustitie else .burgemeester]
  else match b.machtiging with
    | none => []
    | some m => if m.gever == .hulpofficierVanJustitie then [m.gever, .officierVanJustitie]
        else [m.gever]

/-- Art. 12: ruimten waar tijdens het gebruik niet wordt binnengetreden, behalve op heterdaad. -/
@[artikel "12"]
inductive Art12_Ruimte where
  | vergaderendVertegenwoordigendOrgaan | godsdienstoefening | terechtzitting | overig
  deriving DecidableEq, Repr

@[artikel "12"]
def art12_toegestaan (r : Art12_Ruimte) (inGebruik heterdaad : Bool) : Bool :=
  heterdaad || !inGebruik || r == .overig

/-- Een bevoegdheid alleen is niet genoeg: zonder machtiging, bijzonder ambt of acuut gevaar
is binnentreden zonder toestemming onrechtmatig. Dit geldt ook voor APV 6:3. -/
theorem art2_zonderMachtigingOnrechtmatig (b : Binnentreding) (h₁ : b.machtiging = none)
    (h₂ : b.uitgezonderdAmbt = false) (h₃ : b.terstondWegensGevaar = false) :
    rechtmatigZonderToestemming b = false := by
  simp [rechtmatigZonderToestemming, art2_machtigingInOrde, h₁, h₂, h₃]

/-- Voor bestuurlijk toezicht op een verordening geeft de burgemeester de machtiging; het
college kan dat niet, behalve bij bestuursdwang (Awb 5:27 lid 2). -/
theorem art3_toezicht : art3_bevoegd .overig true .burgemeester = true ∧
    art3_bevoegd .overig true .bestuursorgaanBestuursdwang = false ∧
    art3_bevoegd .bestuursdwang true .bestuursorgaanBestuursdwang = true := by decide

example : rechtmatigZonderToestemming
    { woning := 1, dag := 103, minuut := 600, doel := .overig, bevoegdheid := true
      machtiging := some { gever := .burgemeester, gegevenOp := 100, woningen := [1] } } = true := by
  decide
-- Op de vierde dag is de machtiging uitgewerkt.
example : rechtmatigZonderToestemming
    { woning := 1, dag := 104, minuut := 600, doel := .overig, bevoegdheid := true
      machtiging := some { gever := .burgemeester, gegevenOp := 100, woningen := [1] } } = false := by
  decide

/-- **Binnen een week na de machtiging ligt er een verslag.** Zij geldt tot en met de derde dag, en het verslag is er uiterlijk op de vierde dag na het binnentreden. -/
theorem art11_binnenWeek (b : Binnentreding) (m : Machtiging) (h : machtigingDekt b m = true) : @LE.le Nat _ (art11_uitersteVerslag b) (m.gegevenOp + 7) ∧ art11_uitersteVerslag b = b.dag + 4 := by
  refine ⟨?_, rfl⟩
  simp only [machtigingDekt, art6_lid2_vanKracht, Bool.and_eq_true] at h
  have h2 : @LE.le Nat _ b.dag (m.gegevenOp + 3) := of_decide_eq_true h.2.2
  exact Nat.add_le_add_right h2 4

/-- **Een kerkdienst, een raadsvergadering en een zitting worden niet verstoord**, behalve op heterdaad. Is de ruimte leeg, dan geldt de bescherming niet. -/
theorem art12_nietVerstoren (r : Art12_Ruimte) (g h : Bool) : art12_toegestaan r g h = false ↔ r ≠ .overig ∧ g = true ∧ h = false := by cases r <;> cases g <;> cases h <;> decide

end Wetgeving.AlgemeneWetOpHetBinnentreden
