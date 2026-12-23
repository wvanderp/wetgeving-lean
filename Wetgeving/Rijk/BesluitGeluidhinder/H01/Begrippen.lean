import Basis.Verwijzing
import Wetgeving.Rijk.WetGeluidhinder.H01.Begrippen

/-!
# Besluit geluidhinder, art. 1.1–1.3: verblijfsruimten en geluidsgevoelige objecten

Bron: BWBR0020445, toestand 1 juli 2022 (`BWBR0020445_2022-07-01_0.xml`), geldend op 31 december
2023. <https://wetten.overheid.nl/BWBR0020445/2023-12-31>

APV 4:5 lid 1 onder c verwijst naar "verblijfsruimten" (art. 1.1 lid 1 onder d). Art. 1.2 wijst de
andere geluidsgevoelige gebouwen en de geluidsgevoelige terreinen aan, waarop "gevoelige gebouwen"
en "gevoelige terreinen" in het Activiteitenbesluit milieubeheer steunen.
-/

namespace Wetgeving.BesluitGeluidhinder

/-- Gebouwen die het besluit noemt. Of de bestemming dit gebruik toelaat, is een feit
(Wet geluidhinder art. 1, "ander geluidsgevoelig gebouw"). -/
inductive Gebouw where
  | onderwijsgebouw | ziekenhuis | verpleeghuis | verzorgingstehuis | psychiatrischeInrichting
  | kinderdagverblijf
  /-- Art. 1.3: penitentiaire inrichting, justitiële jeugdinrichting, tbs-instelling. -/
  | penitentiair | justitieleJeugdinrichting | tbsInstelling
  | overig
  deriving DecidableEq, Repr

/-- Ruimten die art. 1.1 lid 1 onder d noemt. -/
inductive Ruimtesoort where
  | leslokaal | theorielokaal | theorievaklokaal
  | onderzoeksruimte | behandelingsruimte
  | recreatieruimte | conversatieruimte
  | woonruimte | slaapruimte
  | patientenhuisvesting
  | overig
  deriving DecidableEq, Repr

/-- Art. 1.1 lid 1 onder d, 1°–5°: "verblijfsruimten". Onder 3° staat "verzorgingshuizen"; dat lezen
we als het "verzorgingstehuis" van art. 1.2 lid 1 onder d. -/
@[artikel "1.1" 1]
def art1_1_lid1d_verblijfsruimte : Gebouw → Ruimtesoort → Bool
  | .onderwijsgebouw, r => r == .leslokaal || r == .theorielokaal || r == .theorievaklokaal
  | .ziekenhuis, r | .verpleeghuis, r =>
      r == .onderzoeksruimte || r == .behandelingsruimte || r == .patientenhuisvesting ||
        r == .recreatieruimte || r == .conversatieruimte
  | .verzorgingstehuis, r | .psychiatrischeInrichting, r | .kinderdagverblijf, r =>
      r == .onderzoeksruimte || r == .behandelingsruimte || r == .recreatieruimte ||
        r == .conversatieruimte || r == .woonruimte || r == .slaapruimte
  | _, _ => false

/-- Art. 1.2 lid 1: aangewezen andere geluidsgevoelige gebouwen. -/
@[artikel "1.2" 1]
def art1_2_lid1_anderGeluidsgevoelig : Gebouw → Bool
  | .onderwijsgebouw | .ziekenhuis | .verpleeghuis | .verzorgingstehuis
  | .psychiatrischeInrichting | .kinderdagverblijf => true
  | _ => false

/-- Art. 1.2 lid 1 en 2: het gebouwdeel. De aanwijzing geldt niet voor delen met een andere
bestemming dan de verblijfsruimten van art. 1.1 onder d. -/
@[artikel "1.2" 2]
def art1_2_lid2_deelGeluidsgevoelig (g : Gebouw) (r : Ruimtesoort) : Bool :=
  art1_2_lid1_anderGeluidsgevoelig g && art1_1_lid1d_verblijfsruimte g r

/-- Terreinen voor art. 1.2 lid 3. -/
inductive Terrein where
  /-- a: standplaats als bedoeld in art. 1 onder j van de Wet op de huurtoeslag. -/
  | standplaatsWoonwagen
  /-- b: ligplaats in het water, bestemd om door een woonschip te worden ingenomen. -/
  | ligplaatsWoonschip
  | overig
  deriving DecidableEq, Repr

/-- Art. 1.2 lid 3: geluidsgevoelige terreinen. De tijdelijke uitzonderingen van lid 5 en 6 voor het
Activiteitenbesluit duurden drie jaar na de inwerkingtreding van "dat lid" en zijn niet
gemodelleerd. -/
@[artikel "1.2" 3]
def art1_2_lid3_geluidsgevoeligTerrein : Terrein → Bool
  | .standplaatsWoonwagen | .ligplaatsWoonschip => true
  | .overig => false

/-- Art. 1.3: gebouwen die geen woning zijn, ook al is bewoning toegestaan. -/
@[artikel "1.3"]
def art1_3_geenWoning : Gebouw → Bool
  | .penitentiair | .justitieleJeugdinrichting | .tbsInstelling => true
  | _ => false

/-- "Woning" in de zin van art. 1 van de Wet geluidhinder met art. 1.3 van het besluit. -/
def woning (g : Gebouw) (gebouwOfDeel : Bool) (b : WetGeluidhinder.Bewoning) : Bool :=
  WetGeluidhinder.art1_woning gebouwOfDeel b && !art1_3_geenWoning g

/-! ## Gevolgen -/

/-- Verblijfsruimten bestaan alleen in de aangewezen gebouwen. -/
theorem verblijfsruimte_alleen_aangewezen (g : Gebouw) (r : Ruimtesoort)
    (h : art1_1_lid1d_verblijfsruimte g r = true) : art1_2_lid1_anderGeluidsgevoelig g = true := by
  cases g <;> simp_all [art1_1_lid1d_verblijfsruimte, art1_2_lid1_anderGeluidsgevoelig]

/-- **Bevinding bij APV 4:5 lid 1 onder c.** Een woning is geen gebouw waarin dit besluit
verblijfsruimten aanwijst. In een gewone woning voegt "verblijfsruimte" dus niets toe aan
"geluidsgevoelige ruimte". -/
theorem woning_geenVerblijfsruimte (r : Ruimtesoort) :
    art1_1_lid1d_verblijfsruimte .overig r = false := rfl

/-- Een kantine of gang van een school is geen verblijfsruimte. -/
example : art1_2_lid2_deelGeluidsgevoelig .onderwijsgebouw .overig = false := by decide

/-- Een slaapkamer in een ziekenhuis valt onder patiëntenhuisvesting (5°), niet onder
"slaapruimten" (3°, andere gebouwen). -/
example : art1_1_lid1d_verblijfsruimte .ziekenhuis .patientenhuisvesting = true ∧
    art1_1_lid1d_verblijfsruimte .ziekenhuis .slaapruimte = false := by decide

end Wetgeving.BesluitGeluidhinder
