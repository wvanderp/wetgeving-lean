import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking
import Wetgeving.Rijk.WetVervoerGevaarlijkeStoffen.H01.Reikwijdte

/-!
# Regeling vervoer over land van gevaarlijke stoffen, art. 2–5 en het weervoorschrift van bijlage 2

Bron: BWBR0010054, toestand 15 maart 2026. <https://wetten.overheid.nl/BWBR0010054/2026-03-15>

De regeling wijst per stof aan of vervoer over land is toegestaan. Dat staat in bijlage 1, de vertaling van
het ADR. Bijlage 1 staat op de website van de Rijksoverheid (art. 5) en niet in de brontekst, dus de uitkomst per stof is
invoer (`WetVervoerGevaarlijkeStoffen.Aanwijzing`). Bijlage 2 wijkt van het ADR af of vult het aan; daarvan is
alleen het weervoorschrift uitgewerkt.
-/

namespace Wetgeving.RegelingVervoerOverLandGevaarlijkeStoffen

open WetVervoerGevaarlijkeStoffen (Vervoer Aanwijzing)

/-- Art. 2: de vier bijlagen. -/
@[artikel "2"]
inductive Bijlage where
  /-- a: bijlagen A en B van het ADR. -/
  | adr
  /-- b: afwijkingen van en aanvullingen op bijlage 1. -/
  | afwijkingen
  /-- c: erkende instanties. -/
  | erkendeInstanties
  /-- d: rijkskeuringsvoorschriften. -/
  | keuringsvoorschriften
  deriving DecidableEq, Repr

/-! ## Art. 5: waar bijlage 1 staat -/

/-- Art. 5, sinds 6 juni 2025: "Bijlage 1 wordt bekendgemaakt op https://www.rijksoverheid.nl/[…]". De andere bijlagen staan met de regeling
in de Staatscourant. -/
@[artikel "5"]
def art5_bekendmaking : Bijlage → Bekendmakingswet.Bijlagewijze
  | .adr => .anderMedium true true true
  | _ => .inBlad .staatscourant

/-- **De website is alleen genoeg als de minister van Binnenlandse Zaken vooraf instemde.** De regeling wijst het medium aan, zoals art. 7
lid 2 van de Bekendmakingswet vraagt, maar zegt niets over die instemming. Voor de andere bijlagen speelt dat niet. -/
theorem art5_instemmingNodig (b : Bijlage) (instemming : Bool) :
    Bekendmakingswet.art7_lid2_bekendgemaakt .rijk .algemeenVerbindendVoorschrift true instemming (art5_bekendmaking b) =
      (b != .adr || instemming) := by
  cases b <;> cases instemming <;> decide

/-! ## Bijlage 2: vervoer bij slecht weer -/

/-- Een transport, voor zover het weervoorschrift daarvan afhangt. "Vrijgestelde hoeveelheid" is die van
randnummer 1.1.3.6 van bijlage 1. -/
@[artikel "2"]
structure Transport where
  /-- Zicht in meters, door weersomstandigheden zoals mist, sneeuw en regen. -/
  zicht : Nat
  gladWegdek : Bool := false
  /-- De transporteenheid heeft tanks van meer dan 3000 liter. -/
  tankBoven3000Liter : Bool := false
  vuurwerk : Bool := false
  bovenVrijgesteldeHoeveelheid : Bool := false
  medischeIsotopen : Bool := false
  /-- Lid 4: ontheffing van de minister bij langdurige gladheid en spoedeisend vervoer. -/
  ontheffingGladheid : Bool := false
  deriving DecidableEq, Repr

/-- Bijlage 2, hoofdstuk II, art. 6 (weersomstandigheden), lid 1–4: het transport is toegestaan. -/
@[artikel "2"]
def bijlage2_weerToegestaan (t : Transport) : Bool :=
  !(decide (t.zicht < 200) &&
      (t.tankBoven3000Liter || (t.vuurwerk && t.bovenVrijgesteldeHoeveelheid))) &&
  !(t.bovenVrijgesteldeHoeveelheid &&
      (decide (t.zicht < 50) || (t.gladWegdek && !t.medischeIsotopen && !t.ontheffingGladheid)))

/-! ## Art. 4: tijdelijke afwijkingen -/

/-- Art. 4 lid 2: een afwijking in de vorm van een multilaterale overeenkomst. -/
@[artikel "4"]
structure Art4_Afwijking where
  van : Datum
  tot : Datum
  zonderOnderscheidNationaliteit : Bool
  hernieuwd : Bool
  deriving DecidableEq, Repr

/-- Art. 4 lid 2: ten hoogste vijf jaar, niet hernieuwbaar en zonder onderscheid naar nationaliteit of
vestigingsplaats. -/
@[artikel "4" 2]
def Art4_Afwijking.geldig (a : Art4_Afwijking) : Bool :=
  decide (a.van.nr < a.tot.nr) && decide (a.tot.nr ≤ (a.van.plusJaren 5).nr) &&
    a.zonderOnderscheidNationaliteit && !a.hernieuwd

/-- Art. 4: de afwijking geldt op datum `op`. -/
@[artikel "4"]
def Art4_Afwijking.geldtOp (a : Art4_Afwijking) (op : Datum) : Bool :=
  a.geldig && decide (a.van.nr ≤ op.nr) && decide (op.nr < a.tot.nr)

/-- Een afwijking helpt nooit langer dan vijf jaar, en een vernieuwde afwijking helpt helemaal niet. -/
theorem art4_nooitLangerDanVijfJaar (a : Art4_Afwijking) (op : Datum) (h : a.geldtOp op = true) :
    op.nr < (a.van.plusJaren 5).nr ∧ a.hernieuwd = false := by
  simp only [Art4_Afwijking.geldtOp, Art4_Afwijking.geldig, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  exact ⟨Nat.lt_of_lt_of_le h.2 h.1.1.1.1.2, h.1.1.2⟩

/-! ## Art. 3: voorwaardelijk toegelaten stoffen -/

/-- Art. 3: de voorschriften van deze regeling zijn in acht genomen. `overigeVoorschriften`: alle andere
voorschriften van bijlage 1, 2 en 4. Wie een geldige afwijking van art. 4 volgt, hoeft aan de voorschriften waarvan
die afwijkt niet te voldoen; `overigeVoorschriften` ziet dan op de rest. -/
@[artikel "3"]
def art3_voorschriftenInAcht (t : Transport) (overigeVoorschriften : Bool) : Bool :=
  bijlage2_weerToegestaan t && overigeVoorschriften

/-- **Koppelpunt Besluit vervoer gevaarlijke stoffen.** Art. 3 met art. 4 en 5 van de wet: de handeling is
verboden. -/
@[artikel "3"]
def art3_verboden (v : Vervoer) (a : Aanwijzing) (t : Transport) (overigeVoorschriften : Bool) : Bool :=
  WetVervoerGevaarlijkeStoffen.art4_art5_verboden v a (art3_voorschriftenInAcht t overigeVoorschriften)

/-- Een niet toegelaten stof blijft verboden, hoe goed de voorschriften ook worden nageleefd. -/
theorem art3_nietToegestaan (v : Vervoer) (t : Transport) (o : Bool)
    (h : WetVervoerGevaarlijkeStoffen.art2_vanToepassing v = true) :
    art3_verboden v .nietToegestaan t o = true := by
  simp [art3_verboden, WetVervoerGevaarlijkeStoffen.art4_art5_verboden, h]

/-- Bij 150 meter zicht mag een grote tankwagen niet rijden en een bestelauto met colli wel; bij 40 meter
zicht die ook niet. Medische isotopen mogen over een glad wegdek. -/
example :
    let colli : Transport := { zicht := 150, bovenVrijgesteldeHoeveelheid := true }
    let glad : Transport := { colli with zicht := 1000, gladWegdek := true }
    bijlage2_weerToegestaan { zicht := 150, tankBoven3000Liter := true } = false ∧
    bijlage2_weerToegestaan colli = true ∧
    bijlage2_weerToegestaan { colli with zicht := 40 } = false ∧
    bijlage2_weerToegestaan glad = false ∧
    bijlage2_weerToegestaan { glad with medischeIsotopen := true } = true := by decide

end Wetgeving.RegelingVervoerOverLandGevaarlijkeStoffen
