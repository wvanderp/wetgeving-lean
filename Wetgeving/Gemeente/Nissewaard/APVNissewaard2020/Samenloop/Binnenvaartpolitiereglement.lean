import Wetgeving.Rijk.Binnenvaartpolitiereglement.H07.Ligplaats
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H08.AanvullendeBepalingen
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H09.Rijksvaarwegen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Rijkswateren
import Wetgeving.Rijk.VaststellingsbesluitBinnenvaartpolitiereglement.H01.Toepassingsgebied

/-!
# Binnenvaartpolitiereglement: koppelpunten voor APV 5:24, 5:25, 5:28 en 5:30

Bron: zie `H01/Begrippen`; het toepassingsgebied komt uit het Vaststellingsbesluit (art. 2).

De APV wijkt voor "situaties waarin wordt voorzien door het Binnenvaartpolitiereglement". Voor
elke APV-bepaling geeft deze module één predicaat dat toetst (1) of de BPR-bepaling op het water
geldt en (2) of zij de situatie regelt:

* APV 5:24 (voorwerpen) → `art7_01_voorzietVoorwerp`: art. 1.12 lid 1, 1.15 lid 1 en 7.01 lid 1–2;
* APV 5:25 (ligplaats) → `art7_02_voorzietLigplaats`: hoofdstuk 7 en art. 9.03;
* APV 5:28 (beschadigen) → `art1_13_voorzietBeschadiging`: art. 1.13 lid 1;
* APV 5:30 (zwemmen) → `art8_08_voorziet`: art. 8.08.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.Binnenvaartpolitiereglement
open Wetgeving.VaststellingsbesluitBinnenvaartpolitiereglement (art2_geldt)

/-- Het water met zijn ligging, voor het toepassingsgebied. -/
abbrev Vaarwater := Wetgeving.VaststellingsbesluitBinnenvaartpolitiereglement.Water

/-! ## APV 5:24: voorwerpen op, in of boven water -/

/-- Een voorwerp dat gevaar of hinder voor de scheepvaart geeft. -/
inductive Voorwerpfeit where
  /-- Art. 1.12 lid 1: steekt uit buiten een schip, drijvend voorwerp of drijvende inrichting. -/
  | uitstekend (kanHinderGevaarOfSchade : Bool)
  /-- Art. 1.15 lid 1: vanaf een schip, drijvend voorwerp of drijvende inrichting te water. -/
  | teWaterVanafSchip (kanScheepvaartInGevaarBrengen : Bool)
  /-- Art. 7.01 lid 1: een drijvend voorwerp ligt zo dat het de scheepvaart belemmert. -/
  | drijvendVoorwerp (belemmert : Bool)
  /-- Art. 7.01 lid 2: een drijvende inrichting (bijv. een ponton) laat het vaarwater niet vrij. -/
  | drijvendeInrichting (vaarwaterNietVrij : Bool)
  /-- Een vast voorwerp vanaf de oever: steiger, meerpaal, kabel, brug. -/
  | vastVoorwerp
  deriving DecidableEq, Repr

/-- Koppelpunt voor APV 5:24 lid 4: het BPR verbiedt het voorwerp. -/
@[artikel "5:24" 4]
def art7_01_voorzietVoorwerp (w : Vaarwater) : Voorwerpfeit → Bool
  | .uitstekend k => art2_geldt w ⟨1, 12⟩ && art1_12_lid1_overtreding true k
  | .teWaterVanafSchip k => art2_geldt w ⟨1, 15⟩ && art1_15_lid1_overtreding true true k
  | .drijvendVoorwerp b => art2_geldt w ⟨7, 1⟩ && b
  | .drijvendeInrichting b => art2_geldt w ⟨7, 1⟩ && b
  | .vastVoorwerp => false

/-- Een steiger of meerpaal regelt het BPR niet: daar blijft APV 5:24 gelden. -/
theorem art7_01_steiger (w : Vaarwater) : art7_01_voorzietVoorwerp w .vastVoorwerp = false := rfl

/-! ## APV 5:25: ligplaats -/

/-- Feiten over het nemen van een ligplaats, voor hoofdstuk 7 en art. 9.03. -/
structure Ligplaatsfeiten where
  water : Vaarwater
  /-- Art. 7.02 lid 1: de verboden plaatsen waaronder de ligplaats valt. -/
  verboden : List VerbodenLigplaats := []
  /-- Art. 7.02 lid 2: een met E.5–E.7 aangewezen ligplaats. -/
  bijzonder : Option BijzondereLigplaats := none
  duwvaart : Bool := false
  blauweTekens : Nat := 0
  /-- Art. 7.01. -/
  algemeen : Art7_01_Feiten := { belemmertScheepvaart := false, deugdelijkVastgemaakt := true }
  /-- Art. 9.03: ligging op een rijksvaarweg van bijlage 14, met de uitzonderingen van lid 5 en 6. -/
  ligging : Option Vaarwegligging := none
  kleinSchip : Bool := false
  veiligBuitenVaarwater : Bool := false
  ontheffing9_03 : Bool := false

/-- Overtreding van hoofdstuk 7 of art. 9.03 door de ligplaats, op water waar het BPR geldt. -/
def art7_02_ligplaatsOvertreding (f : Ligplaatsfeiten) : Bool :=
  (art2_geldt f.water ⟨7, 1⟩ && art7_01_overtreding f.algemeen) ||
    (art2_geldt f.water ⟨7, 2⟩ &&
      art7_02_overtreding f.verboden f.bijzonder f.duwvaart f.blauweTekens) ||
    (art2_geldt f.water ⟨9, 3⟩ && f.ligging.any fun l =>
      art9_03_lid1_overtreding l f.kleinSchip f.veiligBuitenVaarwater f.ontheffing9_03)

/-- Koppelpunt voor APV 5:25 lid 3. Het BPR voorziet als het de ligplaats verbiedt, of als het die
juist met een teken E.5–E.7 toestaat (art. 7.02 lid 2). Een gewone ligplaats waarover het BPR niets
bijzonders bepaalt, valt onder APV 5:25. -/
@[artikel "5:25" 3]
def art7_02_voorzietLigplaats (f : Ligplaatsfeiten) : Bool :=
  art7_02_ligplaatsOvertreding f || (art2_geldt f.water ⟨7, 2⟩ &&
    (f.bijzonder.map (BijzondereLigplaats.toegestaan f.duwvaart f.blauweTekens)).getD false)

/-- Op de Oude Maas verbiedt art. 9.03 lid 1 elke ligplaats; een aanwijzing van het college op grond van APV 5:25 voegt daar niets toe. -/
theorem art7_02_oudeMaas (klein veilig : Bool) :
    art7_02_voorzietLigplaats { water := ⟨true, true, none⟩, ligging := some ⟨true, NissewaardWater.oudeMaas.bijlagen⟩
                                kleinSchip := klein, veiligBuitenVaarwater := veilig } = true := by
  cases klein <;> cases veilig <;> rfl

/-- **Op het Spui voorziet het BPR sinds 2025 niet meer in elke ligplaats.** Een klein schip dat veilig buiten het doorgaande vaarwater ligt, valt niet
onder het verbod van art. 9.03 lid 1. Voor grote schepen verandert er niets. Wat dit voor de APV betekent, staat in `H5.art5_25_kleinSchipOpSpui`. -/
theorem art7_02_spui (klein veilig : Bool) :
    art7_02_voorzietLigplaats { water := ⟨true, true, none⟩, ligging := some ⟨true, NissewaardWater.spui.bijlagen⟩
                                kleinSchip := klein, veiligBuitenVaarwater := veilig } = !(klein && veilig) := by
  cases klein <;> cases veilig <;> rfl

/-- In een gewone haven zonder tekens voorziet het BPR niet zolang niemand gehinderd wordt. -/
theorem art7_02_gewoneHaven :
    art7_02_voorzietLigplaats { water := ⟨true, true, none⟩ } = false := rfl

/-! ## APV 5:28: beschadigen van waterstaatswerken -/

/-- Wat er wordt beschadigd. -/
inductive Beschadigd where
  /-- Een verkeersteken (ook een baken): art. 1.13. -/
  | verkeersteken
  /-- Een kunstwerk (brug, sluis, stuw): art. 1.14. -/
  | kunstwerk
  /-- Iets anders: oever, beschoeiing, dijk, oeverbegroeiing. -/
  | overig
  deriving DecidableEq, Repr

/-- Koppelpunt voor APV 5:28 lid 2: art. 1.13 lid 1 verbiedt een schip, drijvend voorwerp of
drijvende inrichting een verkeersteken te beschadigen. Art. 1.14 verbiedt het beschadigen van een
kunstwerk niet, maar legt alleen een meldplicht op; de toelichting bij APV 5:28 zegt dat die er
"bovendien nog" bij komt. Daarom voorziet het BPR daar niet in de situatie. -/
@[artikel "5:28" 2]
def art1_13_voorzietBeschadiging (w : Vaarwater) (doorSchip : Bool) (b : Beschadigd) : Bool :=
  doorSchip && b == .verkeersteken && art2_geldt w ⟨1, 13⟩ && art1_13_lid1_overtreding false false true false

/-- Art. 1.13 lid 2 en 1.14: de meldplicht van de schipper, naast APV 5:28. -/
def art1_14_meldplicht (w : Vaarwater) (doorSchip : Bool) : Beschadigd → Option Meldplicht
  | .verkeersteken => if doorSchip && art2_geldt w ⟨1, 13⟩ then some .verkeerstekenBeschadigd else none
  | .kunstwerk => if doorSchip && art2_geldt w ⟨1, 14⟩ then some .kunstwerkBeschadigd else none
  | .overig => none

/-- Een schip dat een gemeentelijke brug beschadigt, overtreedt APV 5:28 én moet het melden. -/
theorem art1_14_brug :
    art1_13_voorzietBeschadiging ⟨true, true, none⟩ true .kunstwerk = false ∧
      art1_14_meldplicht ⟨true, true, none⟩ true .kunstwerk = some .kunstwerkBeschadigd := by decide

/-- Wie vanaf de oever een baken vernielt, valt buiten het BPR. -/
theorem art1_13_vanafOever (w : Vaarwater) (b : Beschadigd) :
    art1_13_voorzietBeschadiging w false b = false := by simp [art1_13_voorzietBeschadiging]

/-! ## APV 5:30: zwemmen -/

/-- Koppelpunt voor APV 5:30 lid 2: art. 8.08, op water waar dat geldt (ook de Rijntakken, art. 2
lid 3 Vaststellingsbesluit). -/
@[artikel "5:30" 2]
def art8_08_voorziet (w : Vaarwater) (f : Art8_08_Feiten) : Bool :=
  art2_geldt w ⟨8, 8⟩ && art8_08_overtreding f

/-- In een recreatieplas zonder scheepvaart geldt het BPR niet en blijft APV 5:30 over. -/
theorem art8_08_plas (w : Vaarwater) (f : Art8_08_Feiten) (h : w.openVoorScheepvaart = false) :
    art8_08_voorziet w f = false := by
  simp [art8_08_voorziet, art2_geldt, h]

end Wetgeving.APVNissewaard2020.Samenloop
