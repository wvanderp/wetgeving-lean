import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

/-!
# Wet op de rechterlijke organisatie, art. 48a, 48b, 66, 67 en 69a en de bijlage: benoeming van deskundige leden

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>

De deskundige leden voor het kwekersrecht en de militaire leden worden benoemd volgens een andere wet.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- De benoemingsregels die in deze wet staan. -/
@[artikel "48a" 1, artikel "48a" 2, artikel "48a" 3, artikel "66" 4, artikel "67" 4, artikel "69a" 1, artikel "69a" 2]
structure Benoemingsregel where
  /-- Duur in jaren. Benoemd wordt bij koninklijk besluit. -/
  jaren : Nat
  /-- Art. 48a lid 2. -/
  nederlanderschap : Bool
  /-- Art. 48a lid 3: "weer benoembaar". -/
  herbenoembaarBepaald : Bool
  /-- Art. 48a lid 6: ontslag bij zeventig jaar. -/
  leeftijdsgrens : Option Nat
  /-- Art. 48a lid 4: geen overwicht van pachters of verpachters. -/
  evenwicht : Bool
  /-- Art. 48a lid 1: gedeputeerde staten worden gehoord. Bij het hof (art. 69a lid 1) niet. -/
  provincieGehoord : Bool
  deriving DecidableEq, Repr

@[artikel "48a" 1, artikel "48a" 2, artikel "48a" 3, artikel "48a" 4, artikel "48a" 6, artikel "66" 4, artikel "67" 4,
  artikel "69a" 1, artikel "69a" 2]
def Kamer.benoemingsregel : Kamer → Option Benoemingsregel
  | .pacht => some ⟨5, true, true, some 70, true, true⟩
  | .pachtHof => some ⟨5, true, true, some 70, true, false⟩
  | .ondernemingskamer | .ondernemingszakenDenHaag | .tenuitvoerlegging true => some ⟨5, false, false, none, false, false⟩
  | _ => none

vereist ZaaizaadEnPlantgoedwet2005 art "79" voor Kamer.benoemingsregel omdat "de benoeming van leden voor het kwekersrecht"
vereist WetMilitaireStrafrechtspraak art "6" voor Kamer.benoemingsregel omdat "de benoeming van militaire leden bij de rechtbank"
vereist WetMilitaireStrafrechtspraak art "9" voor Kamer.benoemingsregel omdat "de benoeming van militaire leden bij het gerechtshof"
vereist WetAmbtenarenDefensie art "5" voor Kamer.benoemingsregel omdat "de benoeming van het militaire lid in ambtenarenzaken"

/-- **Alleen pachtdeskundigen moeten Nederlander zijn en met zeventig jaar weg.** Voor de ondernemingskamer en de kamer die over tbs beslist,
staan zulke eisen niet in de wet. -/
theorem benoeming_alleenPacht (k : Kamer) (b : Benoemingsregel) (h : k.benoemingsregel = some b) :
    b.nederlanderschap = b.leeftijdsgrens.isSome ∧ (b.nederlanderschap = true ↔ k = .pacht ∨ k = .pachtHof) := by
  have a : ∀ k ∈ Kamer.alle, k.benoemingsregel.all (fun b => b.nederlanderschap == b.leeftijdsgrens.isSome &&
      b.nederlanderschap == decide (k = .pacht ∨ k = .pachtHof)) = true := by decide
  have := a k k.mem_alle
  rw [h] at this
  simp only [Option.all_some, Bool.and_eq_true, beq_iff_eq] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, decide_eq_true_iff]

/-- Hoe een lid van een pachtkamer heet (art. 48a lid 1 en 69a lid 1). -/
@[artikel "48a" 1, artikel "69a" 1]
def pachtlidTitel (hof plaatsvervangend : Bool) : String :=
  match hof, plaatsvervangend with
  | false, false => "lid van de pachtkamer"
  | false, true => "plaatsvervangend lid van de pachtkamer"
  | true, false => "raad in de pachtkamer van het gerechtshof"
  | true, true => "plaatsvervangende raad in de pachtkamer van het gerechtshof"

/-- Art. 48a lid 4: noch het belang van de pachters, noch dat van de verpachters overheerst. Hier: van elke kant evenveel leden. De open
norm laat ook andere samenstellingen toe, bijvoorbeeld leden die aan geen van beide kanten staan. -/
@[artikel "48a" 4]
def art48a_lid4_evenwicht (pachters verpachters : Nat) : Bool := pachters == verpachters

/-- Art. 48a lid 6: de dag van het ontslag: de eerste dag van de maand na die waarin het lid zeventig wordt. -/
@[artikel "48a" 6]
def art48a_lid6_ontslag (geboren : Datum) : Datum :=
  let m := geboren.plusJaren 70
  { (m.plusMaanden 1) with dag := 1 }

/-- Wie op 1 maart zeventig wordt, blijft nog een hele maand; wie op 31 maart jarig is, één dag. -/
example : art48a_lid6_ontslag ⟨1954, 3, 1⟩ = ⟨2024, 4, 1⟩ ∧ art48a_lid6_ontslag ⟨1954, 3, 31⟩ = ⟨2024, 4, 1⟩ ∧
    art48a_lid6_ontslag ⟨1953, 12, 15⟩ = ⟨2024, 1, 1⟩ := by decide

/-- De onderdelen van de eed of belofte in de bijlage. -/
@[artikel "48a" 5, artikel "66" 5, artikel "67" 5]
inductive Eedonderdeel where
  | trouwAanKoningEnGrondwet
  | nietsGegevenVoorBenoeming
  | geenGiftenVanProcespartijen
  | geheimhouding
  | eerlijkEnOnpartijdig
  deriving DecidableEq, Repr

/-- Art. 48a lid 5, 66 lid 5 en 67 lid 5: een deskundig lid begint pas nadat het de hele eed of belofte heeft afgelegd, in het Nederlands
of in het Fries. -/
@[artikel "48a" 5, artikel "66" 5, artikel "67" 5, artikel "69a" 2]
def eedAfgelegd (gezegd : List Eedonderdeel) : Bool :=
  [Eedonderdeel.trouwAanKoningEnGrondwet, .nietsGegevenVoorBenoeming, .geenGiftenVanProcespartijen, .geheimhouding,
    .eerlijkEnOnpartijdig].all gezegd.contains

/-- Art. 48b lid 2: leden van de pachtkamers krijgen reis- en verblijfkosten en een verdere vergoeding (algemene maatregel van bestuur). -/
@[artikel "48b" 2]
def art48b_lid2_vergoeding (reisEnVerblijf verder : Nat) : Nat := reisEnVerblijf + verder

end Wetgeving.WetOpDeRechterlijkeOrganisatie
