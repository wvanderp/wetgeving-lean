import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

/-!
# Wet op de rechterlijke organisatie, art. 48a, 48b, 66, 67 en 69a en de bijlage: benoeming van deskundige leden

Bron: BWBR0001830, toestand van 1 juli 2025.
<https://wetten.overheid.nl/BWBR0001830/2025-07-01>

De deskundige leden voor het kwekersrecht en de militaire leden worden benoemd volgens een andere wet.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- De benoemingsregels die in deze wet staan. -/
@[artikel "48a" 1, artikel "48a" 2, artikel "48a" 3, artikel "66" 4, artikel "66" 6, artikel "67" 4, artikel "67" 6,
  artikel "69a" 1, artikel "69a" 2]
structure Benoemingsregel where
  /-- Duur in jaren. Benoemd wordt bij koninklijk besluit. -/
  jaren : Nat
  /-- Art. 48a lid 2. -/
  nederlanderschap : Bool
  /-- Art. 48a lid 3: "weer benoembaar". -/
  herbenoembaarBepaald : Bool
  /-- Art. 48a lid 6, en sinds 1 juli 2025 art. 66 lid 6 en 67 lid 6: ontslag bij zeventig jaar. -/
  leeftijdsgrens : Option Nat
  /-- Art. 48a lid 4: geen overwicht van pachters of verpachters. -/
  evenwicht : Bool
  /-- Art. 48a lid 1: gedeputeerde staten worden gehoord. Bij het hof (art. 69a lid 1) niet. -/
  provincieGehoord : Bool
  deriving DecidableEq, Repr

/-- De regels per kamer. De leeftijdsgrens van art. 66 lid 6 geldt voor leden "van de ondernemingskamer". Zo heet alleen de kamer in Amsterdam
(lid 1); de kamer van lid 3 in Den Haag heeft geen naam, en lid 3 verklaart alleen het tweede lid van toepassing. Naar de letter heeft zij dus geen
leeftijdsgrens. -/
@[artikel "48a" 1, artikel "48a" 2, artikel "48a" 3, artikel "48a" 4, artikel "48a" 6, artikel "66" 4, artikel "66" 6, artikel "67" 4,
  artikel "67" 6, artikel "69a" 1, artikel "69a" 2]
def Kamer.benoemingsregel : Kamer → Option Benoemingsregel
  | .pacht => some ⟨5, true, true, some 70, true, true⟩
  | .pachtHof => some ⟨5, true, true, some 70, true, false⟩
  | .ondernemingskamer | .tenuitvoerlegging true => some ⟨5, false, false, some 70, false, false⟩
  | .ondernemingszakenDenHaag => some ⟨5, false, false, none, false, false⟩
  | _ => none

vereist ZaaizaadEnPlantgoedwet2005 art "79" voor Kamer.benoemingsregel omdat "de benoeming van leden voor het kwekersrecht"
vereist WetMilitaireStrafrechtspraak art "6" voor Kamer.benoemingsregel omdat "de benoeming van militaire leden bij de rechtbank"
vereist WetMilitaireStrafrechtspraak art "9" voor Kamer.benoemingsregel omdat "de benoeming van militaire leden bij het gerechtshof"
vereist WetAmbtenarenDefensie art "5" voor Kamer.benoemingsregel omdat "de benoeming van het militaire lid in ambtenarenzaken"

/-- **Alleen pachtdeskundigen moeten Nederlander zijn.** Voor de ondernemingskamer en de kamer die over tbs beslist, staat die eis niet in de
wet. -/
theorem benoeming_nederlanderAlleenPacht (k : Kamer) (b : Benoemingsregel) (h : k.benoemingsregel = some b) :
    b.nederlanderschap = true ↔ k = .pacht ∨ k = .pachtHof := by
  have a : ∀ k ∈ Kamer.alle, k.benoemingsregel.all (fun b => b.nederlanderschap == decide (k = .pacht ∨ k = .pachtHof)) = true := by decide
  have := a k k.mem_alle
  rw [h] at this
  simp only [Option.all_some, beq_iff_eq] at this
  rw [this, decide_eq_true_iff]

/-- **Eén kamer is bij de leeftijdsgrens vergeten.** Sinds 1 juli 2025 gaan alle deskundige leden die deze wet zelf laat benoemen met zeventig jaar
weg, behalve die in Den Haag die over het gerechtshof Amsterdam als onderneming oordelen. -/
theorem leeftijdsgrens_vergetenDenHaag (k : Kamer) (b : Benoemingsregel) (h : k.benoemingsregel = some b) :
    b.leeftijdsgrens = if k = .ondernemingszakenDenHaag then none else some 70 := by
  have a : ∀ k ∈ Kamer.alle, k.benoemingsregel.all
      (fun b => b.leeftijdsgrens == if k = .ondernemingszakenDenHaag then none else some 70) = true := by decide
  have := a k k.mem_alle
  rw [h] at this
  simpa using this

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

/-- De eerste dag van de maand na die waarin iemand `jaren` jaar wordt. -/
def eersteVanMaandNa (geboren : Datum) (jaren : Nat) : Datum :=
  { ((geboren.plusJaren jaren).plusMaanden 1) with dag := 1 }

/-- Art. 48a lid 6, 66 lid 6 en 67 lid 6: de dag van het ontslag: de eerste dag van de maand na die waarin het lid zeventig wordt. -/
@[artikel "48a" 6, artikel "66" 6, artikel "67" 6]
def deskundigLid_ontslag (geboren : Datum) : Datum := eersteVanMaandNa geboren 70

/-- Wie op 1 maart zeventig wordt, blijft nog een hele maand; wie op 31 maart jarig is, één dag. -/
example : deskundigLid_ontslag ⟨1954, 3, 1⟩ = ⟨2024, 4, 1⟩ ∧ deskundigLid_ontslag ⟨1954, 3, 31⟩ = ⟨2024, 4, 1⟩ ∧
    deskundigLid_ontslag ⟨1953, 12, 15⟩ = ⟨2024, 1, 1⟩ := by decide

/-! ## Overgangsrecht bij de leeftijdsgrens van 1 juli 2025 -/

/-- De dag waarop art. 66 lid 6 en 67 lid 6 in werking traden (Stb. 2025, 124). -/
def leeftijdsgrensVanaf : Datum := ⟨2025, 7, 1⟩

/-- Wanneer de benoeming van een deskundig lid van de ondernemingskamer of de penitentiaire kamer eindigt, als het niet zelf ontslag vraagt.
Wie vóór 1 juli 2025 al was benoemd en al zeventig was, blijft tot de eerste dag van de maand na die waarin hij drieënzeventig wordt (art. LIIa
Verzamelwet Justitie en Veiligheid en Asiel en Migratie 2025, Stb. 2025, 124). Voor ieder ander geldt de grens van zeventig. De termijn van
vijf jaar (lid 4) kan eerder aflopen. -/
@[artikel "66" 4, artikel "66" 6, artikel "67" 4, artikel "67" 6]
def benoemingEindigt (geboren benoemd : Datum) : Dag :=
  let overgang := decide (benoemd.nr < leeftijdsgrensVanaf.nr) && decide ((geboren.plusJaren 70).nr < leeftijdsgrensVanaf.nr)
  min (benoemd.plusJaren 5).nr (if overgang then eersteVanMaandNa geboren 73 else deskundigLid_ontslag geboren).nr

/-- **Een dag verschil in leeftijd scheelt drie jaar.** Beiden zijn op 1 januari 2024 benoemd. Wie op 30 juni 2025 zeventig werd, mag de vijf jaar
grotendeels uitzitten, tot 1 juli 2028; wie een dag later jarig was, moest op 1 augustus 2025 weg. -/
theorem benoemingEindigt_eenDagVerschil :
    benoemingEindigt ⟨1955, 6, 30⟩ ⟨2024, 1, 1⟩ = (⟨2028, 7, 1⟩ : Datum).nr ∧
    benoemingEindigt ⟨1955, 7, 1⟩ ⟨2024, 1, 1⟩ = (⟨2025, 8, 1⟩ : Datum).nr := by decide

/-- Niemand zit langer dan de vijf jaar van zijn benoeming, ook niet met het overgangsrecht. -/
theorem benoemingEindigt_hoogstensVijfJaar (geboren benoemd : Datum) :
    benoemingEindigt geboren benoemd ≤ (benoemd.plusJaren 5).nr := Nat.min_le_left ..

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
