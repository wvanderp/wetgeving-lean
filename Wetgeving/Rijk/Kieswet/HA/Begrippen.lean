import Basis.Verwijzing
import Basis.Kalender

/-!
# Kieswet, hoofdstuk A: begripsbepalingen en de Kiesraad

Bron: BWBR0004627, toestand 20 juni 2023 (`BWBR0004627_2023-06-20_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0004627/2024-02-09>

De hoofdstukken van de Kieswet hebben letters. Een map `HB` bevat hoofdstuk B; de artikelnummers volgen
de officiële tekst ("B 1").

`Vertegenwoordiging` is het gedeelde begrip: de organen waarvan de wet de verkiezing regelt. De meeste
regels hangen af van het orgaan waarvoor wordt gekozen.
-/

namespace Wetgeving.Kieswet

/-- De vertegenwoordigende organen waarvan deze wet de verkiezing regelt. -/
inductive Vertegenwoordiging where
  | tweedeKamer
  | provincialeStaten
  /-- Art. A 1: het vertegenwoordigend orgaan van een waterschap, voor zover het de leden betreft van
  art. 12 lid 2 onder a Waterschapswet. -/
  | algemeenBestuur
  | gemeenteraad
  /-- Hoofdstuk Pa: het kiescollege voor Nederlanders die geen ingezetenen zijn. -/
  | kiescollegeNietIngezetenen
  | eersteKamer
  | europeesParlement
  /-- Hoofdstuk Ya § 3: de eilandsraad van Bonaire, Sint Eustatius of Saba. -/
  | eilandsraad
  /-- Hoofdstuk Ya § 3a: het kiescollege voor de Eerste Kamer in een openbaar lichaam. -/
  | kiescollegeCaribisch
  deriving DecidableEq, Repr

/-- Het publicatieblad waarin mededelingen over een verkiezing verschijnen. -/
inductive Blad where
  | staatscourant | provinciaalBlad | waterschapsblad | gemeenteblad
  /-- Art. Ya 3 lid 1 onder f. -/
  | afkondigingsblad
  deriving DecidableEq, Repr

/-- Art. H 1 lid 2, Pa 8a, W 7 lid 1, Xa 5, Ya 3 lid 1 onder f en Ya 25 lid 5: het blad per orgaan. -/
@[artikel "W 7" 1, artikel "Xa 5", artikel "Pa 8a", artikel "H 1" 2]
def Vertegenwoordiging.blad : Vertegenwoordiging → Blad
  | .tweedeKamer | .eersteKamer | .europeesParlement | .kiescollegeNietIngezetenen => .staatscourant
  | .provincialeStaten => .provinciaalBlad
  | .algemeenBestuur => .waterschapsblad
  | .gemeenteraad => .gemeenteblad
  | .eilandsraad | .kiescollegeCaribisch => .afkondigingsblad

/-- Het kiescollege voor niet-ingezetenen volgt de regels van een provincie (art. Pa 1), maar niet haar blad: zijn kiezers wonen overal
behalve in een provincie. Art. Pa 8a zegt dat sinds 12 februari 2025 ook voor de mededeling over het inleveren van lijsten. -/
theorem art_Pa8a_staatscourant : Vertegenwoordiging.kiescollegeNietIngezetenen.blad = .staatscourant ∧
    Vertegenwoordiging.provincialeStaten.blad = .provinciaalBlad := ⟨rfl, rfl⟩

/-! ## § 2. De Kiesraad -/

/-- Art. A 2: er is een Kiesraad, gevestigd te 's-Gravenhage. -/
@[artikel "A 2"]
def art_A2_vestigingsplaats : String := "'s-Gravenhage"

/-- Art. A 3 lid 1, E 15–E 19, S 1 lid 1, Pa 6 en Ya 24: wie centraal stembureau is. -/
inductive CentraalStembureau where
  | kiesraad
  /-- Art. E 17. -/
  | provinciaal
  /-- Art. Pa 6: het centraal stembureau van Zuid-Holland. -/
  | provinciaalZuidHolland
  /-- Art. E 18. -/
  | waterschap
  /-- Art. E 19. -/
  | gemeentelijk
  /-- Art. Ya 13 en Ya 24. -/
  | eilandelijk
  deriving DecidableEq, Repr

/-- Art. A 3 lid 1, E 15, E 16, S 1 lid 1, Pa 6, Y 2 en Ya 24: het centraal stembureau per orgaan. -/
@[artikel "A 3" 1, artikel "E 15", artikel "E 16", artikel "S 1" 1, artikel "Pa 6", artikel "Ya 24"]
def art_E15_centraalStembureau : Vertegenwoordiging → CentraalStembureau
  | .tweedeKamer | .eersteKamer | .europeesParlement => .kiesraad
  | .provincialeStaten => .provinciaal
  | .kiescollegeNietIngezetenen => .provinciaalZuidHolland
  | .algemeenBestuur => .waterschap
  | .gemeenteraad => .gemeentelijk
  | .eilandsraad | .kiescollegeCaribisch => .eilandelijk

/-- Art. A 5 lid 1: een voorzitter en zes andere leden. -/
@[artikel "A 5" 1]
def art_A5_lid1_aantalLeden : Nat := 1 + 6

/-- Art. A 5 lid 4: hoe een lid van de Kiesraad vertrekt. -/
@[artikel "A 5" 4]
inductive OntslagKiesraad where
  /-- Eerste zin: op eigen aanvraag. -/
  | eigenAanvraag
  /-- Tweede zin: ongeschiktheid, onbekwaamheid of andere zwaarwegende redenen in de persoon. -/
  | wegensDePersoon
  deriving DecidableEq, Repr

/-- Art. A 5 lid 4: de minister ontslaat op aanvraag. Voor ontslag wegens de persoon is een koninklijk
besluit nodig, en de voordracht volgt pas nadat de Kiesraad is gehoord. -/
@[artikel "A 5" 4]
def art_A5_lid4_ontslagMogelijk (o : OntslagKiesraad) (aanvraag bijKoninklijkBesluit
    kiesraadGehoord : Bool) : Bool :=
  match o with
  | .eigenAanvraag => aanvraag
  | .wegensDePersoon => bijKoninklijkBesluit && kiesraadGehoord

/-- Art. A 4: de artikelen van de Kaderwet zelfstandige bestuursorganen die niet gelden. -/
@[artikel "A 4"]
def art_A4_uitgezonderd : List Nat := [12, 21, 22]

/-- Art. A 6 lid 2: de artikelen van de Kaderwet adviescolleges die niet gelden. -/
@[artikel "A 6" 2]
def art_A6_lid2_uitgezonderd : List Nat := [21, 29]

end Wetgeving.Kieswet
