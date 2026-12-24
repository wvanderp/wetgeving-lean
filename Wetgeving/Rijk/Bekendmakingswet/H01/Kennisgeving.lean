import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking

/-!
# Bekendmakingswet, art. 12–14: mededelingen, kennisgevingen en terinzagelegging

Bron: BWBR0004287, toestand 2024-01-01_0, geldend op 9 februari 2024. Van art. 13 staat alleen lid 1 erin.
<https://wetten.overheid.nl/BWBR0004287/2024-02-09>
-/

namespace Wetgeving.Bekendmakingswet

/-- Art. 12: het blad voor wettelijk voorgeschreven mededelingen en kennisgevingen. Lid 1 noemt de lichamen van art. 2
lid 1, 2, 3 en 5, die hun eigen blad gebruiken. Lid 2 wijst de Staatscourant aan voor wie niet onder art. 2 lid 1–5 valt.
Voor de openbare lichamen van art. 2 lid 4 (Bonaire, Sint Eustatius en Saba) noemt art. 12 geen blad. -/
@[artikel "12" 1, artikel "12" 2]
def art12_blad (l : Lichaam) : Option Blad :=
  match l with
  | .openbaarLichaamCaribisch => none
  | .rijk | .overig => some .staatscourant
  | l => art2_blad l

/-- Een geplaatste kennisgeving. -/
@[artikel "12"]
structure Kennisgeving where
  plaatsing : Plaatsing
  /-- Een zakelijke weergave van de inhoud. -/
  zakelijkeWeergave : Bool
  /-- Vermeld is hoe en in welke periode de stukken voor eenieder ter inzage liggen. -/
  wijzeEnPeriodeInzage : Bool
  deriving DecidableEq, Repr

/-- Art. 12: de kennisgeving staat in het juiste blad en vermeldt wat dit artikel eist. -/
@[artikel "12" 1, artikel "12" 2]
def art12_kennisgegeven (l : Lichaam) (k : Kennisgeving) : Bool :=
  art12_blad l == some k.plaatsing.blad && k.zakelijkeWeergave && k.wijzeEnPeriodeInzage

/-- Art. 13 lid 1: stukken liggen zowel elektronisch als op een aangewezen locatie ter inzage. -/
@[artikel "13" 1]
def art13_lid1_terInzage (elektronisch opLocatie : Bool) : Bool := elektronisch && opLocatie

/-- Art. 14: een termijn die met een mededeling, kennisgeving of terinzagelegging begint, is niet aangevangen zolang de
voorschriften daarover niet zijn nageleefd. `begin_` is de eerste dag volgens het voorschrift zelf, `nageleefdOp` de dag
waarop aan alles is voldaan. -/
@[artikel "14"]
def art14_eersteDag (begin_ : Dag) (nageleefdOp : Option Dag) : Option Dag := nageleefdOp.map (max begin_)

end Wetgeving.Bekendmakingswet
