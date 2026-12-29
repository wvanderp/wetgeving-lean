import Basis.VerkeerdeVerwijzing
import Basis.Verwijzing
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Notatie

/-!
# Wet op de ondernemingsraden, art. 23c, 34 lid 6 en 7, 35 lid 1, 35c lid 3 en 35d lid 2: wat geldt voor andere organen?

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

Vijf bepalingen verklaren met een lange reeks artikelnummers een deel van de wet van toepassing. Hier staan die reeksen zoals de wet ze geeft, in de notatie van
de Wet op de economische delicten. Zo is uit te rekenen wat een orgaan mist.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open WetEconomischeDelicten (Nummer Bepaling)

/-- Een ander orgaan dan de gewone ondernemingsraad. -/
@[artikel "23c", artikel "33" 1, artikel "33" 2, artikel "35c" 1, artikel "35d" 1]
inductive Orgaan where
  /-- Een onderdeelcommissie met overlegbevoegdheid (art. 15 lid 3 en 23c). -/
  | onderdeelcommissie
  /-- Art. 33 lid 1. -/
  | centraleRaad
  /-- Art. 33 lid 2. -/
  | groepsraad
  /-- Personeelsvertegenwoordiging bij 10 tot 50 personen (art. 35c). -/
  | personeelsvertegenwoordiging
  /-- Personeelsvertegenwoordiging bij minder dan 10 personen (art. 35d). -/
  | kleinePersoneelsvertegenwoordiging
  deriving DecidableEq, Repr

/-- De artikelen die de schakelbepaling noemt. Voor de centrale raad en de groepsraad: art. 34 lid 6 en 7 en art. 35 lid 1 samen. -/
@[artikel "23c", artikel "34" 6, artikel "34" 7, artikel "35" 1, artikel "35c" 3, artikel "35d" 2]
def Orgaan.genoemd : Orgaan → List Bepaling
  | .onderdeelcommissie =>
    bepalingen!"17; 22; 23; 23a lid 2,4,6; 23b; 24 lid 1; 25; 27; 28; 31a lid 1,6,7; 31b; 31c"
  | .centraleRaad | .groepsraad =>
    bepalingen!"7; 8; 10 t/m 14; 15 lid 1,2,4,5; 16 t/m 22; 22a t/m 32"
  | .personeelsvertegenwoordiging =>
    bepalingen!"5a lid 2 (derde en vierde volzin); 7; 13; 17; 18 lid 1,2; 21; 22 lid 1,3,4; 22 lid 2 (kosten van rechtsgedingen); 22a; \
      27 lid 1 onder b (arbeids- en rusttijdenregeling); 27 lid 1 onder d,m; 27 lid 3,4,5,6; 31 lid 1; 32; \
      35b lid 4,5 (behalve de arbeidsomstandigheden); 35b lid 7; 36"
  | .kleinePersoneelsvertegenwoordiging =>
    bepalingen!"5a lid 2 (derde en vierde volzin); 7; 13; 17; 18 lid 1,2; 21; 22 lid 1,3; 22 lid 2 (kosten van rechtsgedingen); 22a; \
      27 lid 1 onder b (arbeids- en rusttijdenregeling); 27 lid 1 onder d,m; 27 lid 3,4,5,6; 31 lid 1; 32; 36"

/-- Art. 35 lid 1: "met uitzondering van". -/
@[artikel "35" 1]
def Orgaan.uitgezonderd : Orgaan → List Bepaling
  | .centraleRaad | .groepsraad => bepalingen!"23c; 24 lid 3"
  | _ => []

/-- Geldt dit artikel(lid) voor het orgaan? Een voorwaarde tussen haakjes beperkt het nog, maar het lid geldt dan wel. -/
@[artikel "23c", artikel "34" 6, artikel "34" 7, artikel "35" 1, artikel "35c" 3, artikel "35d" 2]
def Orgaan.geldt (o : Orgaan) (artikel : Nummer) (lid : Option Nat := none) (onder : Option Char := none) : Bool :=
  o.genoemd.any (·.omvat artikel lid onder) && !o.uitgezonderd.any (·.omvat artikel lid onder)

/-- De leden van hoofdstuk III tot en met IVC (art. 6–32). Een artikel zonder leden staat er met `none`. -/
def hoofdregels : List (Nummer × Option Nat) :=
  [(nr!"6", 6), (nr!"7", 0), (nr!"8", 3), (nr!"9", 4), (nr!"10", 0), (nr!"11", 2), (nr!"12", 5), (nr!"13", 2), (nr!"14", 2), (nr!"15", 5), (nr!"16", 4),
    (nr!"17", 3), (nr!"18", 4), (nr!"20", 7), (nr!"21", 0), (nr!"22", 4), (nr!"22a", 0), (nr!"23", 7), (nr!"23a", 6), (nr!"23b", 2), (nr!"23c", 0),
    (nr!"24", 3), (nr!"25", 6), (nr!"26", 9), (nr!"27", 7), (nr!"28", 4), (nr!"29", 0), (nr!"30", 3), (nr!"31", 4), (nr!"31a", 8), (nr!"31b", 3),
    (nr!"31c", 0), (nr!"31d", 6), (nr!"31e", 0), (nr!"31f", 0), (nr!"32", 4)].flatMap fun (a, n) =>
      if n = 0 then [(a, none)] else (List.range n).map fun l => (a, some (l + 1))

/-- De leden van hoofdstuk III–IVC die niet voor het orgaan gelden. -/
def Orgaan.mist (o : Orgaan) : List (Nummer × Option Nat) := hoofdregels.filter fun (a, l) => !o.geldt a l

/-- **Een centrale raad is bijna een gewone ondernemingsraad.** Alleen de eigen verkiezing (art. 6 en 9), de onderdeelcommissies (art. 15 lid 3 en 23c) en de
vrijstelling voor grote concerns (art. 24 lid 3) gelden niet. Voor de groepsraad is het precies zo. -/
theorem centraleRaad_mist : Orgaan.centraleRaad.mist =
    [(nr!"6", some 1), (nr!"6", some 2), (nr!"6", some 3), (nr!"6", some 4), (nr!"6", some 5), (nr!"6", some 6),
      (nr!"9", some 1), (nr!"9", some 2), (nr!"9", some 3), (nr!"9", some 4), (nr!"15", some 3), (nr!"23c", none), (nr!"24", some 3)] ∧
    Orgaan.groepsraad.mist = Orgaan.centraleRaad.mist := by decide +kernel

/-- **Bij de centrale raad komt de commissaris altijd**: de vrijstelling voor ondernemers met vijf ondernemingsraden geldt daar niet, terwijl juist zij vaak
een centrale raad hebben. -/
theorem centraleRaad_commissaris : Orgaan.centraleRaad.geldt nr!"24" (some 2) = true ∧ Orgaan.centraleRaad.geldt nr!"24" (some 3) = false := by decide

/-- **Voor de beloningen lijkt de vrijstelling bij de centrale raad terug te komen.** Art. 35 lid 1 sluit art. 24 lid 3 uit, maar niet art. 23 lid 7, en dat lid verklaart
art. 24 lid 3 zelf van toepassing. Bij een onderdeelcommissie is er iets dergelijks: art. 24 lid 2 geldt daar alleen via art. 23 lid 7. -/
theorem beloning_viaArt23_lid7 : Orgaan.centraleRaad.geldt nr!"23" (some 7) = true ∧ Orgaan.centraleRaad.geldt nr!"24" (some 3) = false ∧
    Orgaan.onderdeelcommissie.geldt nr!"23" (some 7) = true ∧ Orgaan.onderdeelcommissie.geldt nr!"24" (some 2) = false := by decide

/-- **Een onderdeelcommissie adviseert, maar gaat niet naar de ondernemingskamer.** Art. 23c noemt wel art. 25 en niet art. 26. Dat past bij art. 15 lid 3:
rechtsgedingen blijven bij de raad. -/
theorem onderdeelcommissie_geenBeroep : Orgaan.onderdeelcommissie.geldt nr!"25" (some 1) = true ∧
    ∀ l : Fin 10, Orgaan.onderdeelcommissie.geldt nr!"26" (some l.1) = false := by decide

/-- **Leden van een personeelsvertegenwoordiging hebben geen wettelijke geheimhoudingsplicht.** Art. 35c lid 3 en 35d lid 2 slaan art. 20 over. Zij hebben ook
geen gewaarborgd minimum aan uren (art. 18 lid 3), geen adviesrecht uit art. 25 en geen beroep uit art. 26. -/
theorem personeelsvertegenwoordiging_mist (o : Orgaan) (ho : o = .personeelsvertegenwoordiging ∨ o = .kleinePersoneelsvertegenwoordiging) :
    (∀ l : Fin 8, o.geldt nr!"20" (some l.1) = false) ∧ o.geldt nr!"18" (some 3) = false ∧ (∀ l : Fin 7, o.geldt nr!"25" (some l.1) = false) ∧
      (∀ l : Fin 10, o.geldt nr!"26" (some l.1) = false) := by rcases ho with rfl | rfl <;> decide +kernel

/-- **Onder de tien personen verdwijnen twee dingen**: het vaste budget van art. 22 lid 4 en de rechten uit art. 35b (jaarcijfers, advies en bericht over
pensioen). -/
theorem kleineVertegenwoordiging_verschil :
    (hoofdregels ++ (List.range 8).map fun l => (nr!"35b", some (l + 1))).filter (fun (a, l) =>
      Orgaan.personeelsvertegenwoordiging.geldt a l != Orgaan.kleinePersoneelsvertegenwoordiging.geldt a l) =
    [(nr!"22", some 4), (nr!"35b", some 4), (nr!"35b", some 5), (nr!"35b", some 7)] := by decide +kernel

/-- **Art. 35c lid 5 wijst naar het verkeerde lid.** Het laat een deskundige zonder toestemming toe als hij wordt betaald "uit een bedrag als bedoeld in artikel
22, derde lid", en geldt via art. 35d lid 3 ook onder de tien personen. Maar art. 22 lid 3 gaat over scholing; het bedrag staat in lid 4, en dat lid geldt onder de
tien personen niet. -/
@[verkeerdeVerwijzing in "35c" lid 5, staat "22" lid 3, bedoeld "22" lid 4]
theorem budget_verkeerdLid : Orgaan.kleinePersoneelsvertegenwoordiging.geldt nr!"22" (some 3) = true ∧
    Orgaan.kleinePersoneelsvertegenwoordiging.geldt nr!"22" (some 4) = false ∧ Orgaan.personeelsvertegenwoordiging.geldt nr!"22" (some 4) = true := by decide

end Wetgeving.WetOpDeOndernemingsraden
