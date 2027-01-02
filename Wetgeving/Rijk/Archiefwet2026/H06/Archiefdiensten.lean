import Basis.Verwijzing
import Basis.Kalender

/-!
# Archiefwet 2026: de decentrale archiefdienst en zijn archivaris (art. 6.2, 6.3, 12.4 en 12.6)

Bron: BWBR0052739, toestand 1 januari 2027 (Stb. 2026, 149; in werking door Stb. 2026, 375).
<https://wetten.overheid.nl/BWBR0052739/2027-01-01>

Uitgewerkt is wat art. 1:17a en 1:17b BW nodig hebben. Art. 31 en 32 van de Archiefwet 1995 (BWBR0007376) zijn gelezen in de toestand van 19 juni 2024.
-/

namespace Wetgeving.Archiefwet2026

/-- Art. 12.14 en Stb. 2026, 375: de wet geldt vanaf 1 januari 2027. -/
@[artikel "12.14"]
def inwerking : Dag := Datum.nr ⟨2027, 1, 1⟩

/-- Waar een gemeente haar blijvend te bewaren stukken onderbrengt. -/
@[artikel "6.2" 1, artikel "12.4" 1]
inductive Bewaarplek where
  /-- Art. 31 Archiefwet 1995: de gemeentelijke archiefbewaarplaats. -/
  | archiefbewaarplaats
  /-- Art. 6.2 lid 1. -/
  | decentraleArchiefdienst
  deriving DecidableEq, Repr

/-- Art. 6.2 lid 1 en 12.4 lid 1: waar de stukken op dag `op` heen gaan als het college op dag `aangewezen` een plek aanwees. Een archiefbewaarplaats die onder de
Archiefwet 1995 is aangewezen, "wordt geacht (…) te zijn aangewezen als de decentrale archiefdienst": een nieuw besluit is niet nodig. Dat geldt ook voor de stukken die er al
lagen (art. 12.4 lid 2). `none`: er is nog geen plek. -/
@[artikel "6.2" 1, artikel "12.4" 1, artikel "12.4" 2]
def art6_2_plek (aangewezen : Option Dag) (op : Dag) : Option Bewaarplek :=
  if aangewezen.any (decide <| · ≤ op) then some (if op < inwerking then .archiefbewaarplaats else .decentraleArchiefdienst) else none

/-- Wie de blijvend te bewaren stukken beheert. -/
@[artikel "6.2" 2, artikel "12.6"]
inductive Beheerder where
  /-- Art. 6.2 lid 2; tot 2027 de gemeentearchivaris van art. 32 lid 1 Archiefwet 1995. -/
  | archivaris
  /-- Alleen tot 2027: de gemeentesecretaris, "zo geen zodanige archivaris mocht zijn aangewezen" (art. 32 lid 1 Archiefwet 1995). -/
  | secretaris
  deriving DecidableEq, Repr

/-- Art. 6.2 lid 2 en 12.6 lid 1: wie op dag `op` beheert, als het college op dag `aangewezen` een archivaris met diploma aanwees (art. 6.3 lid 2 en 4). Eindigt die aanwijzing (lid 3),
dan is het weer `none`. Een aanwijzing van vóór 2027 blijft gelden. Sinds 2027 is er
geen vervanger meer: zonder archivaris wijst de wet niemand aan (`none`). -/
@[artikel "6.2" 2, artikel "6.3" 2, artikel "12.6" 1]
def art6_2_beheerder (aangewezen : Option Dag) (op : Dag) : Option Beheerder :=
  if aangewezen.any (decide <| · ≤ op) then some .archivaris else if op < inwerking then some .secretaris else none

/-- Art. 12.6 lid 2: een gemeente die op 1 januari 2027 geen archivaris heeft, wijst er "binnen twee jaar na het moment van inwerkingtreding" een aan. De eerste dag waarop dat te laat is. -/
@[artikel "12.6" 2]
def art12_6_teLaatVanaf : Dag := Kalender.jarenLater inwerking 2

/-- Art. 6.2 lid 2 en 12.6 lid 2: handelt een gemeente zonder archivaris op dag `op` in strijd met de wet? -/
@[artikel "6.2" 2, artikel "12.6" 2]
def art12_6_inGebreke (aangewezen : Option Dag) (op : Dag) : Bool :=
  (art6_2_beheerder aangewezen op).isNone && decide (art12_6_teLaatVanaf ≤ op)

/-- **Een archiefbewaarplaats die in 2010 is aangewezen, is op 31 december 2026 nog archiefbewaarplaats en de dag erna vanzelf decentrale archiefdienst.** -/
theorem art12_4_vanzelf :
    let p := art6_2_plek (some (Datum.nr ⟨2010, 5, 1⟩))
    p (Datum.nr ⟨2026, 12, 31⟩) = some .archiefbewaarplaats ∧ p (Datum.nr ⟨2027, 1, 1⟩) = some .decentraleArchiefdienst ∧ art6_2_plek none (Datum.nr ⟨2027, 1, 1⟩) = none ∧
      p (Datum.nr ⟨2010, 4, 30⟩) = none ∧ p (Datum.nr ⟨2010, 5, 1⟩) = some .archiefbewaarplaats := by
  decide +kernel

/-- **Een gemeente zonder archivaris heeft sinds 1 januari 2027 niemand die haar archief beheert, en moet uiterlijk 31 december 2028 iemand aanwijzen**; tot 2027 deed de
secretaris het. -/
theorem art12_6_zonderArchivaris :
    art6_2_beheerder none (Datum.nr ⟨2026, 12, 31⟩) = some .secretaris ∧ art6_2_beheerder none (Datum.nr ⟨2027, 1, 1⟩) = none ∧
      art12_6_inGebreke none (Datum.nr ⟨2028, 12, 31⟩) = false ∧ art12_6_inGebreke none (Datum.nr ⟨2029, 1, 1⟩) = true := by decide +kernel

/-- **Wie al archivaris was, blijft het**: voor een lopende aanwijzing maakt 1 januari 2027 niets uit, en zolang zij loopt is de gemeente niet in gebreke. -/
theorem art12_6_blijftArchivaris (a op : Dag) (h : a ≤ op) :
    art6_2_beheerder (some a) op = some .archivaris ∧ art12_6_inGebreke (some a) op = false := by
  simp [art12_6_inGebreke, art6_2_beheerder, h]

end Wetgeving.Archiefwet2026
