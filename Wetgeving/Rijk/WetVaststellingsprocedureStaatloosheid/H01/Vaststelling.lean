import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet vaststellingsprocedure staatloosheid, art. 2–5: wanneer staatloosheid vaststaat

Bron: BWBR0048458, toestand 1 oktober 2023 (`BWBR0048458_2023-10-01_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0048458/2024-02-09>. De wet heeft geen hoofdstukken.
-/

namespace Wetgeving.WetVaststellingsprocedureStaatloosheid

/-- Art. 2 lid 1: wie de rechtbank Den Haag om vaststelling kan vragen. -/
@[artikel "2" 1]
def art2_lid1_kanVerzoeken (onmiddellijkBelang woontInNederland zaakAanhangig : Bool) : Bool :=
  onmiddellijkBelang && woontInNederland && !zaakAanhangig

/-- Art. 2 lid 2: de rechtbank stelt staatloosheid vast als haar geen staat is gebleken die de verzoeker als
onderdaan beschouwt. Dat hoeft dus niet te zijn bewezen. -/
@[artikel "2" 2]
def art2_lid2_staatloos (geblekenNationaliteit : Bool) : Bool := !geblekenNationaliteit

/-- Art. 3 lid 2: zolang op een asielaanvraag niet onherroepelijk is beslist, is het verzoek niet-ontvankelijk. -/
@[artikel "3" 2]
def art3_lid2_ontvankelijk (asielaanvraagLoopt : Bool) : Bool := !asielaanvraagLoopt

/-- Art. 3 lid 3: de laatste dag om te beslissen: zes maanden, eenmaal met zes maanden te verlengen. -/
@[artikel "3" 3]
def art3_lid3_uiterlijk (verzoek : Dag) (verlengd : Bool) : Dag :=
  Kalender.maandenLater verzoek (if verlengd then 12 else 6)

/-- Hoe staatloosheid is vastgesteld. -/
@[artikel "4", artikel "5"]
inductive Vaststelling where
  /-- Art. 4: beschikking van de rechtbank. -/
  | beschikking (onherroepelijk : Bool)
  /-- Art. 5: evidente staatloosheid, vastgesteld buiten de rechter om volgens de regels bij AMvB. -/
  | evident
  deriving DecidableEq, Repr

/-- Art. 4 en 5: iemand kan als staatloos worden beschouwd. Een beschikking bindt zolang niet is gebleken dat de
betrokkene een nationaliteit heeft verworven; bij art. 5 staat dat er niet, maar is dezelfde lezing gekozen. -/
@[artikel "4", artikel "5"]
def art4_5_staatloos (v : Option Vaststelling) (nationaliteitVerworven : Bool) : Bool :=
  !nationaliteitVerworven && match v with
    | some (.beschikking o) => o
    | some .evident => true
    | none => false

/-- Zonder vaststelling is niemand staatloos in de zin van deze wet, ook niet wie feitelijk geen nationaliteit heeft. -/
theorem zonderVaststelling (n : Bool) : art4_5_staatloos none n = false := by simp [art4_5_staatloos]

end Wetgeving.WetVaststellingsprocedureStaatloosheid
