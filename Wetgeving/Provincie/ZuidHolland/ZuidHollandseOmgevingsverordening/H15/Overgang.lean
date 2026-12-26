import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Vaarwegen

/-!
# Zuid-Hollandse Omgevingsverordening, hoofdstuk 15: de oude verordening

Bron: CVDR730926 versie 5 (geldend vanaf 1 september 2026), art. 15.1 en 15.4. APV 2:23 lid 2 (veiligheid op het ijs) noemt nog de
"Omgevingsverordening Zuid-Holland", de voorganger van deze verordening.
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Art. 15.4: inwerkingtreding, tegelijk met de Omgevingswet op 1 januari 2024. -/
@[artikel "15.4"]
def art15_4_inwerkingtreding : Datum := ⟨2024, 1, 1⟩

/-- Art. 15.1 lid 1: de Omgevingsverordening Zuid-Holland geldt nog op deze dag, dus vóór de
intrekking. (De begindatum van de oude verordening is niet gemodelleerd.) -/
@[artikel "15.1" 1]
def art15_1_oudeVerordeningGeldt (d : Datum) : Bool := decide (d.nr < art15_4_inwerkingtreding.nr)

/-- Hoe de titel in APV 2:23 gelezen wordt. -/
inductive Titellezing where
  /-- De ingetrokken verordening zelf. -/
  | letterlijk
  /-- De verordening die daarvoor in de plaats kwam. -/
  | opvolger
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 2:23 lid 2.** De verordening bevat geen regels over ijs of bakens. In de
lezing van de opvolger voorziet zij alleen via afdeling 3.7, op provinciale vaarwegen. Voor de
letterlijke lezing is `oudVoorziet` invoer: de inhoud van de oude verordening is niet
geformaliseerd. -/
@[artikel "15.1"]
def art15_1_voorzietIjs (l : Titellezing) (d : Datum) (oudVoorziet : Bool)
    (f : Art3_157_Feiten) : Bool :=
  match l with
  | .letterlijk => art15_1_oudeVerordeningGeldt d && oudVoorziet
  | .opvolger => art3_157_regelsGesteld f

/-- Sinds 1 januari 2024 voorziet de letterlijk genoemde verordening nergens meer in; de inhoud van de
oude tekst doet er dus niet toe. -/
theorem art15_1_letterlijk_leeg (d : Datum) (hd : art15_4_inwerkingtreding.nr ≤ d.nr) (oud : Bool) (f : Art3_157_Feiten) :
    art15_1_voorzietIjs .letterlijk d oud f = false := by
  have h : art15_1_oudeVerordeningGeldt d = false := by simp only [art15_1_oudeVerordeningGeldt, decide_eq_false_iff_not]; exact Nat.not_lt.mpr hd
  simp [art15_1_voorzietIjs, h]

end Wetgeving.ZuidHollandseOmgevingsverordening
