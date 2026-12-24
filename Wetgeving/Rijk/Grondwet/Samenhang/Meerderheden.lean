import Wetgeving.Rijk.Grondwet.H08.Herziening
import Wetgeving.Rijk.Grondwet.Additioneel.AdditioneleArtikelen

/-!
# Grondwet: waar twee derden nodig zijn

Gewoon beslissen de kamers bij meerderheid (art. 67 lid 2). Voor een paar besluiten vraagt de Grondwet twee derden: soms in elke
kamer apart, soms in de verenigde vergadering. Dat verschil bepaalt of de Eerste Kamer zelfstandig kan tegenhouden.
-/

namespace Wetgeving.Grondwet

/-- Besluiten waarvoor twee derden van de uitgebrachte stemmen nodig is. -/
inductive Zwaar where
  /-- Iemand van de erfopvolging uitsluiten (art. 29 lid 2). -/
  | uitsluitenErfopvolging
  /-- Een Koning benoemen als er geen opvolger is (art. 30). -/
  | benoemingKoning
  /-- Uitkeringen aan leden van het koninklijk huis (art. 40 lid 3). -/
  | uitkeringKoninklijkHuis
  /-- Voorzieningen voor (gewezen) Kamerleden (art. 63). -/
  | geldKamerleden
  /-- Een verdrag dat van de Grondwet afwijkt (art. 91 lid 3). -/
  | afwijkendVerdrag
  /-- De Grondwet veranderen, tweede lezing (art. 137 lid 3). -/
  | grondwetsherziening
  /-- De aangenomen veranderingen en de rest van de Grondwet aan elkaar aanpassen (art. 138 lid 2). -/
  | aanpassingGrondwet
  deriving DecidableEq, Repr

/-- Over de erfopvolging beslist de verenigde vergadering (art. 29 lid 2 en 30 lid 1 en 2); over de rest beide kamers. -/
def Zwaar.inVerenigdeVergadering : Zwaar → Bool
  | .uitsluitenErfopvolging | .benoemingKoning => true
  | _ => false

/-- Is het besluit genomen, gelet op de stemmen in beide kamers? -/
def Zwaar.aangenomen (z : Zwaar) (tweedeKamer eersteKamer : Stemming) : Bool :=
  if z.inVerenigdeVergadering then tweederde (verenigd tweedeKamer eersteKamer)
  else tweederde tweedeKamer && tweederde eersteKamer

/-- Twee derden in elke kamer volstaat altijd. -/
theorem Zwaar.voldoende (z : Zwaar) (t e : Stemming) (ht : tweederde t = true) (he : tweederde e = true) :
    z.aangenomen t e = true := by
  unfold Zwaar.aangenomen
  split
  · exact tweederde_verenigd t e ht he
  · simp [ht, he]

/-- Buiten de verenigde vergadering kan de Eerste Kamer elk van deze besluiten alleen al tegenhouden. -/
theorem Zwaar.vetoEersteKamer (z : Zwaar) (hz : z.inVerenigdeVergadering = false) (t e : Stemming)
    (he : tweederde e = false) : z.aangenomen t e = false := by simp [Zwaar.aangenomen, hz, he]

/-- In de verenigde vergadering niet: zijn alle 150 leden van de Tweede Kamer vóór, dan maakt het niet uit wat de Eerste Kamer
stemt. Zo kan iemand van de troonopvolging worden uitgesloten tegen de zin van de hele Eerste Kamer. -/
theorem Zwaar.eersteKamerOverstemd (v n : Nat) (h : v + n ≤ 75) :
    Zwaar.uitsluitenErfopvolging.aangenomen ⟨150, 150, 150, 0⟩ ⟨75, v + n, v, n⟩ = true := by
  show tweederde (verenigd ⟨150, 150, 150, 0⟩ ⟨75, v + n, v, n⟩) = true
  rw [tweederde_iff]
  simp only [verenigd]
  omega

/-- Voor een gewone wet geldt geen van beide: 76 en 38 stemmen volstaan, en daarmee is geen enkel zwaar besluit te nemen. -/
theorem Zwaar.gewoneMeerderheidTekort (z : Zwaar) :
    z.aangenomen ⟨150, 150, 76, 74⟩ ⟨75, 75, 38, 37⟩ = false := by cases z <;> decide

end Wetgeving.Grondwet
