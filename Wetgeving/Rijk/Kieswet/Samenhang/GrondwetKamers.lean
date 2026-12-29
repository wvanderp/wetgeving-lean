import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.Kieswet.HP.Zetelverdeling
import Wetgeving.Rijk.Kieswet.HV.Opvolging

/-!
# De Kieswet en de Grondwet: verkiezing, geloofsbrieven en vervanging van Kamerleden

Art. 53, 57a en 58 Grondwet laten de uitwerking aan de wet. Hier staat wat de Kieswet daarmee doet (art. P 5, P 7, V 4 en X 10).
-/

namespace Wetgeving.Kieswet

/-- **De kiesdrempel is een grens die alleen de wet zelf mag stellen.** Art. 53 lid 1 Grondwet vraagt evenredigheid "binnen door de wet te
stellen grenzen". Bij 150.000 stemmen en 150 zetels is de kiesdeler 1000 (art. P 5). Een lijst met 999 stemmen krijgt in de Tweede
Kamer niets, ook geen restzetel (art. P 7 lid 2); met 1000 stemmen heeft zij er een. Bij een ander orgaan met evenveel zetels had de
lijst met 999 stemmen wel een restzetel gekregen. -/
theorem art_P7_grondwet53 :
    let lijsten (klein : Nat) : List Lijst := [⟨150000 - klein, 150⟩, ⟨klein, 150⟩]
    Grondwet.art53_lid1_grenzen.nageleefd (some .wet) = true ∧
      Grondwet.art53_lid1_grenzen.nageleefd (some .krachtensWet) = false ∧
      art_P5_kiesdeler (lijsten 999) 150 = (150000, 150) ∧
      stelselVoor .tweedeKamer 150 = .gemiddelden true ∧
      zetelverdeling .tweedeKamer 150 (lijsten 999) = [150, 0] ∧
      zetelverdeling .tweedeKamer 150 (lijsten 1000) = [149, 1] ∧
      zetelverdeling .gemeenteraad 150 (lijsten 999) = [149, 1] := by decide +kernel

/-- **De Kieswet begrenst wat een kamer over de verkiezing mag beslissen.** Volgens art. 58 Grondwet beslist de kamer zelf ook geschillen over
de verkiezing, "met inachtneming van bij de wet te stellen regels". Art. V 4 is zo'n regel: bij een tussentijdse benoeming staat het
verloop van de verkiezing niet meer ter discussie, en de geldigheid van de kandidatenlijsten nooit. Of het lid aan de vereisten
voldoet, onderzoekt de kamer altijd. -/
theorem art_V4_grondwet58 (kamer : Grondwet.Kamer) (tussentijds : Bool) :
    Grondwet.art58_beslist kamer kamer .verkiezingZelf = true ∧
      (art_V4_onderzoekt tussentijds .verloopOfUitslagVerkiezing = true ↔ tussentijds = false) ∧
      art_V4_onderzoekt tussentijds .geldigheidKandidatenlijst = false ∧
      art_V4_onderzoekt tussentijds .vereistenLidmaatschap = true ∧
      art_V4_onderzoekt tussentijds .onverenigbareBetrekking = true := by
  cases kamer <;> cases tussentijds <;> decide

/-- **Een ziek Kamerlid wordt niet altijd vervangen.** Art. 57a Grondwet noemt ziekte zonder ondergrens. Art. X 10 lid 2 geeft alleen
tijdelijk ontslag als het lid naar verwachting acht weken of langer uitvalt. Het lid is dan 113 dagen na de bekendmaking terug, ook als
het nog ziek is. Voor een andere reden dan ziekte of zwangerschap staat de Grondwet geen regeling toe. -/
theorem art_X10_grondwet57a (bekendmaking : Dag) :
    Grondwet.art57a_vervanging .wet .ziekte = true ∧ Grondwet.art57a_vervanging .wet .andere = false ∧
      art_X10_lid2_ingang false bekendmaking = none ∧
      (art_X10_lid2_ingang true bekendmaking).map art_X10_lid3_terug = some (bekendmaking + 113) := by
  simp [art_X10_lid2_ingang, art_X10_lid3_terug, weken, Nat.add_assoc]
  decide

end Wetgeving.Kieswet
