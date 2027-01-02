import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Ongevallen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Toezicht

/-!
# Arbeidsomstandighedenwet en AVG: gezondheidsgegevens bij een ongeval

Een ernstig ongeval melden is een wettelijke plicht, en dus een grondslag (art. 6 lid 1 onder c AVG). Voor gegevens over gezondheid is ook een uitzondering op art. 9 AVG nodig; die geeft art. 9 lid 5 van de wet.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- **De meldplicht alleen is niet genoeg om iemands letsel op te schrijven**: zonder geheimhouding, of als het niet nodig is, mag het niet, hoe verplicht de melding ook is. -/
theorem art9_lid5_metAVG (voorMelding noodzakelijk geheimhouding : Bool) :
    AVG.rechtmatig (some (.wettelijkePlicht true true)) (bijzonder := true) (uitzonderingArt9 := art9_lid5_gezondheidVerwerken voorMelding noodzakelijk geheimhouding) = true ↔
      voorMelding = true ∧ noodzakelijk = true ∧ geheimhouding = true := by
  cases voorMelding <;> cases noodzakelijk <;> cases geheimhouding <;> decide

/-- **Ook de inspecteur mag een medisch dossier niet zomaar inzien**: alleen na een ongeval dat gemeld moest worden, als het nodig is, en met een geheimhoudingsplicht. -/
theorem art24_lid10_metAVG (o : Ongeval) (n g : Bool) :
    AVG.rechtmatig (some (.publiekeTaak true true)) (bijzonder := true) (uitzonderingArt9 := gezondheidsgegevensToezicht o n g) = true ↔ o.melden = true ∧ n = true ∧ g = true := by
  simp [AVG.rechtmatig, AVG.Grondslag.geldt, gezondheidsgegevensToezicht, and_assoc]

end Wetgeving.Arbeidsomstandighedenwet
