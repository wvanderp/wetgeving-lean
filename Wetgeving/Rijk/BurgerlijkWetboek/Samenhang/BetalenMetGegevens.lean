import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.DigitaleInhoud

/-!
# Burgerlijk Wetboek en AVG: betalen met persoonsgegevens, en gezondheidsgegevens bij bewind

Art. 7:50ab lid 5 BW zegt wat er met het contract gebeurt als de consument zijn toestemming intrekt op grond van art. 7 lid 3 AVG. Art. 1:432a lid 7 BW laat de gemeente gezondheidsgegevens gebruiken voor haar advies over
beschermingsbewind, ondanks art. 9 AVG.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Wie met zijn gegevens betaalde en zijn toestemming intrekt, is van het contract af, en het bedrijf mag de gegevens niet meer op die toestemming gebruiken.** Betaalde hij ook geld, dan blijft het contract bestaan, maar
ook dan stopt het gebruik. -/
theorem art7_50ab_toestemmingIngetrokken (t : DigitaleTegenprestatie) (a : AVG.Toestemming) (h : a.ingetrokken = true) :
    art7_50ab_lid5_gebonden t a.ingetrokken = t.betaald ∧ AVG.rechtmatig (some (.toestemming a)) = false := by
  simp [art7_50ab_lid5_gebonden, AVG.rechtmatig, AVG.Grondslag.geldt, AVG.Toestemming.geldig, h]

/-- **Een adres dat alleen nodig is om te bezorgen, is geen betaling, en de winkel hoeft er geen toestemming voor te vragen.** De AVG geldt er wel voor. Wil de winkel meer met de gegevens, dan betaalt de klant ermee. -/
theorem gegevens_nodigOfBetaling : (DigitaleTegenprestatie.persoonsgegevens true).telt = false ∧ (DigitaleTegenprestatie.persoonsgegevens false).telt = true ∧
    ({} : AVG.Verwerking).avgGeldt = true ∧ AVG.rechtmatig (some (.overeenkomst true)) = true ∧ AVG.rechtmatig (some (.overeenkomst false)) = false := by decide

/-- **De gemeente mag iemands ziekte alleen noemen als zij mag adviseren en het voor dat advies nodig is.** Dat adviseren haar taak is, is voor gezondheidsgegevens niet genoeg. -/
theorem art1_432a_gezondheidMetAVG (g : Gemeenteadvies) (n : Bool) :
    AVG.rechtmatig (some (.publiekeTaak true true)) (bijzonder := true) (uitzonderingArt9 := g.magGezondheidsgegevens n) = true ↔ g.magAdviseren = true ∧ n = true := by
  simp [AVG.rechtmatig, AVG.Grondslag.geldt, Gemeenteadvies.magGezondheidsgegevens]

end Wetgeving.BurgerlijkWetboek
