import Wetgeving.Rijk.WetOpDeKansspelbelasting.H05.Heffing
import Wetgeving.Rijk.WetOpDeKansspelen.Titel6.Sancties
import Wetgeving.Rijk.WetOpDeKansspelen.Titel7.Speelschuld

/-!
# Scenario: iemand wint een loterij zonder vergunning

Een café houdt elke week een loterij voor alle bezoekers, zonder vergunning. Een vaste gast weet dat, koopt een lot van € 10 en wint € 2.000.

**Mag dit?** Nee. Het café mag de loterij niet geven en de gast mag niet meespelen, omdat die weet dat er geen vergunning is (Wet op de
kansspelen, art. 1 lid 1 onder a en c). Wist de gast het niet, dan was alleen het café in overtreding.

**Wat zijn de gevolgen?** Het café riskeert een hoge boete en, bij opzet, vervolging voor een misdrijf (art. 35a en 36). Ook de gast is te
beboeten en strafbaar, maar lichter: hooguit een boete van de derde categorie (art. 35b en 36a).

**Kan de gast de prijs opeisen?** Dat staat niet vast. Is een loterij een "spel" in de zin van art. 7A:1825 van het Burgerlijk Wetboek, dan niet
(art. 39). Valt zij daarbuiten, dan staat dat artikel niet in de weg. Rechters lazen het verschillend; zie BEVINDINGEN.md.

**En de belasting?** Die geldt gewoon. Ook een illegale prijs is belast: het café moet € 756 inhouden en de gast houdt € 1.244 over.

Was dezelfde loterij alleen voor een vriendengroep, zonder bedrijf erachter, dan was er geen vergunning nodig (art. 2 onder a).
-/

namespace Wetgeving.WetOpDeKansspelen.Scenarios.WintIllegaleLoterij

open WetOpDeKansspelbelasting (Winst art1_winnaar heffingswijze belasting netto)

/-- De loterij van het café: open voor iedereen en bedrijfsmatig. -/
def cafeloterij : Gelegenheid where
  prijzenOfPremies := true
  kansbepaling := true
  overwegendeInvloed := false

/-- Een prijs van € 2.000 op een lot van € 10. -/
def winst : Winst := ⟨200000, 1000⟩

/-- Het café en de gast overtreden art. 1 en zijn allebei te beboeten en te straffen, de gast lichter. Of de prijs is op te eisen, hangt af van
de lezing van art. 7A:1825. Belast is zij hoe dan ook. Een gast die van niets wist, overtreedt niets, en onder vrienden is dezelfde loterij
toegestaan. -/
theorem uitkomst :
    art1_lid1_a_verboden cafeloterij false = true ∧ art1_lid1_c_meespelenVerboden cafeloterij false true = true ∧
    art1_lid1_c_meespelenVerboden cafeloterij false false = false ∧
    hoogsteBoete (.art1_lid1 .gelegenheidGeven) = some .zesde ∧ strafbaarAls (.art1_lid1 .gelegenheidGeven) true = some .misdrijf ∧
    hoogsteBoete (.art1_lid1 .meespelen) = some .derde ∧ strafbaarAls (.art1_lid1 .meespelen) true = some .overtreding ∧
    art39_prijsOpeisbaar false { uitSpelOfWeddenschap := true } = false ∧
    art39_prijsOpeisbaar false { uitSpelOfWeddenschap := false } = true ∧
    art1_winnaar (WetOpDeKansspelbelasting.loterij none) true .g = true ∧ heffingswijze .g = .inhouding ∧
    belasting .g winst = 75600 ∧ netto .g winst = 124400 ∧
    art1_lid1_a_verboden { cafeloterij with publiekOpengesteld := false, bedrijfsmatig := false } false = false := by
  decide

end Wetgeving.WetOpDeKansspelen.Scenarios.WintIllegaleLoterij
