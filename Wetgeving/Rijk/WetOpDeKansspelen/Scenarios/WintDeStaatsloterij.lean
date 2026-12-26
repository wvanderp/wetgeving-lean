import Wetgeving.Rijk.BeschikkingStaatsloterij.H01.Voorschriften
import Wetgeving.Rijk.WetInkomstenbelasting2001.H05.SparenEnBeleggen
import Wetgeving.Rijk.WetOpDeKansspelbelasting.H05.Heffing
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Deelnemen
import Wetgeving.Rijk.WetOpDeKansspelen.Titel2.Staatsloterij
import Wetgeving.Rijk.WetOpDeKansspelen.Titel7.Speelschuld

/-!
# Scenario: iemand wint de staatsloterij

Een inwoner van 36 jaar koopt via internet een staatslot van € 15. Bij de trekking van 10 juni 2026 valt er een prijs van € 1.000.000 op, en het
geld komt een week later binnen. De inwoner heeft geen partner en had al € 40.000 spaargeld.

**Mag dit?** Gokken aanbieden is verboden, tenzij er een vergunning is (Wet op de kansspelen, art. 1). Voor de staatsloterij is die er
(art. 8 en 9). Dan mag de inwoner meespelen, en is de prijs bij de rechter op te eisen (art. 39).
Dat kan tot en met 10 juni 2027: na een jaar vervalt de prijs (art. 38).

**Welke belasting?** De loterij houdt 37,8% kansspelbelasting in: € 378.000. De inwoner krijgt € 622.000 en hoeft voor die belasting zelf geen
aangifte te doen (Wet op de kansspelbelasting, art. 1, 5 en 6). Belooft de loterij het miljoen "belastingvrij", dan betaalt zij € 607.717,04
extra aan de Belastingdienst (art. 5 lid 2).

**En daarna?** Wat op 1 januari nog op de bank staat, telt mee in box 3 (Wet inkomstenbelasting 2001, art. 5.2). Over 2026 kost de prijs
dus niets, want zij kwam na 1 januari. Voor 2027 staan de cijfers nog niet in het Basiswettenbestand. Met die van 2026 zou het ongeveer
€ 2.972 zijn, als alles op de bank blijft.

De inwoner en de bedragen zijn verzonnen. Dat de prijs zelf geen inkomen is in box 1, staat niet met zoveel woorden in de wet en is hier niet bewezen.
-/

namespace Wetgeving.WetOpDeKansspelen.Scenarios.WintDeStaatsloterij

open WetOpDeKansspelbelasting (Winst art1_winnaar heffingswijze belasting netto art5_lid2_belasting)
open WetInkomstenbelasting2001 (Vermogen box3 metBijschrijving)
open BeschikkingStaatsloterij (art3_10_11_aanbod art3_15_magMeedoen art3_19_magUitkeren)

/-- De staatsloterij als gelegenheid van art. 1: prijzen, toeval, geen invloed, en open voor iedereen. -/
def staatsloterij : Gelegenheid where
  prijzenOfPremies := true
  kansbepaling := true
  overwegendeInvloed := false

/-- De trekking: van € 30 miljoen inleg gaat € 19,5 miljoen (65%) naar prijzen. -/
def trekking : Loterij where
  trekkingOpNummer := true
  inleg := 3000000000
  prijzen := 1950000000

/-- Hetzelfde spel voor de belasting: een loterij met een andere vergunning dan die voor online gokken, gespeeld via internet. -/
def spel : WetOpDeKansspelbelasting.Kansspel := WetOpDeKansspelbelasting.loterij (some .andere) (elektronisch := true)

def geboren : Datum := ⟨1990, 3, 14⟩
def trekkingsdag : Datum := ⟨2026, 6, 10⟩
def uitbetaling : Datum := ⟨2026, 6, 17⟩

/-- Een prijs van € 1.000.000 op een lot van € 15. -/
def winst : Winst := ⟨100000000, 1500⟩

/-- Het spaargeld zonder de prijs: steeds € 40.000. -/
def spaargeld : Datum → Vermogen := fun _ => { banktegoeden := 4000000 }

/-- Het spaargeld met de prijs, na belasting. -/
def spaargeldMetPrijs : Datum → Vermogen := metBijschrijving spaargeld (netto .g winst) uitbetaling

/-- Waarom het mag: het is een kansspel, zonder vergunning zou het verboden zijn, en met vergunning mag aanbieden en meespelen. De loterij
voldoet aan de eis van 60% en aan de grenzen voor trekkingen en lotprijs. De inwoner is oud genoeg en kan de prijs een jaar lang opeisen. -/
theorem waaromHetMag :
    art1_lid1_a_verboden staatsloterij false = true ∧ art1_lid1_a_verboden staatsloterij true = false ∧
    art1_lid1_c_meespelenVerboden staatsloterij true true = false ∧
    art8_lid2_staatsloterij trekking = true ∧ art3_10_11_aanbod 16 1500 = true ∧
    art3_15_magMeedoen geboren trekkingsdag = true ∧ art3_19_magUitkeren geboren uitbetaling = true ∧
    art39_prijsOpeisbaar true { uitSpelOfWeddenschap := true } = true ∧
    art38_vervallen true trekkingsdag ⟨2027, 6, 10⟩ = false ∧ art38_vervallen true trekkingsdag ⟨2027, 6, 11⟩ = true := by
  decide

/-- De belasting: de loterij houdt € 378.000 in en de inwoner krijgt € 622.000. Een "belastingvrij" miljoen kost de loterij € 607.717,04
extra. Box 3 kost over 2026 niets. Met dezelfde cijfers zou het op 1 januari 2027 € 2.972,23 zijn; zonder de prijs was het nul. -/
theorem uitkomst :
    art1_winnaar spel true .g = true ∧ heffingswijze .g = .inhouding ∧
    belasting .g winst = 37800000 ∧ netto .g winst = 62200000 ∧ art5_lid2_belasting winst.prijs = 60771704 ∧
    box3 spaargeldMetPrijs 2026 = 0 ∧ box3 spaargeldMetPrijs 2027 = 297223 ∧ box3 spaargeld 2027 = 0 := by
  decide

end Wetgeving.WetOpDeKansspelen.Scenarios.WintDeStaatsloterij
