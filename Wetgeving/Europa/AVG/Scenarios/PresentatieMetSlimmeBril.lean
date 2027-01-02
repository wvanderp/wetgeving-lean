import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Europa.AVG.H03.Informatie
import Wetgeving.Rijk.Auteurswet.H02.Straf
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen
import Wetgeving.Rijk.WetOpDeNaburigeRechten.Samenhang.Auteurswet

/-!
# Scenario: een presentatie opnemen met een slimme bril, en het iedereen vertellen

Een bezoeker zit in een zaaltje bij een presentatie. Hij draagt een bril met camera en microfoon en zegt vooraf hardop: "Ik neem dit op." Niemand maakt bezwaar. Is het daarmee in orde?

Voor het strafrecht is het grootste probleem weg: er is niets heimelijks meer. Maar weten is nog geen toestemming (art. 4 onder 11 AVG), en de spreker heeft ook rechten op zijn verhaal. Wat de rechter over de bril zelf
zei, staat bij [Rb. Amsterdam 24 december 2026](../../../../Rechtspraak/RechtbankAmsterdam/MetaBrilOfflimitsRb2026/README.md): de verkoper mag haar niet meer aanbieden, maar over wie haar draagt ging het verbod niet.

Artikelen: 139a, 139f Sr, 2, 4, 6, 9 en 13 AVG, 1, 16b en 31 Auteurswet, 2 Wet op de naburige rechten. De personen zijn verzonnen.
-/

namespace Wetgeving.AVG.Scenarios.PresentatieMetSlimmeBril

open WetboekVanStrafrecht (Beeld Geluid Opname Lezing441b Gespreksrol art139a art139f)

/-- De opname in het zaaltje. `gastheer`: wie de zaal gebruikt, vindt het goed. Of een luisteraar deelneemt aan een "gesprek" is open: de rol is invoer. -/
def opname (rol : Gespreksrol) (verteld gastheer : Bool) : Opname where
  beeld := some { plaats := .besloten, camera := .ingebouwd, kenbaar := verteld }
  geluid := some { rol, besloten := true, heimelijk := !verteld, opGezagGebruiker := gastheer }

/-- Verteld, en de gastheer vindt het goed: niets strafbaars, welke rol een luisteraar ook heeft. -/
theorem uitkomst (l : Lezing441b) (r : Gespreksrol) : (opname r true true).strafbaar l = [] := by cases l <;> cases r <;> decide

/-- **Variatie: verteld, maar de gastheer wil het niet.** Het beeld blijft vrij. Het geluid is strafbaar als een luisteraar in de zaal geen deelnemer is aan het gesprek. Stelt hij vragen en praat hij mee, dan niet. -/
theorem gastheerWeigert (l : Lezing441b) : (opname .buitenstaander true false).strafbaar l = [art139a] ∧ (opname .deelnemer true false).strafbaar l = [] := by
  cases l <;> decide

/-- **Variatie: niets gezegd, of een sticker over het lampje.** Dan is het heimelijk filmen op een besloten plaats. Hetzelfde geldt voor wie te laat binnenkomt en de aankondiging niet hoorde, als kenbaar per persoon wordt beoordeeld; de wet zegt dat niet. -/
theorem nietGezegd (l : Lezing441b) : (opname .deelnemer false true).strafbaar l = [art139f] ∧ (opname .buitenstaander false true).strafbaar l = [art139f, art139a] := by
  cases l <;> decide

/-- **Niemand maakte bezwaar: is dat toestemming?** Nee. Zwijgen is geen actieve handeling. Een handtekening bij de ingang is het wel. -/
theorem zwijgen : ({ actieveHandeling := false } : Toestemming).geldig = false ∧ rechtmatig (some (.toestemming { actieveHandeling := false })) = false ∧
    rechtmatig (some (.toestemming {})) = true := by decide

/-- **Is toestemming dan altijd nodig?** Ook niet. Is de opname alleen voor hemzelf, dan geldt de AVG niet. Is zij voor zijn werk, dan kan een gerechtvaardigd belang genoeg zijn, als het nodig is en de ander niet zwaarder weegt.
Zijn aankondiging telt dan pas als informatie als hij ook zegt wie hij is, waarvoor hij opneemt en hoe lang hij het bewaart. -/
theorem priveOfWerk : ({ buitengebied := some (.huishoudelijk true true) } : Verwerking).avgGeldt = false ∧
    ({ buitengebied := some (.huishoudelijk true false) } : Verwerking).avgGeldt = true ∧ rechtmatig (some (.gerechtvaardigdBelang true false false)) = true ∧
    ({ opTijd := true } : Inlichting).voldaan = false ∧ ({ opTijd := true, volledig := true } : Inlichting).voldaan = true := by decide

/-- **Variatie: iemand in de zaal vertelt over zijn ziekte.** Dan is een gerechtvaardigd belang niet genoeg; er moet een uitzondering van art. 9 zijn, zoals uitdrukkelijke toestemming. -/
theorem vraagOverZiekte : rechtmatig (some (.gerechtvaardigdBelang true false false)) (bijzonder := true) = false ∧
    rechtmatig (some (.toestemming {})) (bijzonder := true) (uitzonderingArt9 := true) = true := by decide

/-- **De rechten van de spreker.** Voor thuis mag hij de tekst vastleggen (Auteurswet), maar voor het optreden zelf is toestemming nodig, als voordragen van een eigen tekst een uitvoering is (Wet op de naburige rechten). Met een ja van de
spreker is het in orde. -/
theorem spreker : Auteurswet.inbreuk .voordracht .verveelvoudigen false (some {}) = false ∧ WetOpDeNaburigeRechten.inbreuk .werk .opnemen false true = true ∧
    WetOpDeNaburigeRechten.inbreuk .werk .opnemen true true = false := by decide

/-- **Variatie: de presentatie gaat online.** Zonder toestemming van de spreker is dat inbreuk, en met opzet een misdrijf. Dat iedereen van de opname wist, helpt dan niet. Zegt de spreker "zet maar online", dan is er geen inbreuk. -/
theorem online : (Auteurswet.art31_straf true (Auteurswet.inbreuk .voordracht .openbaarMaken false (some {}))).isSome = true ∧
    (Auteurswet.art31_straf true (Auteurswet.inbreuk .voordracht .openbaarMaken true)).isSome = false := by decide

end Wetgeving.AVG.Scenarios.PresentatieMetSlimmeBril
