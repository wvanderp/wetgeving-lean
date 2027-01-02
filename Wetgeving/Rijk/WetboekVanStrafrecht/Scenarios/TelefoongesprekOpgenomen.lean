import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Rijk.UitvoeringswetAVG.H04.Journalistiek
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen

/-!
# Scenario: een telefoongesprek opnemen zonder het te zeggen

Iemand belt met zijn huisbaas en neemt het gesprek op. Hij zegt er niets over. Mag dat?

Ja. Het strafrecht beschermt tegen wie meeluistert, niet tegen wie meepraat. Dat is anders voor een ander die opneemt, en voor een bedrijf geldt ook de AVG.

Artikelen: 139a, 139c, 139d, 139e en 139f Sr, 2, 6 en 13 AVG, 43 Uitvoeringswet AVG. De personen zijn verzonnen.
-/

namespace Wetgeving.WetboekVanStrafrecht.Scenarios.TelefoongesprekOpgenomen

/-- Een opname van een telefoongesprek. -/
def gesprek (rol : Gespreksrol) : Geluid := { rol, besloten := true, telefoon := true }

/-- De huurder die zelf belt, mag stiekem opnemen. Ook de huisbaas aan de andere kant mag dat. -/
theorem uitkomst : (gesprek .deelnemer).strafbaar = [] := by decide

/-- **Variatie: een privégesprek bewaren.** Voor zuiver persoonlijk gebruik geldt de AVG niet. Hij hoeft de huisbaas dus ook daarna niets te vertellen. -/
theorem prive : ({ buitengebied := some (.huishoudelijk true true) } : AVG.Verwerking).avgGeldt = false := by decide

/-- **Variatie: een jaloerse partner zet spionagesoftware op de telefoon.** Het meeluisteren is een misdrijf met twee jaar, het plaatsen ook, en het doorvertellen nog een. -/
theorem spionagesoftware : (gesprek .buitenstaander).strafbaar = [art139c] ∧ art139d_lid1_vervuld true true = true ∧ art139e_vervuld true true false true false = true ∧
    art139c.gevangenis = jaar 2 ∧ art139d_lid1.straf = art139c.straf := by decide

/-- **Variatie: de telefoon staat op de luidspreker en een huisgenoot neemt op.** Dan neemt hij een gesprek in de kamer op, niet de lijn: zes maanden in plaats van twee jaar. -/
theorem luidspreker : ({ gesprek .buitenstaander with telefoon := false }).strafbaar = [art139a] ∧ art139a.gevangenis * 4 = art139c.gevangenis := by decide

/-- **Variatie: een AI-notulist luistert mee.** De beller laat een dienst het gesprek opnemen. Gaat dat via zijn eigen aansluiting, dan mag het. Belt hij met de telefoon van een ander, dan hangt het aan het woord
"wederrechtelijk": de wet noemt alleen de houder van de aansluiting. -/
theorem notulist (w : Bool) : let dienst (eigenLijn : Bool) := { gesprek .inOpdrachtVanDeelnemer with aansluitingVanOpnemer := eigenLijn, wederrechtelijk := w }
    (dienst true).strafbaar = [] ∧ (dienst false).strafbaar = (if w then [art139c] else []) := by cases w <;> decide

/-- **Variatie: de klantenservice neemt op.** Strafbaar is dat niet, want het bedrijf praat zelf mee. Maar het kan zich niet op huiselijk gebruik beroepen: het moet vooraf zeggen dat het opneemt en waarom, en een
grondslag hebben. Zwijgen is hier dus wel verboden. -/
theorem klantenservice : (gesprek .deelnemer).strafbaar = [] ∧ ({ buitengebied := some (.huishoudelijk false true) } : AVG.Verwerking).avgGeldt = true ∧
    UitvoeringswetAVG.informatieplichtGeschonden false {} = true ∧ UitvoeringswetAVG.informatieplichtGeschonden false { volledig := true, opTijd := true } = false ∧
    AVG.rechtmatig (some (.gerechtvaardigdBelang true false false)) = true := by decide

/-- **Variatie: een journalist.** Die hoeft het achteraf ook onder de AVG niet te melden, maar heeft wel een grondslag nodig. -/
theorem journalist : UitvoeringswetAVG.informatieplichtGeschonden true {} = false ∧ UitvoeringswetAVG.art43_rechtmatig none false true = false := by decide

/-- **Variatie: het fragment gaat online.** Delen is niet strafbaar als de opname zelf mocht (art. 139e). De AVG geldt dan wel, en zonder grondslag mag het niet. Opnemen mag dus eerder dan delen. -/
theorem online : art139e_vervuld (uitWederrechtelijkAfluisteren := false) true false true false = false ∧
    ({ buitengebied := some (.huishoudelijk true false) } : AVG.Verwerking).avgGeldt = true ∧ AVG.rechtmatig none = false := by decide

/-- **Variatie: videobellen.** Het geluid mag, het beeld is de vraag. De wet vraagt of de *aanwezigheid van het hulpmiddel* kenbaar is, niet of de ander weet dat er wordt opgenomen. Telt de camera waar de ander zelf
voor zit, dan is het vrij; telt de verborgen schermopname, dan is het heimelijk filmen in een woning, als het ook wederrechtelijk is. -/
theorem videobellen (l : Lezing441b) : let scherm (kenbaar : Bool) : Opname := { geluid := some (gesprek .deelnemer), beeld := some { plaats := .woning, camera := .ingebouwd, kenbaar } }
    (scherm true).strafbaar l = [] ∧ (scherm false).strafbaar l = [art139f] := by cases l <;> decide

end Wetgeving.WetboekVanStrafrecht.Scenarios.TelefoongesprekOpgenomen
