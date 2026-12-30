import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Goederenkrediet

/-!
# Scenario: de tv op afbetaling

Noor koopt op 2 maart 2026 in een webwinkel een tv van € 1.200. Zij betaalt in twaalf maanden via het krediet dat de winkel regelt, tegen 14% per jaar, en de winkel houdt de eigendom tot alles is betaald. De tv komt op 4 maart. Noor is getrouwd met Sem,
die van niets weet. Op 16 maart mailt zij de winkel dat zij van de koop af wil.

Is dit consumentenkrediet, en ook goederenkrediet? Mag de winkel 14% rekenen? Is Noor na haar mail ook van het krediet af? En wat had Sem kunnen doen als Noor de tv had willen houden? De personen en bedragen zijn verzonnen. Het scenario loopt door art. 1:88, 1:89,
6:230o, 7:57, 7:58, 7:67, 7:76 en 7:84 BW en art. 4 van het Besluit kredietvergoeding.
-/

namespace Wetgeving.BurgerlijkWetboek.Scenarios.TvOpAfbetaling

def gesloten : Dag := Datum.nr ⟨2026, 3, 2⟩

/-- De koop in twaalf termijnen, met eigendomsvoorbehoud. -/
def afbetaling : Goederenkrediet := { goed := voorbeeldFiets, begin' := Datum.nr ⟨2026, 3, 4⟩, laatsteTermijn := Datum.nr ⟨2027, 3, 4⟩, contantePrijs := 120000 }

/-- De winkel regelt het krediet, alleen voor deze tv. -/
def financiering : Aankoopfinanciering := { viaLeverancier := true, goedVermeld := true }

def webkoop : Consumentencontract := { sluiting := { afstandssysteem := true, opAfstandGesloten := true }, prestatie := .prijs 120000 }

def bedenktijd : Bedenktijd := { soort := .koop, gesloten := gesloten, levering := some (.enkel (Datum.nr ⟨2026, 3, 4⟩)), volledigGeinformeerd := some gesloten }

def mail : Herroeping := .verklaring (Datum.nr ⟨2026, 3, 16⟩) true

/-- Het is huurkoop en tegelijk consumentenkrediet, zodat titel 2A bij strijd voorgaat. Veertien procent is te veel: in 2026 is twaalf het maximum. De mail is op tijd (tot en met 18 maart), en daarmee vervalt ook het krediet. Had Noor de tv gehouden, dan had Sem de koop
kunnen vernietigen, omdat zijn toestemming ontbrak en de winkel niet had gevraagd of zij getrouwd was. -/
theorem uitkomst :
    afbetaling.huurkoop = true ∧ (afbetaling.alsKrediet false).regime = .volledig ∧
    kredietvergoedingMag .volgensRegeling (.vast gesloten) 1400 (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 4, 1⟩) = false ∧ kredietvergoedingMag .volgensRegeling (.vast gesloten) 1200 (Datum.nr ⟨2026, 3, 31⟩) (Datum.nr ⟨2026, 4, 1⟩) = true ∧
    webkoop.ontbonden bedenktijd [] mail = true ∧ webkoop.ontbonden bedenktijd [] (.verklaring (Datum.nr ⟨2026, 3, 19⟩) true) = false ∧ (afbetaling.alsKrediet false).eindigtMetKoop financiering (webkoop.ontbonden bedenktijd [] mail) .bedenktijd = true ∧
    art1_89_vernietigbaar .gehuwd false false false true (afbetaling.alsHandeling88 false) = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek.Scenarios.TvOpAfbetaling
