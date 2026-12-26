import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bestuur
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bevoegdheid
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Werkwijze
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Advies
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H07b.Overheid

/-!
# Samenhang: de Wet op de ondernemingsraden

Drie bepalingen van de Wet op de rechterlijke organisatie steunen op de Wet op de ondernemingsraden: art. 66 lid 1 (de ondernemingskamer), art. 66 lid 3 (een kamer in Den
Haag voor het hof Amsterdam zelf) en art. 15 lid 5 (de zienswijze van de ondernemingsraad bij de benoeming van een gerechtsbestuurder).
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open WetOpDeRechterlijkeIndeling (Gerechtshof)
open WetOpDeOndernemingsraden (Adviesrecht BesluitNaAdvies beroepshof art26_beroepOpen art46d_h_rechtbank)

/-- Art. 66 lid 1 en 3: de kamer voor het beroep van een ondernemingsraad. `van`: het gerechtshof waarvan het de raad is, als dat zo is. -/
def kamerOndernemingsraad (van : Option Gerechtshof) : Kamer := if van = some .amsterdam then .ondernemingszakenDenHaag else .ondernemingskamer

/-- **De twee wetten wijzen hetzelfde hof aan.** Waar art. 26 lid 1 en 46d onder i Wet op de ondernemingsraden het beroep laten instellen, daar heeft art. 66 ook de kamer
gemaakt, en die kamer is in beide gevallen even zwaar bezet: drie rechters en twee deskundigen. -/
theorem kamerOndernemingsraad_juist (van : Option Gerechtshof) : (kamerOndernemingsraad van).alleenHof = some (beroepshof van) ∧
    (kamerOndernemingsraad van).samenstelling = ⟨3, 2⟩ := by
  unfold kamerOndernemingsraad beroepshof; split <;> decide

/-- Wanneer art. 66 lid 1 de ondernemingskamer aanwijst voor een zaak van de ondernemingsraad: alleen bij het beroep van art. 26, dus niet bij een advies over een
bestuurder (art. 30 Wet op de ondernemingsraden). -/
def ondernemingszaakVan (a : Adviesrecht) : Option Ondernemingszaak := if a.metBeroep then some .ondernemingsraden else none

/-- **De raad van een bedrijf dat een directeur ontslaat, vindt bij de ondernemingskamer geen gehoor**, die van een bedrijf dat verhuist wel, en dan binnen een maand. -/
theorem ondernemingskamer_welkAdvies : ondernemingszaakVan (.art30 .ontslag) = none ∧ ondernemingszaakVan (.art25 .verplaatsing) = some .ondernemingsraden ∧
    let b : BesluitNaAdvies := ⟨false, Datum.nr ⟨2026, 3, 2⟩, true, false⟩
    art26_beroepOpen b false (Datum.nr ⟨2026, 4, 2⟩) = true ∧ art26_beroepOpen b false (Datum.nr ⟨2026, 4, 3⟩) = false := by decide +kernel

/-- **Bij de benoeming van een gerechtsbestuurder heeft de ondernemingsraad twee keer een stem, maar geen van beide bindt.** Het bestuur meldt zijn zienswijze aan de Raad voor de
rechtspraak (art. 15 lid 5); ontbreekt die, dan klopt de aanbeveling niet. Over een bestuurder adviseert een raad ook volgens art. 30 Wet op de ondernemingsraden, en ook
daar zonder beroep bij de ondernemingskamer. -/
theorem zienswijze_nietBindend (gehoord : Bool) : art15_lid5_aanbevelingInOrde gehoord false = false ∧ (Adviesrecht.art30 .benoeming).metBeroep = false := by
  cases gehoord <;> decide

/-- Een rechtbank die met haar eigen raad naar de kantonrechter gaat, komt bij een rechtbank waarvan het hoger beroep naar hetzelfde hof gaat als het hare (art. 60). -/
theorem kantonrechter_zelfdeHof (g : Rechtsgebied) (v : Bool) (r : WetOpDeRechterlijkeIndeling.Rechtbank) :
    art60_lid1_hof g v (art46d_h_rechtbank r) = art60_lid1_hof g v r := by
  unfold art60_lid1_hof; cases r <;> rfl

end Wetgeving.WetOpDeRechterlijkeOrganisatie
