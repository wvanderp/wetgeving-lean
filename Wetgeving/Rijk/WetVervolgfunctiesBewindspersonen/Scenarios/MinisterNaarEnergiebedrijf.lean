import Wetgeving.Rijk.RegelingVervolgfunctiesBewindspersonen.H01.Procedure

/-!
# Scenario: een minister gaat naar een energiebedrijf

Een minister leidde ministerie 1 en was intensief betrokken bij het klimaatbeleid van ministerie 2. Op 23 februari 2026 volgt het ontslag. Op 21 april 2026
vraagt de oud-minister advies over een baan bij een energiebedrijf. Na een hoorzitting luidt het advies van 19 mei: niet aanvaardbaar. De oud-minister
aanvaardt de baan op 1 juni toch.

Mag dat? Wat komt er naar buiten? En met wie mag de oud-minister dan nog praten?

De personen en organisaties zijn verzonnen. Het scenario loopt door art. 2 tot en met 4 van de wet, het Besluit en de Regeling vervolgfuncties
bewindspersonen en de Algemene termijnenwet.
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen.Scenarios.MinisterNaarEnergiebedrijf

def ontslag : Dag := Datum.nr ⟨2026, 2, 23⟩

/-- Terrein 7 is het klimaatbeleid, terrein 8 de landbouw. -/
def oudMinister : Gewezen where
  ontslag := ontslag
  werk := [⟨1, ontslag⟩]
  betrokkenBij := [2]
  contactOver := [(2, 7)]

def aanvaard : Dag := Datum.nr ⟨2026, 6, 1⟩

def overstap : Overstap where
  persoon := oudMinister
  op := aanvaard
  advies := some .nietAanvaardbaar

/-- De overstap mag, ondanks het negatieve advies; zonder advies te vragen had het niet gemogen. Het college was op 19 mei net op tijd. Het advies en de
naam komen uiterlijk op 15 juni op de website, de gegevens zijn na 30 juni weg. -/
theorem uitkomst :
    overstap.volgensDeWet = true ∧ ({ overstap with advies := none } : Overstap).volgensDeWet = false ∧
    art2_hoorgelegenheden .nietAanvaardbaar = 2 ∧
    art2_adviesUiterlijk (Datum.nr ⟨2026, 4, 21⟩) { gehoord := true } = some (Datum.nr ⟨2026, 5, 19⟩) ∧
    art2_lid11_adviesOpenbaarUiterlijk (some aanvaard) = some (Datum.nr ⟨2026, 6, 15⟩) ∧
    BesluitVervolgfunctiesBewindspersonen.art3_gegevensBewaren (Datum.nr ⟨2026, 5, 19⟩) (Datum.nr ⟨2026, 7, 1⟩) false = false := by
  decide +kernel

/-- Bellen met het oude ministerie mag niet, waarover het ook gaat. Bij ministerie 2 mag het alleen niet over klimaat. Na 23 februari 2028 mag alles. Had de
oud-minister voor een provincie gekozen, dan had het verbod nooit gegolden. -/
theorem uitkomst_contact :
    art4_toegestaan oudMinister (some .privaatrechtelijke) aanvaard ⟨1, 8⟩ [] = false ∧
    art4_toegestaan oudMinister (some .privaatrechtelijke) aanvaard ⟨2, 7⟩ [] = false ∧
    art4_toegestaan oudMinister (some .privaatrechtelijke) aanvaard ⟨2, 8⟩ [] = true ∧
    art4_toegestaan oudMinister (some .privaatrechtelijke) (Datum.nr ⟨2028, 2, 23⟩) ⟨1, 8⟩ [] = false ∧
    art4_toegestaan oudMinister (some .privaatrechtelijke) (Datum.nr ⟨2028, 2, 24⟩) ⟨1, 8⟩ [] = true ∧
    art4_toegestaan oudMinister (some .provincie) aanvaard ⟨1, 8⟩ [] = true := by decide +kernel

end Wetgeving.WetVervolgfunctiesBewindspersonen.Scenarios.MinisterNaarEnergiebedrijf
