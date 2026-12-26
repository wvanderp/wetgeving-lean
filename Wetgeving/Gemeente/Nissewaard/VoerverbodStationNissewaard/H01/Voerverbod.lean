import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluit voerverbod bus- en metrostation Spijkenisse Centrum (CVDR746205/1)

Besluit van het college van 28 oktober 2025 op grond van APV 2:60 lid 1 (Gemeenteblad 2025, 474005, 5 november 2025). De overtreding rekent
`APVNissewaard2020.H2.art2_60_overtreding` uit.
-/

namespace Wetgeving.VoerverbodStationNissewaard

/-- Art. 2: de straten waartussen het gebied ligt. -/
@[artikel "2"]
def art2_grenzen : List String := ["P.J. Bliekstraat", "Centrumlaan", "Ruwaard van Puttenweg", "Schoutstraat"]

/-- Art. 2: de naam van de aangewezen plaats. -/
@[artikel "2"]
def art2_plaats : String := "bus- en metrostation Spijkenisse Centrum"

/-- Art. 2: de aangeduide dieren, "vogels en knaagdieren". -/
@[artikel "2"]
def art2_dieren : List String := ["vogel", "knaagdier"]

/-- Art. 3: in werking op de dag na uitgifte van het gemeenteblad van 5 november 2025, zonder einddatum. -/
@[artikel "3"]
def art3_looptijd : Looptijd := ⟨⟨2025, 11, 6⟩, none⟩

end Wetgeving.VoerverbodStationNissewaard
