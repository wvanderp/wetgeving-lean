import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen

namespace Wetgeving.WetOpenbareManifestaties

/-- Wom art. 3 lid 1: samenkomsten tot het belijden van godsdienst of levensovertuiging
op openbare plaatsen waarvoor de gemeenteraad regels over kennisgeving vaststelt. -/
@[artikel "3" 1]
def art3_lid1_bereik (openbarePlaats : Bool) (soort : Manifestatie) : Bool :=
  openbarePlaats && decide (soort = .godsdienstigeOfLevensbeschouwelijkeSamenkomst)

/-- Wom art. 3 lid 2: voor een reeks op vooraf bepaalbare tijdstippen, uitgaande van een
kerkgenootschap, een zelfstandig onderdeel daarvan of een genootschap op geestelijke grondslag,
volstaat één kennisgeving voor de reeks. -/
@[artikel "3" 2]
def art3_lid2_eenmaligVoldoende (openbarePlaats : Bool) (soort : Manifestatie)
    (regelmatigOpVoorafBepaalbareTijdstippen kwalificerendGenootschap : Bool) : Bool :=
  art3_lid1_bereik openbarePlaats soort && regelmatigOpVoorafBepaalbareTijdstippen &&
    kwalificerendGenootschap

/-- Wom art. 4 lid 1: vergaderingen en betogingen op openbare plaatsen waarvoor de
gemeenteraad regels over kennisgeving vaststelt. -/
@[artikel "4" 1]
def art4_lid1_bereik (openbarePlaats : Bool) (soort : Manifestatie) : Bool :=
  openbarePlaats && (decide (soort = .vergadering) || decide (soort = .betoging))

/-- De procedureonderdelen die de gemeenteraad volgens Wom art. 3 lid 3 en art. 4 lid 2
bij verordening regelt. -/
structure Kennisgevingsregels where
  regeltGevallenSchriftelijkeKennisgeving : Bool
  regeltTijdstip : Bool
  regeltGegevens : Bool
  regeltOntvangstbewijs : Bool
  verlangtInhoudVanBelijdenOfUiting : Bool
  deriving DecidableEq, Repr

/-- Wom art. 3 leden 3–4 en art. 4 leden 2–3: minimumeisen voor de regels en de grens
aan de te verlangen gegevens. -/
@[artikel "3"]
def art3_kennisgevingsregelsVoldoen (r : Kennisgevingsregels) : Bool :=
  r.regeltGevallenSchriftelijkeKennisgeving && r.regeltTijdstip && r.regeltGegevens &&
    r.regeltOntvangstbewijs && !r.verlangtInhoudVanBelijdenOfUiting

end Wetgeving.WetOpenbareManifestaties
