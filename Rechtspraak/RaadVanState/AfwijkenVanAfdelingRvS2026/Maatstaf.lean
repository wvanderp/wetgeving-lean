import Basis.Verwijzing

/-!
# ABRvS 2 december 2026: mag een rechtbank van de Afdeling afwijken?

Bron: [ECLI:NL:RVS:2026:7132](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2026:7132), r.o. 8.1. De zaak gaat
over beslistermijnen bij de hersteloperatie toeslagen.
-/

namespace Rechtspraak.AfwijkenVanAfdelingRvS2026

/-- R.o. 8.1: redenen die "bijvoorbeeld" een afwijking kunnen dragen. De lijst is niet uitputtend. -/
@[overweging "8.1"]
inductive Reden where
  | gewijzigdeWetgeving
  | gewijzigdeMaatschappelijkeOpvattingen
  | ongewensteOfOnrechtvaardigeResultaten
  | anders
  deriving DecidableEq, Repr

/-- R.o. 8.1: de rechtbank mag afwijken; "[v]an belang is dat de rechtbank de afwijking motiveert". Of de motivering ook
overtuigt, is een tweede vraag, die de Afdeling in hoger beroep zelf beantwoordt. -/
@[overweging "8.1"]
def magAfwijken (redenen : List Reden) : Bool := !redenen.isEmpty

end Rechtspraak.AfwijkenVanAfdelingRvS2026
