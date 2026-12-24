import Basis.Verwijzing

/-!
# Wet op de rechterlijke indeling: rechtbanken, gerechtshoven en ressorten

Bron: BWBR0002080, toestand 2023-01-01_0, geldend op 9 februari 2024. Art. 1, 2 en 14–17.
<https://wetten.overheid.nl/BWBR0002080/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeIndeling

/-- Art. 1: de elf rechtbanken, in de volgorde van de wet. Elke rechtbank heeft een gelijknamig arrondissement als
rechtsgebied (art. 3). -/
@[artikel "1"]
inductive Rechtbank where
  | amsterdam | denHaag | gelderland | limburg | middenNederland | noordHolland | noordNederland | oostBrabant
  | overijssel | rotterdam | zeelandWestBrabant
  deriving DecidableEq, Repr

/-- De plaats in de lijst van art. 1 (onder a = 0). -/
@[artikel "1"]
def Rechtbank.plaats (r : Rechtbank) : Nat := r.ctorIdx

/-- Art. 2: de vier gerechtshoven. -/
@[artikel "2"]
inductive Gerechtshof where
  | amsterdam | arnhemLeeuwarden | denHaag | sHertogenbosch
  deriving DecidableEq, Repr

/-- Art. 14–17: het ressort waarin een arrondissement ligt. -/
@[artikel "14", artikel "15", artikel "16", artikel "17"]
def Rechtbank.ressort : Rechtbank → Gerechtshof
  | .amsterdam | .noordHolland => .amsterdam
  | .gelderland | .middenNederland | .noordNederland | .overijssel => .arnhemLeeuwarden
  | .denHaag | .rotterdam => .denHaag
  | .limburg | .oostBrabant | .zeelandWestBrabant => .sHertogenbosch

end Wetgeving.WetOpDeRechterlijkeIndeling
