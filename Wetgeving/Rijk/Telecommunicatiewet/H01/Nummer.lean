import Basis.Verwijzing

/-!
# Telecommunicatiewet, art. 1.1: het begrip nummer

Bron: BWBR0009950, toestand 15 augustus 2026 (`BWBR0009950_2026-08-15_0.xml`), geldend op 25 december 2026.
<https://wetten.overheid.nl/BWBR0009950/2026-12-25>
-/

namespace Wetgeving.Telecommunicatiewet

/-- Een reeks tekens die ergens in een netwerk wordt gebruikt. -/
@[artikel "1.1"]
structure Aanduiding where
  /-- Cijfers, letters of andere symbolen. -/
  uitTekens : Bool
  /-- Bestemd voor toegang tot of identificatie van aangeslotenen, beheerders, diensten, netwerken, netwerkaansluitpunten of andere
  netwerkelementen. -/
  voorToegangOfIdentificatie : Bool
  deriving DecidableEq, Repr

/-- Art. 1.1: is de aanduiding een nummer? Dat hoeft geen telefoonnummer te zijn. -/
@[artikel "1.1"]
def Aanduiding.nummer (a : Aanduiding) : Bool := a.uitTekens && a.voorToegangOfIdentificatie

end Wetgeving.Telecommunicatiewet
