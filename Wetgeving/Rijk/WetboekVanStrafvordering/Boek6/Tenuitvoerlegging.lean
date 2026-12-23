import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Rechtsmiddelen

/-!
# Wetboek van Strafvordering, Boek 6: tenuitvoerlegging

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 6:1:16 lid 1, 6:1:17 lid 1 en 6:6:21
leden 1–3.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 6:1:16 lid 1: de hoofdregel. De uitzonderingen van leden 3–4 en van andere wetten zijn
`andersBepaald`. -/
@[artikel "6:1:16" 1]
def art6_1_16_uitvoerbaar (u : Einduitspraak) (r : Rechtsmiddel) (andersBepaald : Bool) (nu : Dag) :
    Bool :=
  andersBepaald || u.onherroepelijkOp r nu

/-- Art. 6:1:17 lid 1: een strafbeschikking pas veertien dagen na uitreiking in persoon of
toezending, tenzij afstand van verzet is gedaan. -/
@[artikel "6:1:17" 1]
def art6_1_17_lid1_uitvoerbaar (s : Strafbeschikking) (nu : Dag) : Bool :=
  s.afstand.any (fun d => decide (d ≤ nu)) ||
    (vroegste s.inPersoonUitgereikt s.toegezonden).any (fun d => decide (d + 14 ≤ nu))

/-- Art. 6:6:21 leden 1 en 3: het bevel tot tenuitvoerlegging van een voorwaardelijke straf. -/
@[artikel "6:6:21"]
structure Art6_6_21_Bevel where
  /-- De straf (in maanden vrijheidsstraf) waarvan de tenuitvoerlegging is bevolen. -/
  maandenVrijheidsstraf : Nat
  doorRechter : Bool
  opVorderingOpenbaarMinisterie : Bool
  voorwaardeNietNageleefd : Bool
  /-- Lid 2: in plaats daarvan is een taakstraf gelast. -/
  vervangenDoorTaakstraf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:6:21: een geldig bevel tot tenuitvoerlegging van de vrijheidsstraf zelf. Dit is het
"bevel tot tenuitvoerlegging van een zodanige voorwaardelijke straf" van APV 3:7 lid 2 onder a. -/
@[artikel "6:6:21"]
def Art6_6_21_Bevel.geldtAlsVrijheidsstraf (b : Art6_6_21_Bevel) : Bool :=
  b.doorRechter && b.opVorderingOpenbaarMinisterie && b.voorwaardeNietNageleefd &&
    !b.vervangenDoorTaakstraf

end Wetgeving.WetboekVanStrafvordering
