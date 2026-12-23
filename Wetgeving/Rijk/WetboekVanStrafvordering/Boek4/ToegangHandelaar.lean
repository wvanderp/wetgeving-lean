import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren

/-!
# Wetboek van Strafvordering, Boek 4: toegang tot plaatsen van een handelaar

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 552.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- De feiten waarop art. 552 ziet. -/
inductive Helingfeit where
  | art437 | art437bis | art437ter
  deriving DecidableEq, Repr

/-- Art. 552: opsporingsambtenaren van art. 141, en boa's belast met de opsporing van art. 437,
437bis of 437ter Sr, hebben toegang tot plaatsen waarvan redelijkerwijs kan worden vermoed dat een
handelaar als bedoeld in die artikelen ze gebruikt. Overtreding van APV 2:67–2:68 is strafbaar via
art. 437ter Sr, zodat de toegang ook daarvoor geldt. -/
@[artikel "552"]
def art552_toegang (functie : Art141_Functie) (boa : Option (Boa Helingfeit))
    (vermoedenGebruikDoorHandelaar : Bool) : Bool :=
  vermoedenGebruikDoorHandelaar && (art141_opsporingsambtenaar functie ||
    boa.any (fun b => [Helingfeit.art437, .art437bis, .art437ter].any (art142_opsporingsbevoegd b)))

/-- Zonder dat vermoeden geeft art. 552 geen toegang. -/
theorem art552_vermoedenNodig (f : Art141_Functie) (b : Option (Boa Helingfeit)) :
    art552_toegang f b false = false := rfl

end Wetgeving.WetboekVanStrafvordering
