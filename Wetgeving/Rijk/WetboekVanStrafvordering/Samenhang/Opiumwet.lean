import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Voorlopige hechtenis bij misdrijven van de Opiumwet

Bron: BWBR0001903, art. 67 lid 1, toestand van 1 juli 2026; BWBR0001941 (Opiumwet), art. 10–11b.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Opiumwet (Strafbepaling)

/-- Het artikel en lid van een strafbepaling uit de Opiumwet; lid 0: het hele artikel. -/
def opiumwetPlaats : Strafbepaling → String × Nat
  | .art10 l => ("10", l)
  | .art10a => ("10a", 0)
  | .art10b l => ("10b", l)
  | .art10c => ("10c", 0)
  | .art11 l => ("11", l)
  | .art11a => ("11a", 0)
  | .art11b => ("11b", 0)

/-- Noemt art. 67 lid 1 onder c deze bepaling? -/
@[artikel "67" 1]
def opiumwetGenoemd (b : Strafbepaling) : Bool :=
  art67_lid1_c_andereWetten.any fun (wet, artikelen) =>
    wet == "Opiumwet" && artikelen.any fun (a, leden) => a == (opiumwetPlaats b).1 && (leden.isEmpty || leden.contains (opiumwetPlaats b).2)

/-- Een misdrijf van de Opiumwet als feit in dit wetboek. -/
def opiumwetFeit (b : Strafbepaling) : Option Feit :=
  b.straf.map fun s => { soort := if Opiumwet.art13_misdrijf b then .misdrijf else .overtreding, plaats := .andereWet (opiumwetGenoemd b), straf := s }

/-- De bepalingen van de Opiumwet die een straf stellen. -/
def opiumwetBepalingen : List Strafbepaling :=
  (List.range 7).map .art10 ++ [.art10a] ++ (List.range 4).map .art10b ++ [.art10c] ++ (List.range 6).map .art11 ++ [.art11a, .art11b]

/-- **Alleen bij harddrugs of een stof van lijst IA voor eigen gebruik blijft de drugsverdachte uit de voorlopige hechtenis.** Bij elk ander misdrijf van de
Opiumwet kan zij worden bevolen. -/
theorem art67_opiumwet : opiumwetBepalingen.filter (fun b => (opiumwetFeit b).any fun f => f.soort == .misdrijf && !f.voorlopigeHechtenis) =
    [.art10 6, .art10b 3] := by decide +kernel

/-- **De vermelding is bij drie bepalingen nodig**: op art. 10c, 11 lid 2 en 11a staat minder dan vier jaar. Art. 10c staat er pas sinds 1 januari 2026 bij. -/
theorem art67_opiumwet_nodig : opiumwetBepalingen.filter (fun b => opiumwetGenoemd b && (opiumwetFeit b).any fun f => !f.jarenOfMeer 4) =
    [.art10c, .art11 2, .art11a] := by decide +kernel

end Wetgeving.WetboekVanStrafvordering
