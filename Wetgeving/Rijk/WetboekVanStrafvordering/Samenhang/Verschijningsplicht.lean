import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Samenhang
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Dagvaarding

/-!
# De verschijningsplicht (art. 258a) naast Boek 2 van het Wetboek van Strafrecht

Bron: BWBR0001903, art. 258a, toestand van 1 juli 2026; BWBR0001854, toestand van 17 december 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht

/-- De strafbepalingen van Boek 2 Sr die art. 258a lid 1 onder b noemt. -/
@[artikel "258a" 1]
def art258a_bepalingen : List Strafbepaling :=
  boek2_bepalingen.filter fun b => art258a_onderB b.plaats.artikel b.plaats.lid b.plaats.onderdeel

/-- **De lijst van onderdeel b vult die van het spreekrecht precies aan.** Op geen van de genoemde misdrijven staat acht jaar, en geen ervan staat in art. 51e
lid 1; zonder onderdeel b zou de gedetineerde verdachte daar dus weg mogen blijven. -/
theorem art258a_nietDubbel :
    art258a_bepalingen.all (fun b => decide (b.gevangenis < jaar 8) && !art51e_genoemd b.plaats.artikel b.plaats.lid) = true ∧
    (art258a_bepalingen.map (·.plaats.artikel)).eraseDups.length = 8 := by decide +kernel

/-- **Art. 258a noemt "181, eerste en tweede lid", maar art. 181 Sr heeft geen leden.** Het heeft onderdelen 1°, 2° en 3°. -/
@[verkeerdeVerwijzing in "258a" lid 1, staat WetboekVanStrafrecht "181" lid 1 en WetboekVanStrafrecht "181" lid 2, bedoeld WetboekVanStrafrecht "181"]
theorem art258a_verkeerdLid : (boek2_bepalingen.filter fun b => b.plaats.artikel == sr!"181").map (fun b => (b.plaats.lid, b.plaats.onderdeel)) =
    [(0, 1), (0, 2), (0, 3)] := by decide +kernel

end Wetgeving.WetboekVanStrafvordering
