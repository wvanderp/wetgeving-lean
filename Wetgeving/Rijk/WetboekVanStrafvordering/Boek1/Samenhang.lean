import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Samenhang
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.VoorlopigeHechtenis
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering naast Boek 2 van het Wetboek van Strafrecht

Bron: BWBR0001903, art. 67 lid 1 in de toestand van 1 juli 2026.

Stellingen die pas kunnen als alle misdrijven van Boek 2 Sr naast een artikel van dit wetboek liggen: bij welke misdrijven voorlopige
hechtenis kan (art. 67), en of een straf nog ten uitvoer kan worden gelegd (art. 6:1:22).
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht

/-- De lijst van art. 67 lid 1 onder b met gelezen artikelnummers, zodat zij met Boek 2 Sr te vergelijken is. -/
@[artikel "67" 1]
def art67_genoemd : List (Artikelnr × List Nat) :=
  [(sr!"132", []), (sr!"138a", []), (sr!"138aa", []), (sr!"138ab", []), (sr!"138b", []), (sr!"138c", []), (sr!"139c", []), (sr!"139d", [1, 2]),
   (sr!"139g", []), (sr!"140", [2]), (sr!"141a", []), (sr!"137c", [3]), (sr!"137d", [1]), (sr!"137e", [2]),
   (sr!"137g", [2]), (sr!"151", []), (sr!"184a", []), (sr!"189a", [1, 3]), (sr!"251", []), (sr!"254b", []),
   (sr!"254ba", []), (sr!"254c", []), (sr!"272", []), (sr!"284", [1]),
   (sr!"285", [1]), (sr!"285b", []), (sr!"285c", []), (sr!"285d", []), (sr!"300", [1]), (sr!"321", []), (sr!"326c", [2]), (sr!"326d", []),
   (sr!"340", []), (sr!"342", []), (sr!"344a", []), (sr!"344b", []), (sr!"347", [1]), (sr!"350", []), (sr!"350a", []), (sr!"350c", []),
   (sr!"350d", []), (sr!"351", []), (sr!"372", []), (sr!"395", []), (sr!"417bis", []), (sr!"420bis.1", []), (sr!"420quater", []),
   (sr!"420quater.1", [])]

-- Dezelfde lijst als in `Boek1/VoorlopigeHechtenis.lean`.
#guard (art67_lid1_b_strafrecht.map fun (a, leden) => (match Notatie.lees a with | .ok (n, t) => (⟨n, t⟩ : Artikelnr) | .error _ => ⟨0, 0⟩, leden)) ==
  art67_genoemd

/-- De strafbepalingen van Boek 2 Sr waarnaar een onderdeel van de lijst wijst. -/
@[artikel "67" 1]
def art67_bepalingen (g : Artikelnr × List Nat) : List Strafbepaling :=
  boek2_bepalingen.filter fun b => b.plaats.artikel == g.1 && (g.2.isEmpty || g.2.contains b.plaats.lid)

/-- Art. 67 lid 1 onder a en b: kan bij dit misdrijf uit Boek 2 Sr voorlopige hechtenis worden bevolen? -/
@[artikel "67" 1]
def art67_boek2 (b : Strafbepaling) : Bool :=
  decide (jaar 4 ≤ b.gevangenis) || art67_genoemd.any fun g => b.plaats.artikel == g.1 && (g.2.isEmpty || g.2.contains b.plaats.lid)

/-- **Geen verwijzing in art. 67 wijst in het niets**: elk genoemd artikel van het Wetboek van Strafrecht bevat een strafbepaling. -/
theorem art67_verwijzingenKloppen : art67_genoemd.all (fun g => !(art67_bepalingen g).isEmpty) = true := by decide +kernel

/-- **Eén artikel staat voor niets in de lijst.** Op alles wat art. 344a Sr strafbaar stelt, staat al vier jaar of meer, zodat onderdeel a volstaat. -/
theorem art67_overbodig :
    (art67_genoemd.filter fun g => (art67_bepalingen g).all fun b => decide (jaar 4 ≤ b.gevangenis)).map (·.1) = [sr!"344a"] := by
  decide +kernel

/-- **De zwaarte van de straf zegt niet alles over de cel vooraf.** Bij beelden van seks met dieren (art. 254c lid 1 Sr, zes maanden) kan voorlopige hechtenis,
bij hulp bij zelfdoding (art. 294) en deelnemen aan een vechtpartij met dodelijke afloop (art. 306), allebei drie jaar, niet. -/
theorem art67_grillig :
    ((boek2_bepalingen.filter fun b => [sr!"254c", sr!"294", sr!"306"].contains b.plaats.artikel).map fun b =>
      (b.plaats.artikel, b.plaats.lid, b.gevangenis, art67_boek2 b)) = 
      [(sr!"254c", 1, 180, true), (sr!"254c", 2, jaar 1, true), (sr!"294", 1, jaar 3, false), (sr!"294", 2, jaar 3, false),
       (sr!"306", 0, jaar 2, false), (sr!"306", 0, jaar 3, false)] := by decide +kernel

/-- **Bij een op de drie strafbepalingen van Boek 2 kan geen voorlopige hechtenis worden bevolen**, behalve van wie geen vaste woonplaats heeft
(art. 67 lid 2). -/
theorem art67_aandeel : (boek2_bepalingen.filter fun b => !art67_boek2 b).length = 215 ∧ boek2_bepalingen.length = 658 := by decide +kernel

/-- **Een ongewenst verklaarde vreemdeling kan ook na de verdubbeling van de straf niet op die grond in voorlopige hechtenis.** Art. 197 Sr kent sinds
17 december 2026 een jaar en staat niet in de lijst. Alleen zonder vaste woonplaats kan het wel (lid 2). -/
theorem art67_ongewenst : art67_boek2 art197 = false ∧ art197.gevangenis = jaar 1 := by decide

/-- **De termijn om een straf uit te voeren is altijd lang genoeg voor de hele straf.** Bij elk misdrijf van Boek 2 is de termijn van
art. 6:1:22 minstens zo lang als de langste gevangenisstraf die erop staat, of is er geen termijn. -/
theorem art6_1_22_langGenoeg :
    boek2_bepalingen.all (fun b => (art6_1_22_termijn b.verjaring).all fun t => decide (b.gevangenis ≤ t)) = true := by decide +kernel

end Wetgeving.WetboekVanStrafvordering
