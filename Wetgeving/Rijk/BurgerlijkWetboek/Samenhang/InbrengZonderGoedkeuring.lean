import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvInbreng

/-!
# Samenhang: vertegenwoordiging van een nv (art. 2:130) en goedkeuring na de oprichting (art. 2:94)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:130 lid 1 en 3 laten ruimte voor een beperking die "uit de wet" volgt. Art. 2:94 lid 2 is daar een voorbeeld van.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Zelfs het hele bestuur bindt de nv niet als de wet eerst goedkeuring van de aandeelhouders vraagt en die ontbreekt**, zoals bij een
inbreng in natura na de oprichting (art. 2:94 lid 2). Alleen de nv kan dat inroepen. Met goedkeuring is zij gewoon gebonden. -/
theorem art2_130_wettelijkeBeperking (wist : Bool) (p : Option Dag) (d : Dag) :
    let ontbreekt (goedgekeurd : Bool) := !Oprichtingsafspraak.inbrengInNatura.werkt true .niet goedgekeurd false
    Ondertekenaar.helBestuur.bindtBinnenWet (ontbreekt false) .geen true wist p d = false ∧
    Ondertekenaar.helBestuur.bindtBinnenWet (ontbreekt false) .geen false wist p d = true ∧
    Ondertekenaar.helBestuur.bindtBinnenWet (ontbreekt true) .geen true wist p d = true ∧
    Ondertekenaar.bestuurder.bindtBinnenWet (ontbreekt true) (.samenMetAnder false) true true p d = false := by
  simp [Ondertekenaar.bindtBinnenWet, Ondertekenaar.bindt, Oprichtingsafspraak.werkt, Oprichtingsafspraak.moetInAkte,
    art2_6_tegenwerpelijk]

end Wetgeving.BurgerlijkWetboek
