import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Vooronderzoek
import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden

/-!
# Onderzoek ter plaatse in een woning: art. 8:50 en 8:51 Awb naast de Algemene wet op het binnentreden

Art. 2 lid 1 van de Algemene wet op het binnentreden eist een machtiging om een woning zonder toestemming binnen te gaan, behalve voor onder meer rechters aan wie de wet die bevoegdheid geeft. Een griffier staat niet
in die rij.
-/

namespace Wetgeving.Awb

open AlgemeneWetOpHetBinnentreden (Binnentreding art2_machtigingInOrde)

/-- **De rechter mag naar binnen, de griffier heeft een briefje nodig.** Dat art. 8:51 alleen voor de griffier een machtiging noemt, past precies bij art. 2 lid 1: zonder machtiging en zonder acuut gevaar geven beide
wetten hetzelfde antwoord. `h`: van de twee is alleen de rechter een uitgezonderd ambt. -/
theorem art8_51_volgtBinnentreden (griffier ingelicht : Bool) (b : Binnentreding) (h : b.uitgezonderdAmbt = !griffier) (hm : b.machtiging = none) (hg : b.terstondWegensGevaar = false) :
    (OnderzoekTerPlaatse.mk griffier true true false ingelicht).toegang = art2_machtigingInOrde b ∧ ((OnderzoekTerPlaatse.mk griffier true true false ingelicht).toegang = false ↔ griffier = true) := by
  cases griffier <;> simp_all [OnderzoekTerPlaatse.toegang, art2_machtigingInOrde]

end Wetgeving.Awb
