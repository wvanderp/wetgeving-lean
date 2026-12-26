import Wetgeving.Rijk.Arbeidsomstandighedenwet.H04.NadereRegels
import Wetgeving.Rijk.Arbeidsomstandighedenwet.Samenhang.Raadpleging
import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten

/-!
# Samenhang: art. 19 lid 2 Grondwet

De Grondwet draagt de wetgever op regels te stellen over de bescherming van werkenden en over medezeggenschap. Deze wet doet dat, en laat veel over aan een algemene maatregel van bestuur (art. 16).
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open Grondwet (Grondslag art19_lid2_arbeid)

/-- Waar een plicht van de werkgever staat: in de wet zelf, of in een algemene maatregel van bestuur op grond van art. 16. -/
def grondslagVan (inBesluit : Bool) : Grondslag := if inBesluit then .krachtensWet else .wet

/-- **De Grondwet laat toe dat verboden zoals die op gevaarlijke stoffen in een besluit staan**, omdat "de wet stelt regels" delegatie toelaat. Wie alleen "krachtens" als delegatie leest, zou het hele
Arbeidsomstandighedenbesluit ongrondwettig vinden. Niets regelen mag in geen enkele lezing. -/
theorem nadereRegels_grondwettig (b : Bool) : art19_lid2_arbeid.nageleefd (some (grondslagVan b)) = true ∧ art19_lid2_arbeid.nageleefd none = false ∧
    art19_lid2_arbeid.term.toegestaanLetterlijk (grondslagVan true) = false ∧ (Voorschrift.mk true false []).bindt .werkgever = true := by cases b <;> decide

/-- **Medezeggenschap over veilig werk bestaat nu in elk bedrijf.** De Grondwet noemt haar in één adem met de bescherming bij de arbeid; sinds 1 juli 2026 is er bij elke werkgever, hoe klein ook, iemand die moet worden
geraadpleegd. -/
theorem raadpleging_overal (b : WetOpDeOndernemingsraden.Bedrijf) (d : Datum) (h : ingangRaadpleging.nr ≤ d.nr) :
    art19_lid2_arbeid.nageleefd (some (grondslagVan false)) = true ∧ ((ondernemingVan b).verplichtOverleg d).isSome = true := by
  refine ⟨by decide, ?_⟩
  simp [Onderneming.verplichtOverleg, Nat.not_lt.2 h]

end Wetgeving.Arbeidsomstandighedenwet
