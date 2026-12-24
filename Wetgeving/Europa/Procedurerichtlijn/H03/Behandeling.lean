import Basis.Verwijzing
import Basis.Kalender

/-!
# Procedurerichtlijn, art. 31: hoe lang de behandeling van een asielverzoek mag duren

Bron: Richtlijn 2013/32/EU, CELEX 32013L0032. Lid 3, eerste, derde en vierde alinea, lid 4 en lid 5.
-/

namespace Wetgeving.Procedurerichtlijn

/-- Hoeveel een lidstaat de termijn van art. 31 lid 3 verlengt, in maanden. -/
@[artikel "31" 3]
structure Verlenging where
  /-- Derde alinea: complexe kwesties, een groot aantal verzoeken tegelijk, of vertraging door de verzoeker zelf. -/
  gewoon : Nat := 0
  /-- Vierde alinea: "bij wijze van uitzondering", in gerechtvaardigde gevallen. -/
  uitzonderlijk : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 31 lid 3: ten hoogste negen en ten hoogste drie maanden. -/
@[artikel "31" 3]
def Verlenging.toegestaan (v : Verlenging) : Bool := decide (v.gewoon ≤ 9) && decide (v.uitzonderlijk ≤ 3)

/-- Art. 31 lid 3: de behandeling wordt "binnen zes maanden na de indiening van het verzoek" afgerond. Uitstel wegens een
onzekere situatie in het land van herkomst (lid 4) zit hier niet in. -/
@[artikel "31" 3]
def art31_lid3_uiterlijk (indiening : Dag) (v : Verlenging := {}) : Dag :=
  Kalender.maandenLater indiening (6 + v.gewoon + v.uitzonderlijk)

/-- Art. 31 lid 4: afronding kan worden uitgesteld als door "een onzekere situatie in het land van herkomst die naar
verwachting tijdelijk is" redelijkerwijs geen beslissing op tijd kan worden verwacht. De situatie wordt ten minste om de
zes maanden opnieuw onderzocht en de verzoekers en de Commissie krijgen bericht. -/
@[artikel "31" 4]
def art31_lid4_uitstelMogelijk (onzekereSituatie naarVerwachtingTijdelijk geenBeslissingTeVerwachten : Bool) : Bool :=
  onzekereSituatie && naarVerwachtingTijdelijk && geenBeslissingTeVerwachten

/-- Art. 31 lid 5: "in elk geval" is de behandeling klaar binnen 21 maanden na de indiening. -/
@[artikel "31" 5]
def art31_lid5_uiterlijk (indiening : Dag) : Dag := Kalender.maandenLater indiening 21

/-- Ook met alle verlengingen van lid 3 is de termijn achttien maanden. De grens van 21 maanden doet pas iets bij uitstel
op grond van lid 4. -/
theorem art31_lid3_nooitMeerDan18 (v : Verlenging) (h : v.toegestaan = true) : 6 + v.gewoon + v.uitzonderlijk ≤ 18 := by
  simp only [Verlenging.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

end Wetgeving.Procedurerichtlijn
