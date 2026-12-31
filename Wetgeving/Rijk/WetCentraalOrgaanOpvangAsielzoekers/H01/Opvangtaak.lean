import Wetgeving.Europa.UitvoeringsbesluitTijdelijkeBescherming.H01.TijdelijkeBescherming
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.TijdelijkeBescherming

/-!
# Wet Centraal Orgaan opvang asielzoekers: de taak van het COA en de ontheemden uit Oekraïne (art. 1, 3 en 21a)

Bron: BWBR0006685, toestand 2026-06-04. Art. 1 onder f, 3 lid 4 en 21a zijn toegevoegd door art. 8 van de Tijdelijke wet opvang ontheemden Oekraïne.
-/

namespace Wetgeving.WetCentraalOrgaanOpvangAsielzoekers

/-- Art. 1: de begrippen, in de volgorde van de onderdelen a tot en met f. -/
@[artikel "1"]
def art1_begrippen : List (String × String) :=
  [("a", "Onze Minister"), ("b", "COA"), ("c", "Kaderwet"), ("d", "opvangcentrum"), ("e", "opvangvoorziening"), ("f", "ontheemde")]

/-- Art. 1 onder d: een opvangcentrum is een voorziening waarin het COA asielzoekers opvangt, geen woning, hotel of pension. -/
@[artikel "1"]
def art1_opvangcentrum (doorCoa woningHotelOfPension : Bool) : Bool := doorCoa && !woningHotelOfPension

/-- Art. 1 onder f: de vreemdeling die tijdelijke bescherming geniet omdat hij onder het besluit over Oekraïne valt. -/
@[artikel "1"]
def art1_ontheemde (k : UitvoeringsbesluitTijdelijkeBescherming.Lidstaatkeuze) (b : Vreemdelingenwet2000.Beschermingsfeiten)
    (p : UitvoeringsbesluitTijdelijkeBescherming.Persoon) (d : Dag) : Bool :=
  Vreemdelingenwet2000.art1_tijdelijkeBescherming b d && UitvoeringsbesluitTijdelijkeBescherming.valtOnder k p d

/-- Art. 21a lid 1: art. 3 lid 4 en art. 1 onder f vervallen op het tijdstip waarop de Tijdelijke wet opvang ontheemden Oekraïne vervalt.
`verval`: die dag, als zij is vastgesteld. -/
@[artikel "21a" 1]
def art21a_nogVanKracht (verval : Option Dag) (d : Dag) : Bool := verval.all fun v => decide (d < v)

/-- Art. 1 op een dag, met art. 21a: na het verval staat onderdeel f er niet meer. -/
@[artikel "1", artikel "21a" 1]
def art1_begrippenOp (verval : Option Dag) (d : Dag) : List (String × String) :=
  if art21a_nogVanKracht verval d then art1_begrippen else art1_begrippen.filter (·.1 != "f")

/-- Art. 3 lid 1 onder a, lid 2 en lid 4: het COA is belast met de opvang van deze persoon. De wet omschrijft "asielzoeker" niet.
`opgedragen`: de minister heeft het COA de taak gegeven voor zijn categorie vreemdelingen. -/
@[artikel "3" 1, artikel "3" 2, artikel "3" 4]
def art3_belast (asielzoeker opgedragen ontheemde : Bool) (verval : Option Dag) (d : Dag) : Bool :=
  (asielzoeker || opgedragen) && !(ontheemde && art21a_nogVanKracht verval d)

/-- **Zolang art. 3 lid 4 geldt, vangt het COA geen ontheemden op**, ook niet als de minister dat zou opdragen. -/
theorem art3_lid4_uitgesloten (a o : Bool) (verval : Option Dag) (d : Dag) (h : art21a_nogVanKracht verval d = true) :
    art3_belast a o true verval d = false := by simp [art3_belast, h]

/-- **Vanaf de dag van het verval geldt de gewone taak weer**: dan maakt het niet meer uit of iemand ontheemde was. -/
theorem art21a_gewoneTaakTerug (a o w : Bool) (v d : Dag) (h : v ≤ d) : art3_belast a o w (some v) d = (a || o) := by
  have : art21a_nogVanKracht (some v) d = false := by simpa [art21a_nogVanKracht] using h
  simp [art3_belast, this]

/-- Art. 21a haalt precies de omschrijving van "ontheemde" weg; de andere begrippen houden hun letter. -/
theorem art21a_alleenOntheemde (v : Dag) :
    art1_begrippenOp (some v) v = art1_begrippen.dropLast ∧ art1_begrippen.getLast? = some ("f", "ontheemde") ∧
    art1_begrippenOp none v = art1_begrippen := by
  refine ⟨?_, by decide, by simp [art1_begrippenOp, art21a_nogVanKracht]⟩
  simp [art1_begrippenOp, art21a_nogVanKracht, art1_begrippen]

end Wetgeving.WetCentraalOrgaanOpvangAsielzoekers
