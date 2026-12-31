import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 13: haven van Den Helder

Bron en keuzes: zie `H01/Begrippen`.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-- Art. 13.01: op de rede van Den Helder en in het havengebied zijn dreggen en zich met snorkel-,
duik- of soortgelijke uitrusting te water bevinden verboden, behoudens toestemming. -/
@[artikel "13.01"]
def art13_01_overtreding (dreggen duikuitrusting toestemming : Bool) : Bool :=
  (dreggen || duikuitrusting) && !toestemming

/-- Zonder toestemming is ook alleen snorkelen verboden, met toestemming mag dreggen. -/
theorem art13_01_toestemming (dreggen duiken : Bool) : art13_01_overtreding dreggen duiken true = false ∧ art13_01_overtreding dreggen true false = true := by
  cases dreggen <;> cases duiken <;> decide

/-- Art. 13.02: in de marinehaven Willemsoord varen andere schepen dan die van de krijgsmacht
alleen voor de rechtstreekse doorvaart, behoudens toestemming. -/
@[artikel "13.02"]
def art13_02_overtreding (krijgsmacht rechtstreekseDoorvaart toestemming : Bool) : Bool :=
  !krijgsmacht && !rechtstreekseDoorvaart && !toestemming

/-- Art. 13.03 lid 1: het gebied van het tijdelijke vaarverbod: binnen 200 m aan weerszijden van de
lichtenlijn, op de rede binnen één zeemijl (1852 m) van de havenmond en in de haven. Lid 2: het
verbod blijkt uit A.1 op het Havencoördinatiecentrum Harssens. -/
@[artikel "13.03" 1]
def art13_03_inGebied (afstandLichtenlijn afstandHavenmond : Meter) (inHaven : Bool) : Bool :=
  decide (afstandLichtenlijn ≤ 200) && (inHaven || decide (afstandHavenmond ≤ 1852))

/-- Art. 13.03 lid 1: tijdens de verkeersaanwijzing vaart het overige verkeer de haven niet in of uit en blijft het uit het gebied. -/
@[artikel "13.03"]
def art13_03_overtreding (aanwijzingGegevenEnA1 aangewezenSchip vaartHavenInOfUit : Bool) (afstandLichtenlijn
    afstandHavenmond : Meter) (inHaven : Bool) : Bool :=
  aanwijzingGegevenEnA1 && !aangewezenSchip && (vaartHavenInOfUit || art13_03_inGebied afstandLichtenlijn afstandHavenmond inHaven)

/-- **Rechtstreekse doorvaart (13.02) helpt niet als het tijdelijke verbod geldt**: wie de haven in of uit vaart, overtreedt art. 13.03, hoe ver hij ook van de lichtenlijn blijft. De
grenzen zelf, 200 m en een zeemijl, horen bij het gebied. -/
theorem art13_03_doorvaart (l m : Meter) (h : Bool) :
    art13_02_overtreding false true false = false ∧ art13_03_overtreding true false true l m h = true ∧ art13_03_overtreding true true true l m h = false ∧
      art13_03_inGebied 200 1852 false = true ∧ art13_03_inGebied 201 0 true = false ∧ art13_03_inGebied 200 1853 false = false := by
  refine ⟨by decide, by simp [art13_03_overtreding], by simp [art13_03_overtreding], by decide, by decide, by decide⟩

end Wetgeving.Binnenvaartpolitiereglement
