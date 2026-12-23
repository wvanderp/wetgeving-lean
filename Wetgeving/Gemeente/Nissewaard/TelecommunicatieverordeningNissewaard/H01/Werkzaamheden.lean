import Basis.Verwijzing
import Wetgeving.Rijk.Telecommunicatiewet.H05.Kabels

/-!
# Telecommunicatieverordening Nissewaard: melding en instemming (art. 1, 3, 4 en 6)

Bron: CVDR406428 versie 1, geldend vanaf 1 juni 2016 (dus ook op 9 februari 2024).
<https://lokaleregelgeving.overheid.nl/CVDR406428/1>

De raad stelde deze verordening vast op grond van art. 5.4 lid 4 van de Telecommunicatiewet. Zij
hoort dus bij "het bepaalde bij of krachtens de Telecommunicatiewet" van APV 2:11 lid 3 en 5:24
lid 4. De verordening heeft geen hoofdstukken; `H01` bevat de hele uitwerking.
-/

namespace Wetgeving.TelecommunicatieverordeningNissewaard

open Wetgeving.Telecommunicatiewet (Kabelwerk art5_4_voorziet art5_6_spoed)

/-- Art. 1 onder m: de drie soorten werk die niet-ingrijpend kunnen zijn, en de rest. -/
@[artikel "1"]
inductive Soort where
  /-- Kabels aanbrengen in of verwijderen uit reeds aangebrachte voorzieningen. -/
  | inBestaandeVoorziening
  | reparatie
  | huisaansluiting
  | overig
  deriving DecidableEq, Repr

/-- Kabelwerk met de kenmerken die deze verordening nodig heeft. Lengte in meters. -/
structure Werkzaamheid where
  werk : Kabelwerk
  soort : Soort := .overig
  tracelengte : Nat
  /-- Art. 3 lid 1: "een werk van complexe aard" (de verordening definieert dat niet). -/
  complex : Bool := false
  /-- Art. 1 onder m: in, op of boven een wegkruising of rotonde. -/
  kruisingOfRotonde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 onder g: werkzaamheden aan kabels ten dienste van een openbaar netwerk in of op
openbare gronden, door een aanbieder (onder f). Precies de situatie van art. 5.4 Tw. -/
@[artikel "1"]
def art1_g_werkzaamheden (w : Werkzaamheid) : Bool := art5_4_voorziet w.werk

/-- Art. 1 onder m: werkzaamheden van niet-ingrijpende aard. De lengtegrens van tien meter geldt
voor reparaties en huisaansluitingen, niet voor kabels in bestaande voorzieningen. -/
@[artikel "1"]
def art1_m_nietIngrijpend (w : Werkzaamheid) : Bool :=
  !w.kruisingOfRotonde &&
    (match w.soort with
      | .inBestaandeVoorziening => true
      | .reparatie | .huisaansluiting => decide (w.tracelengte < 10)
      | .overig => false)

/-- De uiterste melding vóór de aanvang van het werk. -/
inductive Meldtermijn where
  | weken (n : Nat)
  | werkdagen (n : Nat)
  /-- Art. 4 lid 1: voorafgaand aan de start, met achteraf een formulier aan de burgemeester. -/
  | vooraf
  deriving DecidableEq, Repr

/-- Art. 3 lid 1 en 4 en art. 4 lid 1: de termijn waarop de melding gedaan moet zijn. -/
@[artikel "3"]
def art3_meldtermijn (w : Werkzaamheid) : Option Meldtermijn :=
  if !art1_g_werkzaamheden w then none
  else if art5_6_spoed w.werk then some .vooraf
  else if art1_m_nietIngrijpend w then some (.werkdagen 3)
  else if w.complex || decide (5000 < w.tracelengte) then some (.weken 13)
  else some (.weken 8)

/-- Zodra de Telecommunicatiewet voorziet, geeft deze verordening een meldtermijn; daarbuiten
nooit. De twee regelingen sluiten op elkaar aan. -/
theorem art3_meldtermijn_iff (w : Werkzaamheid) :
    (art3_meldtermijn w).isSome = art5_4_voorziet w.werk := by
  unfold art3_meldtermijn art1_g_werkzaamheden
  cases art5_4_voorziet w.werk
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    repeat' (first | rfl | split)

/-- Art. 6: de beslissing op een melding komt uiterlijk acht weken na ontvangst, of binnen een
door het college genoemde redelijke termijn. De verordening begrenst die niet, de wet wel
(art. 5.4 lid 2 Tw: ten hoogste acht weken extra). `redelijkeTermijn`: extra weken. -/
@[artikel "6"]
def art6_beslistermijnGeldig (redelijkeTermijn : Nat) : Bool := decide (redelijkeTermijn ≤ 8)

/-- Binnen de wettelijke grens blijft de beslistermijn ten hoogste zestien weken. -/
theorem art6_wettelijkeGrens (n : Nat) (h : art6_beslistermijnGeldig n = true) :
    Telecommunicatiewet.art5_4_lid2_beslistermijn n = weken (8 + n) := by
  have h' : n ≤ 8 := by simpa [art6_beslistermijnGeldig] using h
  simp [Telecommunicatiewet.art5_4_lid2_beslistermijn, Nat.min_eq_left h']

/-- Glasvezel over 800 meter: acht weken; over 6 km: dertien weken; een huisaansluiting van
6 meter: drie werkdagen. -/
example : art3_meldtermijn { werk := Telecommunicatiewet.voorbeeldGlasvezel, tracelengte := 800 } =
    some (.weken 8) := by decide
example : art3_meldtermijn { werk := Telecommunicatiewet.voorbeeldGlasvezel, tracelengte := 6000 } =
    some (.weken 13) := by decide
example : art3_meldtermijn
    { werk := Telecommunicatiewet.voorbeeldGlasvezel, soort := .huisaansluiting, tracelengte := 6 } =
      some (.werkdagen 3) := by decide

/-- Een huisaansluiting van precies tien meter is wel ingrijpend. -/
example : art1_m_nietIngrijpend
    { werk := Telecommunicatiewet.voorbeeldGlasvezel, soort := .huisaansluiting, tracelengte := 10 } =
      false := by decide

end Wetgeving.TelecommunicatieverordeningNissewaard
