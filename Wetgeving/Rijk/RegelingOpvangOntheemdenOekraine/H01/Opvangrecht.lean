import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.H01.RegelsEnGegevens

/-!
# Regeling opvang ontheemden Oekraïne: wie wordt opgevangen (art. 1, 2, 2a, 4, 16a en 16b)

Bron: BWBR0046503, toestand 2026-08-01.
-/

namespace Wetgeving.RegelingOpvangOntheemdenOekraine

open TijdelijkeWetOpvangOntheemdenOekraine (Vreemdeling art1_ontheemde)
open UitvoeringsbesluitTijdelijkeBescherming (Lidstaatkeuze)

/-- Art. 1 onder j: nog geen 18 jaar en zonder begeleiding of verzorging van een ouder of voogd in Nederland. -/
@[artikel "1"]
def art1_alleenstaandMinderjarig (geboren op : Datum) (metOuderOfVoogd : Bool) : Bool :=
  !Datum.leeftijdBereikt geboren op 18 && !metOuderOfVoogd

/-- Art. 2 lid 1: het college zorgt voor de opvang van ontheemden, maar niet van alleenstaande minderjarige ontheemden. -/
@[artikel "2" 1]
def art2_lid1_collegeVangtOp (k : Lidstaatkeuze) (v : Vreemdeling) (alleenstaandMinderjarig : Bool) (d : Dag) : Bool :=
  art1_ontheemde k v d && !alleenstaandMinderjarig

/-- Art. 2 lid 2: de informatie is er ten hoogste vijftien dagen na het begin van de opvang. -/
@[artikel "2" 2]
def art2_lid2_uiterlijk (begin : Dag) : Dag := begin + 15

/-- Art. 2a: na een verzoek van het college geeft de ontheemde uiterlijk binnen twee weken zijn inkomsten en gezinssamenstelling op. -/
@[artikel "2a"]
def art2a_uiterlijk (verzoek : Dag) : Dag := verzoek + weken 2

/-- Art. 4 lid 1: het college kan iemand uitsluiten van de opvang. `vrijheidOntnomen`: onderdeel a. `geweigerd`: onderdeel b, de minister heeft
tijdelijke bescherming geweigerd op grond van art. 28 van de richtlijn. Onderdeel c: hij heeft ook de Nederlandse nationaliteit. -/
@[artikel "4" 1]
def art4_lid1_magUitsluiten (v : Vreemdeling) (vrijheidOntnomen geweigerd : Bool) : Bool :=
  vrijheidOntnomen || geweigerd || v.verblijf.verblijf.status == .nederlander

/-- Art. 4 lid 2: het recht op opvang eindigt als de asielaanvraag is afgewezen, de tijdelijke bescherming voorbij is en de vertrektermijn van art. 62
Vreemdelingenwet 2000 is verstreken. -/
@[artikel "4" 2]
def art4_lid2_eindigt (b : Vreemdelingenwet2000.Beschermingsfeiten) (d : Dag) (vertrektermijnVerstreken : Bool) : Bool :=
  b.afgewezen && !Vreemdelingenwet2000.art1_tijdelijkeBescherming b d && vertrektermijnVerstreken

vereist Vreemdelingenwet2000 art "62" voor art4_lid2_eindigt omdat "de vertrektermijn"

/-- Art. 16b: elk jaar wordt beoordeeld of gegevens over gezondheid nog nodig zijn. De dag van de volgende beoordeling. -/
@[artikel "16b"]
def art16b_volgendeBeoordeling (vorige : Dag) : Dag := Kalender.jarenLater vorige 1

/-- Art. 16b: het gegeven blijft bewaard als het bij de laatste beoordeling nog nodig was. -/
@[artikel "16b"]
def art16b_blijftBewaard (nogNodig : Bool) (vorige d : Dag) : Bool := nogNodig && decide (d ≤ art16b_volgendeBeoordeling vorige)

/-- Art. 16a en 16b noemen de wet zo. -/
@[artikel "16a", artikel "16b"]
def art16a_naamVanDeWet : String := "Wet tijdelijke opvang ontheemden Oekraïne"

/-- De artikelen waarin deze regeling een onderwerp regelt dat de wet noemt. Geld voor gemeenten staat in een andere regeling. -/
@[artikel "6", artikel "7", artikel "8", artikel "16a"]
def geregeldIn : TijdelijkeWetOpvangOntheemdenOekraine.Onderwerp → List String
  | .verstrekkingen => ["5", "6", "10", "11", "12"]
  | .voorwaarden => ["2a", "4", "7", "13"]
  | .eigenBijdrage => ["7", "8"]
  | .eindeToelage => ["7", "13"]
  | .waarborgenGezondheid => ["16a", "16b"]
  | .medischeZorg | .uitkeringGemeenten => []

/-- **De regeling regelt alles wat de wet van de minister verlangt, behalve het geld voor gemeenten.** Dat staat in een eigen regeling. -/
theorem geregeldIn_volledig (o : TijdelijkeWetOpvangOntheemdenOekraine.Onderwerp) :
    TijdelijkeWetOpvangOntheemdenOekraine.regelsVerplicht o = true ∧ geregeldIn o = [] ↔ o = .uitkeringGemeenten := by
  cases o <;> decide

/-- De naam in art. 16a en 16b is niet de citeertitel van art. 11 van de wet. -/
theorem art16a_anderenaam : art16a_naamVanDeWet ≠ TijdelijkeWetOpvangOntheemdenOekraine.art11_citeertitel := by decide

/-- Op zijn achttiende verjaardag is iemand geen alleenstaande minderjarige meer, en met een voogd is hij dat nooit. -/
theorem art1_alleenstaandMinderjarig_grenzen (g o : Datum) :
    art1_alleenstaandMinderjarig ⟨2010, 5, 6⟩ ⟨2028, 5, 5⟩ false = true ∧ art1_alleenstaandMinderjarig ⟨2010, 5, 6⟩ ⟨2028, 5, 6⟩ false = false ∧
    art1_alleenstaandMinderjarig g o true = false := by
  refine ⟨by decide, by decide, by simp [art1_alleenstaandMinderjarig]⟩

/-- De informatie van het college hoort er te zijn een dag nadat de ontheemde zelf moet antwoorden, als hij op de eerste dag wordt gevraagd. -/
theorem termijnen_vijftienEnVeertien (d : Dag) : art2_lid2_uiterlijk d = art2a_uiterlijk d + 1 := rfl

end Wetgeving.RegelingOpvangOntheemdenOekraine
