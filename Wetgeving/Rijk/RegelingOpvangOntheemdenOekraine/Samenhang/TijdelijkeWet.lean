import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.H01.EigenBijdrage
import Wetgeving.Rijk.RegelingOpvangOntheemdenOekraine.H01.Opvangrecht
import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.Samenhang.WetCentraalOrgaanOpvangAsielzoekers

/-!
# Blijft de regeling binnen de wet?

De Regeling opvang ontheemden Oekraïne berust op art. 3 lid 1 van de Tijdelijke wet opvang ontheemden Oekraïne (art. 5 lid 1 van die wet). Zij is van 2022
en dus ouder dan de wet. Op vier punten sluit zij niet goed aan.
-/

namespace Wetgeving.RegelingOpvangOntheemdenOekraine

open UitvoeringsbesluitTijdelijkeBescherming (Lidstaatkeuze)
open TijdelijkeWetOpvangOntheemdenOekraine (Vreemdeling art1_ontheemde art3_lid2_bijdrageToegestaan coaVangtOp)

/-- **Bevinding: de regeling neemt een taak weg die de wet geeft.** Art. 2 lid 1 van de wet geldt voor alle ontheemden. De regeling mag de "wijze waarop"
regelen (art. 3 lid 1), maar zondert alleenstaande minderjarigen helemaal uit. Het COA mag hen volgens art. 3 lid 4 Wet COA ook niet opvangen, dus geen van
de twee heeft volgens deze teksten samen de taak. -/
theorem alleenstaandeMinderjarige_niemand (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag) (h : art1_ontheemde k v d = true)
    (hi : TijdelijkeWetOpvangOntheemdenOekraine.art10_lid1_inwerking.nr ≤ d)
    (hv : WetCentraalOrgaanOpvangAsielzoekers.art21a_nogVanKracht verval d = true) :
    TijdelijkeWetOpvangOntheemdenOekraine.art2_lid1_collegeVangtOp k v verval d = true ∧
    art2_lid1_collegeVangtOp k v true d = false ∧ coaVangtOp k v verval d = false := by
  obtain ⟨h1, h2⟩ := TijdelijkeWetOpvangOntheemdenOekraine.ontheemde_alleenGemeente k v verval d h hi hv
  exact ⟨h1, by simp [art2_lid1_collegeVangtOp], h2⟩

/-- Voor alle andere ontheemden zeggen wet en regeling hetzelfde. -/
theorem andereOntheemden_gelijk (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) : art2_lid1_collegeVangtOp k v false d = art1_ontheemde k v d := by
  simp [art2_lid1_collegeVangtOp]

/-- **Bevinding: de regeling vraagt een bijdrage waar de wet dat verbiedt.** De wet zegt dat de bijdrage "slechts verschuldigd" is als de ontheemde inkomsten uit
arbeid heeft. Heeft hij die niet, dan is elke bijdrage volgens art. 8 van de regeling in strijd met de wet, hoeveel de opvang ook waard is. -/
theorem bijdrageZonderArbeid_inStrijd (i : Inkomsten) (n e t w : Nat) (o : Bool) (h : i.arbeidOntheemde = 0) (hb : art8_bijdrage i n e t o ≠ 0) :
    art3_lid2_bijdrageToegestaan (decide (0 < i.arbeidOntheemde)) w (art8_bijdrage i n e t o) = false := by
  simp [art3_lid2_bijdrageToegestaan, h, hb]

/-- Dat komt echt voor: bij € 1.000 aan ziekte- of werkloosheidsuitkering, en ook als niet de ontheemde zelf maar zijn volwassen gezinslid werkt. -/
theorem bijdrageZonderArbeid_voorbeelden :
    art8_bijdrage { uitkering := 100000 } 1 0 (art10_toelage ⟨1, 0⟩) false = 24422 ∧
    art8_bijdrage { arbeidGezin := 150000 } 2 0 (art10_toelage ⟨2, 0⟩) false = 48844 := by decide

/-- Heeft de ontheemde wel inkomsten uit arbeid, dan past de bijdrage bij de wet zolang de opvang ten minste zoveel waard is als de vergoeding. -/
theorem bijdrageMetArbeid_binnenWet (i : Inkomsten) (n e t w : Nat) (o : Bool) (h : 0 < i.arbeidOntheemde) (hw : art8_lid2_vergoeding n ≤ w) :
    art3_lid2_bijdrageToegestaan (decide (0 < i.arbeidOntheemde)) w (art8_bijdrage i n e t o) = true := by
  simp only [art3_lid2_bijdrageToegestaan, h, art8_bijdrage]
  split
  · simp [hw]
  · simp

/-- **Bevinding: twee van de drie gronden om een ontheemde uit te sluiten, kunnen niet voorkomen.** Wie Nederlander is of wie de bescherming is geweigerd, is al geen
ontheemde. Alleen de vrijheidsontneming van onderdeel a blijft over. -/
theorem art4_lid1_alleenVrijheidsontneming (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) (vrijheid geweigerd : Bool)
    (h : art1_ontheemde k v d = true) (hg : geweigerd = true → v.verblijf.uitzettingAchterwege = false) :
    art4_lid1_magUitsluiten v vrijheid geweigerd = vrijheid := by
  have hn : v.verblijf.verblijf.status ≠ .nederlander := fun hs => by
    rw [TijdelijkeWetOpvangOntheemdenOekraine.nederlander_geenOntheemde k v d hs] at h; cases h
  have hu : geweigerd = false := by
    cases geweigerd with
    | false => rfl
    | true => simp [art1_ontheemde, Vreemdelingenwet2000.art1_tijdelijkeBescherming, hg rfl] at h
  simp [art4_lid1_magUitsluiten, hu, hn]

/-- Wie wel Nederlander is of geweigerd, mag volgens de regeling worden uitgesloten, maar de wet gaf hem al geen recht. -/
theorem art4_lid1_overbodig (v : Vreemdeling) (h : v.verblijf.verblijf.status = .nederlander) (x : Bool) (w : Vreemdeling) :
    art4_lid1_magUitsluiten v false false = true ∧ art4_lid1_magUitsluiten w x true = true := by simp [art4_lid1_magUitsluiten, h]

/-- **Zolang iemand ontheemde is, eindigt zijn recht op opvang niet door een afwijzing van zijn asielaanvraag**, ook niet als de vertrektermijn voorbij is. -/
theorem art4_lid2_nietTijdensBescherming (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) (t : Bool) (h : art1_ontheemde k v d = true) :
    art4_lid2_eindigt v.verblijf d t = false := by
  have : Vreemdelingenwet2000.art1_tijdelijkeBescherming v.verblijf d = true := by
    simp only [art1_ontheemde, Bool.and_eq_true] at h; exact h.1
  simp [art4_lid2_eindigt, this]

/-- Daarna eindigt het pas als ook de vertrektermijn voorbij is, en alleen na een afwijzing. -/
theorem art4_lid2_naBescherming (b : Vreemdelingenwet2000.Beschermingsfeiten) (d : Dag) (t : Bool)
    (h : Vreemdelingenwet2000.art1_tijdelijkeBescherming b d = false) : art4_lid2_eindigt b d t = (b.afgewezen && t) := by
  simp [art4_lid2_eindigt, h]

/-- **Bijna alles in de regeling berust op art. 3, zoals art. 5 lid 1 van de wet zegt; de waarborgen voor gezondheidsgegevens niet.** Art. 16a en 16b zijn er later bijgekomen en
steunen op art. 6 lid 4 van de wet. Het geld voor gemeenten hoort bij art. 4, de grondslag van de andere oude regeling. -/
theorem grondslag_volgensArt5 (o : TijdelijkeWetOpvangOntheemdenOekraine.Onderwerp) :
    (geregeldIn o ≠ [] → (o.grondslag = TijdelijkeWetOpvangOntheemdenOekraine.art5_berustOp .opvang ↔ o ≠ .waarborgenGezondheid)) ∧
    (o.grondslag = TijdelijkeWetOpvangOntheemdenOekraine.art5_berustOp .bekostiging ↔ o = .uitkeringGemeenten) := by cases o <;> decide

/-- **De jaarlijkse beoordeling van art. 16b vervangt de uiterste termijn van de wet niet.** Een gegeven dat bij de vierde beoordeling nog nodig is, zou volgens de regeling
nog een jaar mogen blijven, maar moet volgens art. 6 lid 3 van de wet weg. -/
theorem art16b_nietGenoeg :
    let eerste := Datum.nr ⟨2024, 9, 1⟩
    art16b_blijftBewaard true (Datum.nr ⟨2028, 9, 1⟩) (Datum.nr ⟨2029, 9, 1⟩) = true ∧
    art16b_blijftBewaard true (Datum.nr ⟨2028, 9, 1⟩) (Datum.nr ⟨2029, 9, 2⟩) = false ∧
    TijdelijkeWetOpvangOntheemdenOekraine.art6_lid3_magBewaren eerste (Datum.nr ⟨2028, 9, 2⟩) true = false ∧
    art16b_blijftBewaard false (Datum.nr ⟨2024, 9, 1⟩) eerste = false := by decide +kernel

end Wetgeving.RegelingOpvangOntheemdenOekraine
