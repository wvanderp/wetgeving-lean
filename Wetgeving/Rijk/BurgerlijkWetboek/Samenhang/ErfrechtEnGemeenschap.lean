import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.TestamentairBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Vereffening

/-!
# Samenhang: Boek 1 en Boek 3 van het Burgerlijk Wetboek met het erfrecht van Boek 4

Waar het huwelijksvermogensrecht, de woonplaats en het vruchtgebruik naar Boek 4 verwijzen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Wat iemand krachtens de wettelijke rechten van Boek 4 krijgt, valt buiten zijn volgende huwelijk, ook als de voorwaarden erfenissen wel laten meedelen**; een gewone erfenis volgt dan de voorwaarden (art. 1:94 lid 2 onder c en lid 4). De
erflater kan die rechten niet uitsluiten (art. 4:41). -/
theorem art1_94_wettelijkeRechten (c : Clausule) (k v : Bool) : (⟨.pensioenOfBoek4, c, k⟩ : Huwelijksgoed).inGemeenschap v = false ∧ (⟨.erfenisOfGift, .geen, false⟩ : Huwelijksgoed).inGemeenschap true = true ∧
    WettelijkRecht.vruchtgebruik.uitTeSluiten = false := by cases k <;> exact ⟨rfl, rfl, rfl⟩

/-- **Alleen het vruchtgebruik dat de langstlevende bij een overdracht houdt, geeft stemrecht op aandelen**: art. 3:219 noemt art. 4:19 en 4:21, en dat zijn precies de gevallen waarin de ouder of stiefouder nog leeft. Voor het
verzorgingsvruchtgebruik van art. 4:29 en 4:30 geldt de gewone regel: de hoofdgerechtigde stemt. -/
theorem art3_219_wilsrechten (v : Verdelingsschuldenaar) (p : Overdrachtsplichtige) (houdt : Bool) (h : v.overdracht = some (p, houdt)) :
    (Vruchtgebruikhandeling.stemmen houdt).bevoegd = (match v with | .ouderLeeft _ | .stiefouderLeeft => true | _ => false) := by
  have e (b : Bool) : (Vruchtgebruikhandeling.stemmen b).bevoegd = b := by cases b <;> rfl
  rw [e]
  exact art4_21_vruchtgebruikBijLeven v p houdt h

/-- **Loopt naast curatele een testamentair bewind, dan kan één kantonrechter beide doen** (art. 1:12 lid 4). Dat bewind geldt vanaf de sterfdag; zonder aanwijzing blijven er twee rechters. -/
theorem art1_12_testamentairBewind (sterfdag : Dag) : art1_12_lid4_eenRechter true (art4_153_inWerking sterfdag none sterfdag) true = true ∧ art1_12_lid4_eenRechter true (art4_153_inWerking sterfdag none sterfdag) false = false := by
  simp [art4_153_inWerking, art1_12_lid4_eenRechter]

/-- **Doet de weduwnaar afstand van de gemeenschap, dan moet hij dat binnen drie maanden doen, net als bij de verdeling ongedaan maken** (art. 1:104 en 4:18): beide termijnen beginnen bij hetzelfde overlijden. Alleen op de tweede past de Algemene
termijnenwet hier een weekend toe; valt de laatste dag op een werkdag, dan eindigen zij samen. -/
theorem art1_104_art4_18 : let d := Datum.nr ⟨2026, 2, 3⟩
    ({ einde := .overlijden d, ingeschreven := d } : Afstand).uiterlijk = Datum.nr ⟨2026, 5, 3⟩ ∧ ({ overleden := d, verklaring := d, ingeschreven := d } : Ongedaanmaking).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) ∧
    ({ einde := .overlijden (d + 1), ingeschreven := d } : Afstand).uiterlijk = Datum.nr ⟨2026, 5, 4⟩ ∧ ({ overleden := d + 1, verklaring := d, ingeschreven := d } : Ongedaanmaking).uiterlijk = some (Datum.nr ⟨2026, 5, 4⟩) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
