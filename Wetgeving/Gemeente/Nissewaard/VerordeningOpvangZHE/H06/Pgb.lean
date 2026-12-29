import Basis.Verwijzing
import Basis.VerkeerdeVerwijzing
import Basis.Kalender

/-!
# Verordening opvang en beschermde woonvormen Zuid-Hollandse Eilanden 2027, hoofdstuk 6: pgb en eigen bijdrage

Bron: CVDR772586, versie 1, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR772586/1>

Uitgewerkt zijn art. 6.1.7–6.1.9, 6.2.1 en 6.2.2. Bedragen zijn centen, behalve waar anders staat.
-/

namespace Wetgeving.VerordeningOpvangZHE

/-- Wie de hulp geeft (art. 6.1.7 lid 2). -/
@[artikel "6.1.7" 2]
inductive Hulpverlener where
  | inDienstVanAanbieder
  /-- Een ter zake gediplomeerde zelfstandige. -/
  | zelfstandige
  /-- Informele hulp: het minimumuurloon. -/
  | informeel (minimumuurloon : Nat)
  deriving DecidableEq, Repr

/-- Art. 6.1.7: het pgb-tarief: 100% of 80% van het tarief in natura, of het minimumuurloon, en nooit meer dan de kostprijs van de goedkoopste
passende voorziening in natura. -/
@[artikel "6.1.7" 1, artikel "6.1.7" 2]
def art6_1_7_tarief (inNatura goedkoopste : Nat) (h : Hulpverlener) : Nat :=
  min goedkoopste <| match h with
    | .inDienstVanAanbieder => inNatura
    | .zelfstandige => inNatura * 80 / 100
    | .informeel loon => loon

/-- Een pgb kost de gemeente nooit meer dan de goedkoopste zorg in natura, en een zelfstandige nooit meer dan een aanbieder. -/
theorem art6_1_7_begrensd (n g : Nat) (h : Hulpverlener) :
    art6_1_7_tarief n g h ≤ g ∧ art6_1_7_tarief n g .zelfstandige ≤ art6_1_7_tarief n g .inDienstVanAanbieder := by
  constructor
  · exact Nat.min_le_left ..
  · simp only [art6_1_7_tarief]; omega

/-- Art. 6.1.8 lid 9: per jaar vrij te besteden zonder verantwoording. -/
@[artikel "6.1.8" 9]
def art6_1_8_lid9_vrij : Nat := 25000

/-- Art. 6.1.8 lid 6, laatste streepje: "een vrij besteedbaar bedrag" mag niet uit het pgb worden betaald. -/
@[artikel "6.1.8" 6]
def art6_1_8_lid6_vrijBedragToegestaan : Bool := false

/-- **Lid 6 verbiedt wat lid 9 geeft.** Volgens lid 6 mag een pgb niet naar een vrij besteedbaar bedrag, volgens lid 9 is er € 250 per jaar vrij
te besteden. Interpretatiekeuze: lid 9 gaat als bijzondere regel voor. -/
@[artikel "6.1.8" 6, artikel "6.1.8" 9]
theorem art6_1_8_tegenspraak : art6_1_8_lid6_vrijBedragToegestaan = false ∧ 0 < art6_1_8_lid9_vrij := by decide

/-- Welke eigen bijdrage bij een beschermde woonvorm hoort (art. 6.1.8 lid 4 en 5). -/
@[artikel "6.1.8" 4, artikel "6.1.8" 5]
inductive EigenBijdrage where
  /-- Intramuraal, hoog: verblijfskosten kunnen uit het pgb. -/
  | hoog
  /-- Extramuraal, laag: de cliënt betaalt huur en voeding zelf. -/
  | laag
  deriving DecidableEq, Repr

/-- Art. 6.1.8 lid 4 en 5, voor een safehouse: met 24/7-toezicht de hoge bijdrage, zonder de lage. -/
@[artikel "6.1.8" 4, artikel "6.1.8" 5]
def art6_1_8_safehouse (toezicht24_7 : Bool) : EigenBijdrage := if toezicht24_7 then .hoog else .laag

/-- Art. 6.1.8 lid 4 en 5: mogen huur en voeding uit het pgb? Precies als de hoge bijdrage geldt. -/
@[artikel "6.1.8" 4, artikel "6.1.8" 5]
def EigenBijdrage.verblijfUitPgb : EigenBijdrage → Bool := (· == .hoog)

/-- Een safehouse valt onder beide regimes; het toezicht beslist wie de huur betaalt. -/
theorem art6_1_8_safehouse_huur (t : Bool) : (art6_1_8_safehouse t).verblijfUitPgb = t := by cases t <;> rfl

/-- Art. 6.1.9 lid 2: opschorting voor de duur van een opname.

De bepaling noemt "een omstandigheid als bedoeld in artikel 8.1", maar art. 8.1 gaat over de inhoud van de beschikking. Opname staat in art. 9.2
lid 2. Lid 1 heeft een eigen grens: ten hoogste dertien weken. `none`: zolang de opname duurt. -/
@[artikel "6.1.9" 1, artikel "6.1.9" 2]
def art6_1_9_maximumDagen (wegensOpname : Bool) : Option Nat := if wegensOpname then none else some (13 * 7)

verkeerdeVerwijzing in "6.1.9" lid 2, staat "8.1", bedoeld "9.2" lid 2, omdat "art. 8.1 regelt de beschikking, niet de opname"
verkeerdeVerwijzing in "2.2.2" lid 3, staat "2.2.2" lid 1, bedoeld "2.2.2" lid 2, omdat "het verzoek aan de lokale toegang staat in lid 2"

/-- Alleen een vermoeden van misbruik kent een uiterste termijn. -/
theorem art6_1_9_termijn (o : Bool) : art6_1_9_maximumDagen o = some 91 ↔ o = false := by cases o <;> decide

/-! ## Eigen bijdrage in de opvang -/

/-- Wat voor de bijdrage van belang is (art. 6.2.1 lid 4). -/
@[artikel "6.2.1" 4]
structure Verblijf where
  huiselijkGeweld : Bool
  /-- Onder a: de eerste of de laatste maand. -/
  eersteOfLaatsteMaand : Bool := false
  /-- Onder b: zelf verantwoordelijk voor huur en energie. -/
  zelfHuur : Bool := false
  /-- Onder c: de situatie van art. 2.1 lid 1 onder c Uitvoeringsbesluit Wmo 2015. -/
  uitgezonderdUitvoeringsbesluit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6.2.1 lid 3 en 4: is er over deze dag een bijdrage verschuldigd? -/
@[artikel "6.2.1" 3, artikel "6.2.1" 4]
def art6_2_1_verschuldigd (v : Verblijf) : Bool :=
  !(v.huiselijkGeweld && v.eersteOfLaatsteMaand) && !v.zelfHuur && !v.uitgezonderdUitvoeringsbesluit

/-- **De gratis eerste maand is er alleen na huiselijk geweld.** Een dakloze betaalt vanaf de eerste dag. -/
theorem art6_2_1_eersteMaand (h : Bool) : art6_2_1_verschuldigd { huiselijkGeweld := h, eersteOfLaatsteMaand := true } = !h := by
  cases h <;> decide

/-- Art. 6.2.2 lid 3: de bijdrage na huiselijk geweld: de bijstandsnorm minus de norm voor persoonlijke uitgaven. -/
@[artikel "6.2.2" 3]
def art6_2_2_lid3_bijdrage (bijstandsnorm persoonlijkeUitgaven : Nat) : Nat := bijstandsnorm - persoonlijkeUitgaven

vereist Participatiewet art "21" voor art6_2_2_lid3_bijdrage omdat "de norm voor alleenstaanden, alleenstaande ouders en gehuwden"

/-- Wie bijstand krijgt, houdt altijd de norm voor persoonlijke uitgaven over. -/
theorem art6_2_2_houdtOver (norm uitgaven : Nat) (h : uitgaven ≤ norm) : norm - art6_2_2_lid3_bijdrage norm uitgaven = uitgaven := by
  unfold art6_2_2_lid3_bijdrage; omega

end Wetgeving.VerordeningOpvangZHE
