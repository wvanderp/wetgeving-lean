import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht

/-!
# Burgerlijk Wetboek Boek 7A, titel 9: de maatschap en derden (art. 7A:1679–1682)

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 7A:1679: kan een vennoot de anderen verbinden? Alleen met hun volmacht. -/
@[artikel "7A:1679"]
def art7A_1679_verbindtAnderen (volmacht : Bool) : Bool := volmacht

/-- Art. 7A:1681: een beding dat een handeling voor rekening van de maatschap is aangegaan, verbindt de anderen bij volmacht, of als de zaak de maatschap tot voordeel strekte. -/
@[artikel "7A:1681"]
def art7A_1681_verbindtAnderen (volmacht maatschapGebaat : Bool) : Bool := art7A_1679_verbindtAnderen volmacht || maatschapGebaat

/-- **Zonder volmacht bindt een vennoot de anderen niet**, behalve als wat hij voor rekening van de maatschap aanging haar voordeel bracht. -/
theorem art7A_1681_voordeel : art7A_1679_verbindtAnderen false = false ∧ art7A_1681_verbindtAnderen false true = true ∧ art7A_1681_verbindtAnderen false false = false ∧ art7A_1681_verbindtAnderen true false = true := by decide

/-- Art. 7A:1680: hoe de vennoten met wie de schuldeiser handelde, verbonden zijn: "ieder voor gelijke som en gelijk aandeel", ook als hun aandelen verschillen, tenzij bij het aangaan
uitdrukkelijk naar evenredigheid is bepaald. `evenredigDeel`: dat deel van deze vennoot, als het zo is bepaald. -/
@[artikel "7A:1679", artikel "7A:1680"]
def art7A_1680_verdeling (evenredigDeel : Option Nat) : VerdelingAansprakelijkheid :=
  art6_6_verdeling false (evenredigDeel.map .ongelijk) none false

/-- **Wie maar een tiende van de maatschap heeft, betaalt toch een gelijk deel**: bij drie vennoten een derde van de schuld, niet het geheel. Is evenredigheid uitdrukkelijk bepaald, dan zijn deel. -/
theorem art7A_1680_gelijkDeel (s d : Nat) : (art7A_1680_verdeling none).teVorderen s 3 = (s, 3) ∧ (art7A_1680_verdeling (some d)).teVorderen s 3 = (d, 1) := by
  constructor <;> rfl

/-- **Een gezamenlijke opdracht is strenger dan art. 7A:1680**: nemen vennoten samen een opdracht aan en gaat die door hun schuld mis, dan is ieder voor het geheel aansprakelijk
(art. 7:407 lid 2), terwijl de schulden van de maatschap in gelijke delen gaan. -/
theorem art7A_1680_en_7_407 (n : Nat) (h : 2 ≤ n) : art7_407_lid2_geheel n true { schuld := true } = true ∧ art7A_1680_verdeling none = .gelijk := by
  simp [art7_407_lid2_geheel, Oorzaak.toerekenbaar, h, art7A_1680_verdeling, art6_6_verdeling]

/-- Art. 7A:1682: de maatschap kan uitvoering vorderen van een overeenkomst die een vennoot in haar naam aanging. -/
@[artikel "7A:1682"]
def art7A_1682_maatschapKanVorderen (inNaamVanMaatschap : Bool) : Bool := inNaamVanMaatschap

/-- **De maatschap mag nakoming vragen ook als de vennoot geen volmacht had**, al zijn de andere vennoten zonder volmacht niet gebonden. -/
theorem art7A_1682_zonderVolmacht : art7A_1682_maatschapKanVorderen true = true ∧ art7A_1679_verbindtAnderen false = false ∧ art7A_1682_maatschapKanVorderen false = false := by decide

end Wetgeving.BurgerlijkWetboek
