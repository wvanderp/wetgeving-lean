import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidies

/-!
# Subsidieplafond en indieningsperiode Deelregeling Herkomstonderzoek

Bron: BWBR0053666, toestand 22 december 2026. <https://wetten.overheid.nl/BWBR0053666/2026-12-22>
-/

namespace Wetgeving.PlafondHerkomstonderzoek2026

/-- Art. 1 en 2: de periode, tot en met 8 april 2027. -/
@[artikel "1", artikel "2"]
def periode : Looptijd := ⟨⟨2026, 12, 17⟩, some ⟨2027, 4, 8⟩⟩

/-- Art. 3: in werking op de dag na de uitgifte van de Staatscourant. Het Basiswettenbestand noemt 22 december 2026. -/
@[artikel "3"]
def art3_inWerking : Datum := ⟨2026, 12, 22⟩

/-- De dag van bekendmaking volgt uit art. 3: de dag ervoor. -/
@[artikel "3"]
def bekendgemaakt : Dag := art3_inWerking.nr - 1

/-- Art. 1: het plafond, in hele euro's, als plafond in de zin van art. 4:22 Awb. De verdeling staat in de deelregeling, die niet in Lean
staat; `verdeling` zegt of zij daar is bepaald en bij de bekendmaking is vermeld. -/
@[artikel "1"]
def art1_plafond (verdeling : Bool) : Awb.Subsidieplafond where
  bedrag := 1282650
  begin_ := periode.van.nr
  eind := Datum.nr ⟨2027, 4, 8⟩
  bijOfKrachtensVoorschrift := true
  bekendgemaakt := bekendgemaakt
  verdelingBepaald := verdeling
  verdelingVermeld := verdeling

/-- Art. 2: is de aanvraag op tijd? De laatste dag sluit om 16.00 uur (Nederlandse tijd). -/
@[artikel "2"]
def art2_opTijd (d : Datum) (minuut : Nat) : Bool :=
  periode.geldtOp d && (decide (d.nr < Datum.nr ⟨2027, 4, 8⟩) || decide (minuut < klok 16 0))

/-- De twee kloktijden in art. 2 zijn hetzelfde moment: CEST is UTC+2 en AST is UTC−4. In minuten UTC. -/
theorem art2_zelfdeMoment : klok 16 0 - klok 2 0 = klok 10 0 + klok 4 0 := by decide

/-- **Het plafond is te laat bekendgemaakt.** Art. 4:27 lid 1 Awb wil dat vóór het begin van het tijdvak, 17 december. Dit besluit kwam op
21 december. -/
theorem art1_teLaat (verdeling : Bool) : (art1_plafond verdeling).inOrde = false := by cases verdeling <;> decide +kernel

/-- **Wie van 17 tot en met 20 december aanvroeg, heeft van het plafond geen last** (art. 4:27 lid 2 Awb), tenzij het voorbehoud van art. 4:28
geldt. Voor wie later aanvroeg, werkt het wel. -/
theorem art1_werktVanaf (d : Dag) :
    Awb.art4_27_werktTegenAanvraag (art1_plafond true).begin_ bekendgemaakt d ⟨false, false, false⟩ = true ↔
      Datum.nr ⟨2026, 12, 21⟩ ≤ d := by
  have h1 : ¬ bekendgemaakt < (art1_plafond true).begin_ := by decide +kernel
  have h2 : bekendgemaakt = Datum.nr ⟨2026, 12, 21⟩ := by decide +kernel
  simp [Awb.art4_27_werktTegenAanvraag, Awb.Art4_28_Begrotingsvoorbehoud.geldt, h1]
  rw [h2]

/-- Zulke vroege aanvragen waren volgens art. 2 wel al mogelijk, ook al gold het besluit nog niet. -/
theorem art2_vroegeAanvraag : art2_opTijd ⟨2026, 12, 18⟩ (klok 12 0) = true ∧ Datum.nr ⟨2026, 12, 18⟩ < art3_inWerking.nr ∧
    art2_opTijd ⟨2027, 4, 8⟩ (klok 15 59) = true ∧ art2_opTijd ⟨2027, 4, 8⟩ (klok 16 0) = false := by decide +kernel

end Wetgeving.PlafondHerkomstonderzoek2026
