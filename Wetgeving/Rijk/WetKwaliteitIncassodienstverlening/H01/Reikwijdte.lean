import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 1: begrippen en reikwijdte (art. 1 en 2)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>

De wet geldt alleen voor wie beroepsmatig geld int bij particulieren in Nederland, voor een ander of nadat hij de vordering heeft overgenomen.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

open BurgerlijkWetboek (Woonpersoon Plaats)

/-- Voor wie iemand de vordering int (art. 2 onder b). -/
@[artikel "2"]
inductive Vorderingsband where
  /-- De schuldeiser zelf int zijn eigen, oorspronkelijke vordering. -/
  | eigen
  | voorDerde
  | naOverdracht
  deriving DecidableEq, Repr

/-- Een activiteit "ter verkrijging van voldoening buiten rechte van een vordering tot betaling van een geldsom" (art. 1). -/
@[artikel "1"]
structure Incassowerk where
  /-- Een procedure bij de rechter valt niet onder het begrip. -/
  buitenRechte : Bool := true
  /-- Een vordering tot betaling van een geldsom, en niet bijvoorbeeld tot levering. -/
  geldsom : Bool := true
  /-- Art. 2 onder a: "in de uitoefening van een daarop gericht of mede gericht beroep of bedrijf". -/
  beroepOfBedrijf : Bool
  /-- Art. 2 onder a: "op een wijze alsof". -/
  alsofBeroepOfBedrijf : Bool := false
  band : Vorderingsband
  /-- De natuurlijke persoon die moet betalen; `none` bij een rechtspersoon. -/
  schuldenaar : Option Woonpersoon
  deriving DecidableEq, Repr

/-- **Art. 2**: valt het werk onder de wet? `inNederland` zegt welke plaatsen in Nederland liggen; de woonplaats volgt art. 1:10 en 1:12 BW. -/
@[artikel "1", artikel "2"]
def art2_valtOnderWet (inNederland : Plaats → Bool) (w : Incassowerk) : Bool :=
  w.buitenRechte && w.geldsom && (w.beroepOfBedrijf || w.alsofBeroepOfBedrijf) && w.band != .eigen &&
    w.schuldenaar.any fun p => p.woonplaats.any inNederland

/-- **Een winkel die haar eigen klanten aanmaant, valt buiten de wet**, ook als zij daar een hele afdeling voor heeft. Dat geldt ook voor wie geld int bij
een bv. Verkoopt de winkel haar vorderingen, dan valt de koper er wel onder. -/
theorem art2_eigenVordering (n : Plaats → Bool) (w : Incassowerk) (p : Plaats) (hp : n p = true) :
    art2_valtOnderWet n { w with band := .eigen } = false ∧ art2_valtOnderWet n { w with schuldenaar := none } = false ∧
    art2_valtOnderWet n { beroepOfBedrijf := true, band := .naOverdracht, schuldenaar := some { eigen := ⟨some p, none⟩ } } = true := by
  simp [art2_valtOnderWet, Woonpersoon.woonplaats, BurgerlijkWetboek.Woonsituatie.woonplaats, hp]

/-- **Doen alsof is genoeg.** Wie zich voordoet als incassobureau, valt onder de wet. -/
theorem art2_alsof (n : Plaats → Bool) (w : Incassowerk) :
    art2_valtOnderWet n { w with beroepOfBedrijf := false, alsofBeroepOfBedrijf := true } = art2_valtOnderWet n { w with beroepOfBedrijf := true } := by
  simp [art2_valtOnderWet]

/-- **Bevinding: bij curatele beslist de woonplaats van de curator.** Art. 2 vraagt de "woonplaats", en volgens art. 1:12 BW is dat voor wie onder
curatele staat die van de curator. Iemand die zelf in Nederland woont, mist zo de bescherming als zijn curator over de grens woont, en omgekeerd. -/
theorem art2_curatele (n : Plaats → Bool) (w : Incassowerk) (e : BurgerlijkWetboek.Woonsituatie) (c : Plaats) (hc : n c = false) :
    art2_valtOnderWet n { w with schuldenaar := some { eigen := e, afhankelijk := .curatele (some c) } } = false := by
  simp [art2_valtOnderWet, Woonpersoon.woonplaats, hc]

end Wetgeving.WetKwaliteitIncassodienstverlening
