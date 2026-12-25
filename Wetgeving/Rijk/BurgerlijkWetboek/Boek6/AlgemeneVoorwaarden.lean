import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6, art. 6:231, 6:236 en 6:238: algemene voorwaarden

Bron: BWBR0005289, toestand 9 december 2026. Art. 6:231 is sinds 2004 niet gewijzigd en art. 6:238 niet sinds 1999.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een beding, met wat art. 6:231 onder a erover vraagt. -/
@[artikel "6:231"]
structure Voorwaardenbeding where
  /-- "opgesteld teneinde in een aantal overeenkomsten te worden opgenomen" -/
  voorMeerOvereenkomsten : Bool
  /-- Het beding geeft "de kern van de prestaties" aan, zoals de prijs. -/
  kern : Bool
  /-- "duidelijk en begrijpelijk (…) geformuleerd" (open norm). -/
  duidelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 6:231 onder a: is dit een algemene voorwaarde? Een kernbeding valt er alleen buiten voor zover het duidelijk is. -/
@[artikel "6:231"]
def art6_231_a_algemeneVoorwaarde (b : Voorwaardenbeding) : Bool := b.voorMeerOvereenkomsten && !(b.kern && b.duidelijk)

/-- Art. 6:236, aanhef: de overeenkomst met "een natuurlijk persoon, die niet handelt in de uitoefening van een beroep of bedrijf". -/
@[artikel "6:236"]
def art6_236_consument (natuurlijkPersoon inBeroepOfBedrijf : Bool) : Bool := natuurlijkPersoon && !inBeroepOfBedrijf

/-- Art. 6:238 lid 2, tweede zin: "Bij twijfel over de betekenis van een beding, prevaleert de voor de wederpartij gunstigste uitleg."
`uitleggen` zijn de verdedigbare uitleggen en `last` zegt hoe zwaar een uitleg voor de wederpartij is. Staat er geen twijfel, dan is er
maar één uitleg. -/
@[artikel "6:238" 2]
def art6_238_lid2_prevaleert {α : Type} [BEq α] (consument : Bool) (b : Voorwaardenbeding) (uitleggen : List α) (last : α → Nat) (u : α) : Bool :=
  consument && art6_231_a_algemeneVoorwaarde b && uitleggen.contains u && uitleggen.all (last u ≤ last ·)

/-- **Een onduidelijke prijs ontsnapt niet.** Over een duidelijke prijs gaat de afdeling niet, maar bij een onduidelijke prijs geldt de
gunstigste uitleg wel. -/
theorem art6_238_onduidelijkePrijs {α : Type} [BEq α] (uitleggen : List α) (last : α → Nat) (u : α) :
    art6_238_lid2_prevaleert (art6_236_consument true false) ⟨true, true, true⟩ uitleggen last u = false ∧
    art6_238_lid2_prevaleert (art6_236_consument true false) ⟨true, true, false⟩ uitleggen last u =
      (uitleggen.contains u && uitleggen.all (last u ≤ last ·)) := by
  simp [art6_238_lid2_prevaleert, art6_231_a_algemeneVoorwaarde, art6_236_consument]

/-- **De uitkomst staat vast.** Prevaleren twee uitleggen, dan maken zij voor de wederpartij geen verschil. -/
theorem art6_238_eenUitkomst {α : Type} [BEq α] [LawfulBEq α] (c : Bool) (b : Voorwaardenbeding) (l : List α) (last : α → Nat) (u v : α)
    (hu : art6_238_lid2_prevaleert c b l last u = true) (hv : art6_238_lid2_prevaleert c b l last v = true) : last u = last v := by
  simp only [art6_238_lid2_prevaleert, Bool.and_eq_true, List.contains_iff_mem, List.all_eq_true, decide_eq_true_eq] at hu hv
  exact Nat.le_antisymm (hu.2 v hv.1.2) (hv.2 u hu.1.2)

end Wetgeving.BurgerlijkWetboek
