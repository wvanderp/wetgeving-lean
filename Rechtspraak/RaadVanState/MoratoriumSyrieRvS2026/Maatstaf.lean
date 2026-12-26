import Wetgeving.Europa.Procedurerichtlijn.H03.Behandeling
import Wetgeving.Europa.Procedureverordening.H06.Toepassing

/-!
# ABRvS 9 september 2026: een besluitmoratorium schort de beslistermijn alleen op

Bron: [ECLI:NL:RVS:2026:5232](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2026:5232). Art. 43 Vw 2000 (oud)
spreekt van verlengen "tot ten hoogste eenentwintig maanden". De Afdeling legt dat uit in het licht van art. 31 lid 4 van de
Procedurerichtlijn: uitstel duurt niet langer dan het moratorium.
-/

namespace Rechtspraak.MoratoriumSyrieRvS2026

open Wetgeving

/-- R.o. 1: het moratorium voor Syrië gold van 14 december 2024 tot en met 13 juni 2025. -/
@[overweging "1"] def eerste : Datum := ⟨2024, 12, 14⟩
@[overweging "1"] def laatste : Datum := ⟨2025, 6, 13⟩

/-- R.o. 6.2, 6.4 en 6.9: de uiterste beslisdag met een moratorium. De termijn staat stil zolang het geldt. Was zij al
verstreken, dan moet er na afloop een besluit komen: uiterlijk de eerste dag erna (r.o. 12). In elk geval geldt de grens van 21 maanden
(art. 31 lid 5 van de richtlijn). -/
@[overweging "6.2", overweging "6.4", overweging "6.9", overweging "12"]
def uitersteMetMoratorium (aanvraag uiterste moratoriumBegin moratoriumLaatste : Dag) : Dag :=
  min (Procedurerichtlijn.art31_lid5_uiterlijk aanvraag)
    (if uiterste < moratoriumBegin then moratoriumLaatste + 1
     else uiterste + (moratoriumLaatste + 1 - moratoriumBegin))

/-- Het moratorium duurde 182 dagen. -/
theorem duur : laatste.nr + 1 - eerste.nr = 182 := by decide

/-- De grens van 21 maanden wordt nooit overschreden. -/
theorem nooitNa21Maanden (a u b l : Dag) :
    uitersteMetMoratorium a u b l ≤ Procedurerichtlijn.art31_lid5_uiterlijk a := Nat.min_le_left ..

/-- R.o. 1: de dag van de aanvraag. -/
@[overweging "1"] def aanvraag : Datum := ⟨2024, 3, 15⟩

/-- R.o. 1.4: "Op deze zaak is het recht van toepassing dat gold vóór 12 juni 2026." Dat klopt met art. 79 lid 3 van de
Procedureverordening, ook al is de uitspraak van daarna. -/
@[overweging "1.4"]
theorem oudRecht : Procedureverordening.art79_lid3_procedurerecht aanvraag.nr = .richtlijn2013_32 := by decide

/-- Het gold voor elke aanvraag die nog onder dit moratorium viel. -/
theorem oudRecht_moratorium (a : Dag) (h : a ≤ laatste.nr) : Procedureverordening.art79_lid3_procedurerecht a = .richtlijn2013_32 := by
  have : laatste.nr < Procedureverordening.art79_lid2_vanaf.nr := by decide
  simp [Procedureverordening.art79_lid3_procedurerecht, Nat.lt_of_le_of_lt h this]

set_option maxRecDepth 8000 in
/-- R.o. 12: de minister had "uiterlijk op 14 juni 2025" moeten beslissen. De zes maanden eindigden op 15 september 2024, dus vóór het
moratorium. -/
@[overweging "12"]
theorem uiterlijk14juni2025 :
    Kalender.datumVan (uitersteMetMoratorium aanvraag.nr (Datum.nr ⟨2024, 9, 15⟩) eerste.nr laatste.nr) = ⟨2025, 6, 14⟩ := by decide

end Rechtspraak.MoratoriumSyrieRvS2026
