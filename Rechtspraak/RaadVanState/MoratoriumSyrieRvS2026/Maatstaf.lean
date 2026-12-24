import Wetgeving.Europa.Procedurerichtlijn.H03.Behandeling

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
verstreken, dan moet er na afloop een besluit komen; hier is dat de laatste dag van het moratorium. In elk geval geldt de
grens van 21 maanden (art. 31 lid 5 van de richtlijn). -/
@[overweging "6.2", overweging "6.4", overweging "6.9"]
def uitersteMetMoratorium (aanvraag uiterste moratoriumBegin moratoriumLaatste : Dag) : Dag :=
  min (Procedurerichtlijn.art31_lid5_uiterlijk aanvraag)
    (if uiterste < moratoriumBegin then moratoriumLaatste
     else uiterste + (moratoriumLaatste + 1 - moratoriumBegin))

/-- Het moratorium duurde 182 dagen. -/
theorem duur : laatste.nr + 1 - eerste.nr = 182 := by decide

/-- De grens van 21 maanden wordt nooit overschreden. -/
theorem nooitNa21Maanden (a u b l : Dag) :
    uitersteMetMoratorium a u b l ≤ Procedurerichtlijn.art31_lid5_uiterlijk a := Nat.min_le_left ..

end Rechtspraak.MoratoriumSyrieRvS2026
