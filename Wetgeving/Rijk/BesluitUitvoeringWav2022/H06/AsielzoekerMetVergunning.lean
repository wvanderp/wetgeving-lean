import Wetgeving.Rijk.WetArbeidVreemdelingen.H01.Weigeringsgronden

/-!
# Besluit uitvoering Wav 2022, art. 6.2: werken tijdens een asielprocedure van meer dan zes maanden

Bron: BWBR0046078, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0046078/2026-08-01>

Dit artikel is na 12 juni 2026 niet aangepast aan de nieuwe weigeringsgrond voor asielzoekers in art. 8 lid 1 onder e 3° van de wet.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

open WetArbeidVreemdelingen (Weigeringsgrond Asielaanvraag art8_lid2_nietToegepast art8_lid1_e3_weigeren)
open Vreemdelingenwet2000 (Verblijf art8_gronden)

/-- De feiten bij een aanvraag voor een asielzoeker. -/
@[artikel "6.2" 1]
structure Asielzoekerswerk where
  /-- Onder a: de minister van Justitie en Veiligheid verklaart dat de aanvraag zes maanden in behandeling is. -/
  zesMaandenInBehandeling : Bool
  /-- Onder a: aanspraak op opvang (Wet Centraal Orgaan opvang asielzoekers of een vergelijkbaar voorschrift). -/
  opvang : Bool := true
  /-- Onder b. -/
  marktconform : Bool := true
  /-- Onder c: weken arbeid binnen 52 weken vanaf het begin. -/
  weken : Nat
  /-- Onder c: weken daarvan als artiest, musicus, filmmedewerker of technicus bij optredens. -/
  wekenArtiest : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 6.2 lid 1: de asielzoeker mag met een tewerkstellingsvergunning werken. -/
@[artikel "6.2" 1]
def art6_2_lid1_mag (v : Verblijf) (d : Dag) (w : Asielzoekerswerk) : Bool :=
  w.zesMaandenInBehandeling && w.opvang && (art8_gronden v d).any [Vreemdelingenwet2000.Grond.f, .h].contains && w.marktconform &&
    decide (w.weken ≤ 24) && decide (w.wekenArtiest ≤ 14)

/-- Een 25e week, of een 15e als artiest, is te veel. -/
theorem art6_2_lid1_weken (d : Dag) :
    let v : Verblijf := { status := .andere, procedure := some (.asielaanvraag {}) }
    art6_2_lid1_mag v d ⟨true, true, true, 24, 14⟩ = true ∧ art6_2_lid1_mag v d ⟨true, true, true, 25, 0⟩ = false ∧
      art6_2_lid1_mag v d ⟨true, true, true, 24, 15⟩ = false := ⟨rfl, rfl, rfl⟩

/-- Art. 6.2 lid 1, aanhef: "In afwijking van artikel 8, eerste lid, onderdelen a, b, e en g, van de wet". -/
@[artikel "6.2" 1]
def art6_2_lid1_afwijkingVan : List Weigeringsgrond := [.a, .b, .e, .g]

/-- **Bevinding: het besluit wijkt af van andere weigeringsgronden dan de wet toestaat.** Art. 8 lid 2 van de wet laat a, b, c, f en h los. Het besluit noemt a, b, e
en g. Voor e en g geeft de wet geen ruimte, en c, f en h noemt het besluit niet. -/
theorem art6_2_buitenDeWet :
    art6_2_lid1_afwijkingVan.filter (!art8_lid2_nietToegepast.contains ·) = [.e, .g] ∧
      art8_lid2_nietToegepast.filter (!art6_2_lid1_afwijkingVan.contains ·) = [.c, .f, .h] := by decide

/-- **Bevinding: voor een asielzoeker uit een veilig land zegt het besluit ja en de wet nee.** Duurt zijn versnelde procedure langer dan zes maanden, dan voldoet hij aan
art. 6.2, dat afwijkt van onderdeel e. Maar sinds 12 juni 2026 moet de vergunning juist op grond van onderdeel e 3° worden geweigerd. De wet gaat voor. -/
theorem art6_2_botstMetWet (d : Dag) (hd : Procedureverordening.art79_lid2_vanaf.nr ≤ d) :
    let v : Verblijf := { status := .andere, procedure := some (.asielaanvraag {}) }
    art6_2_lid1_mag v d { zesMaandenInBehandeling := true, weken := 24 } = true ∧ art6_2_lid1_afwijkingVan.contains .e = true ∧
      art8_lid1_e3_weigeren v d (some { ingediend := d, versneldWegens := [.veiligLandVanHerkomst] }) = true :=
  ⟨rfl, by decide, (WetArbeidVreemdelingen.art8_lid1_e3_ondanksVerblijf d hd).2⟩

/-- Wie op overdracht aan een andere lidstaat wacht, mag volgens allebei niet werken. -/
theorem art6_2_overdracht (d : Dag) (w : Asielzoekerswerk) (x : Asielaanvraag) :
    let v : Verblijf := { status := .andere, wachtOpDublinoverdracht := true }
    art6_2_lid1_mag v d w = false ∧ art8_lid1_e3_weigeren v d (some x) = true := by
  refine ⟨?_, WetArbeidVreemdelingen.art8_lid1_e3_overdracht d x⟩
  have : art8_gronden { status := .andere, wachtOpDublinoverdracht := true } d = [.m] := rfl
  simp [art6_2_lid1_mag, this]

end Wetgeving.BesluitUitvoeringWav2022
