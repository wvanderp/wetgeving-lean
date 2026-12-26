import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingstijden
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H4.Festiviteiten

/-!
# Scenario: oud en nieuw in een café

Noor heeft een café in Spijkenisse Centrum en viert er de jaarwisseling van 2026 op 2027, met een band en versterkte muziek. Hoe laat moet het
café dicht? En hoe hard mag de muziek op de gevel van de buren klinken?

Artikelen: APV 2:29, 2:30 en 4:2, met de aanwijzingsbesluiten afwijkende sluitingstijden 2027 en collectieve festiviteiten 2026 en 2027. Noor
is verzonnen. Het café is een inrichting type B en heeft geen eigen ontheffing.
-/

namespace Wetgeving.APVNissewaard2020.Scenarios.OudEnNieuwInHetCafe

open H2 H4

/-- Het café, met het besluit van de burgemeester voor de Nieuwjaarsnacht. -/
def cafe : Art2_29_Inrichting :=
  { ruimte := art2_27_voorbeeldCafe
    besluit := some (art2_30_nieuwjaarEnKoningsnacht .letterlijk .centrumSpijkenisse) }

/-- De muziek binnen in het café op een moment, met de aanwijzingen van het college. -/
def muziek (t : Moment) : Geluidsituatie :=
  art4_geluidsituatie voorbeeldCafe ⟨.spijkenisse, true⟩ t art4_2_aanwijzingen [] true (some ⟨[true]⟩)

/-- De hoogste gemiddelde geluidswaarde op de gevel van een woning, in dB(A). -/
def gevel (t : Moment) : Option Nat := art4_grenswaarde (muziek t) .LArLT .gevel

/-- **De uitkomst.**

1. Het café mag tot 04.00 uur open blijven, en om 06.00 uur weer open.
2. Op oudejaarsavond geldt 63 dB(A), vanaf 23.00 uur en na middernacht 58 dB(A).
3. Van 02.00 tot 04.00 uur noemt de APV geen grens: het festiviteitenbesluit loopt nog, maar de tabel van 4:2 stopt om 02.00 uur. Volgens de
   toelichting op de APV geldt dan de landelijke norm weer, maar het artikel zelf zegt dat niet.
4. Na 04.00 uur is het café dicht en geldt weer 40 dB(A). -/
theorem uitkomst :
    ¬ art2_30_gesloten cafe (.op ⟨2027, 1, 1⟩ 3 59) ∧ art2_30_gesloten cafe (.op ⟨2027, 1, 1⟩ 4 0) ∧
    ¬ art2_30_gesloten cafe (.op ⟨2027, 1, 1⟩ 6 0) ∧
    gevel (.op ⟨2026, 12, 31⟩ 22 0) = some 63 ∧ gevel (.op ⟨2026, 12, 31⟩ 23 30) = some 58 ∧
    gevel (.op ⟨2027, 1, 1⟩ 0 30) = some 58 ∧
    art4_geldendRegime (muziek (.op ⟨2027, 1, 1⟩ 3 0)) = .geenNorm ∧
    gevel (.op ⟨2027, 1, 1⟩ 4 30) = some 40 := by
  decide +kernel

/-- Zonder de besluiten zou het café om 01.00 uur dicht moeten. -/
theorem zonderBesluit : art2_30_gesloten { cafe with besluit := none } (.op ⟨2027, 1, 1⟩ 1 0) := by decide +kernel

end Wetgeving.APVNissewaard2020.Scenarios.OudEnNieuwInHetCafe
