import Basis.Verwijzing

/-!
# Vreemdelingenwet 2000, art. 106aa en 107b: vingerafdrukken en gezichtsherkenning

Bron: BWBR0011823, toestand 17 december 2026. Art. 106aa: Stb. 2026, 127. Art. 107b: Stb. 2025, 175, sinds 9 juli 2025.
<https://wetten.overheid.nl/BWBR0011823/2026-12-17>
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Wie voor Eurodac biometrische gegevens kan afnemen. -/
@[artikel "106aa" 1]
inductive Afnemer where
  | ministerAsielEnMigratie
  /-- De ambtenaren van art. 46 en 47. -/
  | grensOfToezichtambtenaar
  | ministerBuitenlandseZaken
  | ander
  deriving DecidableEq, Repr

/-- Art. 106aa lid 1: alleen van de personen en voor de doelen van art. 13 lid 1 van de Eurodac-verordening. -/
@[artikel "106aa" 1]
def art106aa_magAfnemen (a : Afnemer) (persoonEnDoelVolgensEurodac : Bool) : Bool := a != .ander && persoonEnDoelVolgensEurodac

/-- Een doel buiten de verordening maakt afnemen voor iedereen onbevoegd. -/
theorem art106aa_anderDoel (a : Afnemer) : art106aa_magAfnemen a false = false := by cases a <;> rfl

/-- Een verwerking bij een geautomatiseerde grenspoort. Tijden in uren. -/
@[artikel "107b" 1]
structure Grenspoort where
  /-- Nodig voor unieke identificatie bij de grenscontrole van art. 8 Schengengrenscode. -/
  noodzakelijk : Bool
  geautomatiseerdSysteem : Bool := true
  /-- Een Europese verordening staat de verwerking al toe; dan is art. 107b niet nodig. -/
  alToegestaan : Bool := false
  bewaardUren : Nat
  deriving DecidableEq, Repr

/-- Art. 107b lid 1: het verbod om biometrische gegevens te verwerken is door dit artikel opgeheven. -/
@[artikel "107b" 1]
def Grenspoort.uitzonderingGeldt (g : Grenspoort) : Bool := g.noodzakelijk && g.geautomatiseerdSysteem && !g.alToegestaan

/-- Art. 107b lid 2: gegevens op grond van lid 1 worden hooguit 24 uur bewaard. -/
@[artikel "107b" 2]
def Grenspoort.bewaringInOrde (g : Grenspoort) : Bool := !g.uitzonderingGeldt || decide (g.bewaardUren ≤ 24)

vereist AVG art "9" lid 2 voor Grenspoort.uitzonderingGeldt omdat "onder g: het zwaarwegende algemeen belang"

/-- De grens van 24 uur geldt alleen voor wat op dit artikel steunt. Een dag en een uur is dan te lang. -/
theorem art107b_eenUurTeLang :
    ({ noodzakelijk := true, bewaardUren := 24 } : Grenspoort).bewaringInOrde = true ∧
    ({ noodzakelijk := true, bewaardUren := 25 } : Grenspoort).bewaringInOrde = false ∧
    ({ noodzakelijk := true, alToegestaan := true, bewaardUren := 25 } : Grenspoort).bewaringInOrde = true := by decide

end Wetgeving.Vreemdelingenwet2000
