import Basis.Verwijzing

/-!
# Regeling nationale EZ-, LVVN- en KGG-subsidies, art. 4.2.a1: begrippen bij energie-innovatie

Bron: BWBR0035474, toestand 31 december 2026. <https://wetten.overheid.nl/BWBR0035474/2026-12-31>. Dit artikel geldt sinds 1 januari 2027 (Stcrt. 2026, 44462).
-/

namespace Wetgeving.RegelingNationaleEZSubsidies

/-- Wie het onderzoek doet. -/
@[artikel "4.2.a1"]
inductive Instelling where
  | kennisinstelling | hogeschool | mboSchool
  deriving DecidableEq, Repr

/-- Fundamenteel onderzoek, industrieel onderzoek of experimentele ontwikkeling door een instelling. -/
@[artikel "4.2.a1"]
structure Onderzoek where
  onafhankelijk : Bool
  /-- Binnen of ten behoeve van door de overheid bekostigd onderwijs. -/
  binnenBekostigdOnderwijs : Bool
  /-- Gericht op de verbetering of ontwikkeling van dat onderwijs. -/
  verbetertOnderwijs : Bool
  /-- In de boekhouding opgenomen als niet-economische activiteit. -/
  geboektNietEconomisch : Bool
  deriving DecidableEq, Repr

vereist WetHogerOnderwijsEnWetenschappelijkOnderzoek voor Instelling omdat "hogescholen en universiteiten uit de bijlage"
vereist WetEducatieEnBeroepsonderwijs art "1.1.1" voor Instelling omdat "beroepscollege of regionaal opleidingencentrum"

/-- Art. 4.2.a1: "niet-economische activiteiten". Een hogeschool of mbo-school moet aan vier eisen voldoen, een kennisinstelling aan twee. -/
@[artikel "4.2.a1"]
def art4_2_a1_nietEconomisch (i : Instelling) (o : Onderzoek) : Bool :=
  o.onafhankelijk && o.geboektNietEconomisch && (i == .kennisinstelling || (o.binnenBekostigdOnderwijs && o.verbetertOnderwijs))

/-- **Hetzelfde onderzoek kan aan een universiteit niet-economisch zijn en aan een hogeschool wel economisch**: precies als het los staat van
het onderwijs. Andersom kan niet. -/
theorem art4_2_a1_verschil (o : Onderzoek) :
    (art4_2_a1_nietEconomisch .hogeschool o = true → art4_2_a1_nietEconomisch .kennisinstelling o = true) ∧
      (art4_2_a1_nietEconomisch .kennisinstelling o = true →
        (art4_2_a1_nietEconomisch .hogeschool o = false ↔ (o.binnenBekostigdOnderwijs && o.verbetertOnderwijs) = false)) := by
  obtain ⟨a, b, c, d⟩ := o; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Hogescholen en mbo-scholen worden gelijk behandeld. -/
theorem art4_2_a1_hboMboGelijk (o : Onderzoek) : art4_2_a1_nietEconomisch .hogeschool o = art4_2_a1_nietEconomisch .mboSchool o := rfl

end Wetgeving.RegelingNationaleEZSubsidies
