import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.Slotbepalingen

/-!
# Burgerlijk Wetboek Boek 7A, titel 15: de altijddurende rente (art. 7A:1807–1810)

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 7A:1807: de geldgever bedingt rente tegen betaling van een hoofdsom die hij "aanneemt niet terug te zullen vorderen". -/
@[artikel "7A:1807"]
def art7A_1807_altijddurend (renteBedongen afstandVanTerugvordering : Bool) : Bool := renteBedongen && afstandVanTerugvordering

/-- Art. 7A:1808 lid 2: de vroegste dag van aflossing bij een beding van uitstel van `jaren` jaren: hoogstens tien. Lezing: een langer beding werkt voor tien jaar (art. 3:41); andere lezing: het is geheel nietig. -/
@[artikel "7A:1808" 1, artikel "7A:1808" 2]
def art7A_1808_aflosbaarVanaf (vestiging : Dag) (jaren : Nat) : Dag := Kalender.jarenLater vestiging (min jaren 10)

/-- Art. 7A:1808 lid 2: de langste opzegtermijn voor aflossing die geldt, in maanden: een bedongen termijn, hoogstens een jaar. Dezelfde lezing als bij het uitstel. -/
@[artikel "7A:1808" 2]
def art7A_1808_opzegtermijn (bedongenMaanden : Nat) : Nat := min bedongenMaanden 12

/-- **Aflossen kan altijd; meer dan tien jaar uitstel of meer dan een jaar opzeggen kan niet worden bedongen.** -/
theorem art7A_1808_grenzen : art7A_1808_aflosbaarVanaf (Datum.nr ⟨2026, 5, 1⟩) 25 = Datum.nr ⟨2036, 5, 1⟩ ∧ art7A_1808_aflosbaarVanaf (Datum.nr ⟨2026, 5, 1⟩) 0 = Datum.nr ⟨2026, 5, 1⟩ ∧
    art7A_1808_opzegtermijn 18 = 12 ∧ art7A_1808_opzegtermijn 3 = 3 ∧ art7A_1807_altijddurend true false = false := by decide +kernel

/-- Art. 7A:1809: waarom de schuldenaar tot aflossing kan worden gedwongen. -/
@[artikel "7A:1809"]
inductive Aflossingsgrond where
  /-- 1°: niets betaald op de renten van twee achtereenvolgende jaren. -/
  | tweeJaarNietBetaald
  /-- 2°: de beloofde zekerheid niet gesteld. -/
  | zekerheidNietGesteld
  /-- 3°: faillissement of schuldsanering natuurlijke personen. -/
  | faillissementOfSchuldsanering
  deriving DecidableEq, Repr

/-- Art. 7A:1810: kan de schuldenaar de aflossing nog afweren? Alleen in de eerste twee gevallen, door binnen twintig dagen na de gerechtelijke aanmaning alles te betalen of de zekerheid
te stellen. Art. 7A:2031 zondert deze termijn niet uit, dus de Algemene termijnenwet geldt. -/
@[artikel "7A:1810"]
def art7A_1810_herstelTot (g : Aflossingsgrond) (aanmaning : Dag) : Option Dag :=
  if g == .faillissementOfSchuldsanering then none else art7A_2031_einddag .elders aanmaning (.dagen 20)

/-- Art. 7A:1809 en 1810: kan aflossing worden gevorderd op grond `g`, na herstel op `hersteldOp`? -/
@[artikel "7A:1809", artikel "7A:1810"]
def art7A_1809_gedwongen (g : Aflossingsgrond) (aanmaning : Dag) (hersteldOp : Option Dag) : Bool :=
  !(art7A_1810_herstelTot g aanmaning).any fun tot => hersteldOp.any (· ≤ tot)

/-- **Twintig dagen na maandag 2 maart 2026 is zondag 22 maart, dus herstel kan nog op maandag 23 maart**; een dag later niet. Bij faillissement helpt betalen niet. -/
theorem art7A_1810_twintigDagen : let a := Datum.nr ⟨2026, 3, 2⟩; let m (d : Nat) := some (Datum.nr ⟨2026, 3, d⟩)
    art7A_1809_gedwongen .tweeJaarNietBetaald a (m 23) = false ∧ art7A_1809_gedwongen .tweeJaarNietBetaald a (m 24) = true ∧ art7A_1809_gedwongen .zekerheidNietGesteld a none = true ∧
    art7A_1809_gedwongen .faillissementOfSchuldsanering a (m 3) = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
