import Basis.Verwijzing

/-!
# Uitvoeringswet huurprijzen woonruimte, art. 10 lid 2 onder a: drie inkomensgroepen

Bron: BWBR0014315, toestand 4 juni 2026.
<https://wetten.overheid.nl/BWBR0014315/2026-06-04>

Hoeveel een verhuurder de huur hoogstens mag verhogen, hangt mede af van het huishoudinkomen. Bedragen in hele euro's per jaar. Zij veranderen elk jaar op 1 januari bij ministeriële regeling. De percentages zelf staan ook in zo'n regeling, die nog niet in Lean staat.
-/

namespace Wetgeving.UitvoeringswetHuurprijzenWoonruimte

/-- De groepen van art. 10 lid 2 onder a, onder 1° tot en met 3°. -/
@[artikel "10" 2]
inductive Inkomensgroep where
  | laag | midden | hoog
  deriving DecidableEq, Repr

/-- De twee grensbedragen: voor een huurder alleen, en voor een huurder met een of meer andere bewoners. -/
@[artikel "10" 2]
def art10_lid2_grenzen (metAnderen : Bool) : Nat × Nat := if metAnderen then (68858, 93531) else (59504, 70149)

/-- In welke groep valt een huishoudinkomen? Op de grens telt de lagere groep ("niet hoger … dan"). -/
@[artikel "10" 2]
def art10_lid2_groep (metAnderen : Bool) (inkomen : Nat) : Inkomensgroep :=
  if inkomen ≤ (art10_lid2_grenzen metAnderen).1 then .laag else if inkomen ≤ (art10_lid2_grenzen metAnderen).2 then .midden else .hoog

/-- **Gaan twee mensen samenwonen, dan kan de huur juist minder hard stijgen**: met € 70.000 zit een alleenstaande in de middengroep, met € 71.000 in de hoogste, en een stel met € 68.858 in de laagste. -/
theorem art10_lid2_samenwonen : art10_lid2_groep false 59504 = .laag ∧ art10_lid2_groep false 59505 = .midden ∧ art10_lid2_groep false 70149 = .midden ∧ art10_lid2_groep false 70150 = .hoog ∧
    art10_lid2_groep true 68858 = .laag ∧ art10_lid2_groep true 68859 = .midden ∧ art10_lid2_groep true 93531 = .midden ∧ art10_lid2_groep true 93532 = .hoog := by decide

end Wetgeving.UitvoeringswetHuurprijzenWoonruimte
