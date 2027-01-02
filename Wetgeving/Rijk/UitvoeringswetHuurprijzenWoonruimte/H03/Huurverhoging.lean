import Basis.Verwijzing

/-!
# Uitvoeringswet huurprijzen woonruimte, art. 10 lid 2 onder a: drie inkomensgroepen

Bron: BWBR0014315, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0014315/2027-01-01>

Hoeveel een verhuurder de huur hoogstens mag verhogen, hangt mede af van het huishoudinkomen. Bedragen in hele euro's per jaar. Zij veranderen elk jaar op 1 januari bij ministeriële regeling. De percentages zelf staan ook in zo'n regeling, die nog niet in Lean staat.
-/

namespace Wetgeving.UitvoeringswetHuurprijzenWoonruimte

/-- De groepen van art. 10 lid 2 onder a, onder 1° tot en met 3°. -/
@[artikel "10" 2]
inductive Inkomensgroep where
  | laag | midden | hoog
  deriving DecidableEq, Repr

/-- De twee grensbedragen in 2027: voor een huurder alleen, en voor een huurder met een of meer andere bewoners. -/
@[artikel "10" 2]
def art10_lid2_grenzen (metAnderen : Bool) : Nat × Nat := if metAnderen then (71448, 97048) else (61742, 72787)

/-- Art. 10 lid 2 zoals het in 2026 luidde (toestand 4 juni 2026): de grensbedragen van dat jaar, voor een verhoging die toen inging. -/
@[artikel "10" 2]
def art10_lid2_grenzen2026 (metAnderen : Bool) : Nat × Nat := if metAnderen then (68858, 93531) else (59504, 70149)

/-- In welke groep valt een huishoudinkomen? Op de grens telt de lagere groep ("niet hoger … dan"). -/
@[artikel "10" 2]
def art10_lid2_groep (metAnderen : Bool) (inkomen : Nat) : Inkomensgroep :=
  if inkomen ≤ (art10_lid2_grenzen metAnderen).1 then .laag else if inkomen ≤ (art10_lid2_grenzen metAnderen).2 then .midden else .hoog

/-- **Gaan twee mensen samenwonen, dan kan de huur juist minder hard stijgen**: met € 72.787 zit een alleenstaande in de middengroep, met € 72.788 in de hoogste, en een stel met € 71.448 in de laagste. -/
theorem art10_lid2_samenwonen : art10_lid2_groep false 61742 = .laag ∧ art10_lid2_groep false 61743 = .midden ∧ art10_lid2_groep false 72787 = .midden ∧ art10_lid2_groep false 72788 = .hoog ∧
    art10_lid2_groep true 71448 = .laag ∧ art10_lid2_groep true 71449 = .midden ∧ art10_lid2_groep true 97048 = .midden ∧ art10_lid2_groep true 97049 = .hoog := by decide

/-- **Alle vier de grenzen gingen op 1 januari 2027 omhoog**, met 3,76%: wie in 2026 net in de middengroep zat, kan in 2027 bij gelijk inkomen in de laagste vallen. -/
theorem art10_lid2_omhoog (m : Bool) : let oud := art10_lid2_grenzen2026 m; let nieuw := art10_lid2_grenzen m
    10375 * oud.1 < 10000 * nieuw.1 ∧ 10000 * nieuw.1 < 10377 * oud.1 ∧ 10375 * oud.2 < 10000 * nieuw.2 ∧ 10000 * nieuw.2 < 10377 * oud.2 ∧ art10_lid2_grenzen2026 false = (59504, 70149) ∧ art10_lid2_grenzen2026 true = (68858, 93531) := by cases m <;> decide

end Wetgeving.UitvoeringswetHuurprijzenWoonruimte
