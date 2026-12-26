import Wetgeving.Europa.Procedurerichtlijn.H03.Behandeling
import Wetgeving.Europa.Procedurerichtlijn.H05.Rechtsmiddel
import Wetgeving.Europa.Procedureverordening.H03.Duur
import Wetgeving.Europa.Procedureverordening.H05.Beroep
import Wetgeving.Europa.Procedureverordening.H06.Toepassing

/-!
# De Procedureverordening naast de richtlijn die zij vervangt

Art. 35 van de verordening vervangt art. 31 van de richtlijn, en art. 67 vervangt art. 46. Art. 79 lid 3 zegt welke van de twee geldt.
-/

namespace Wetgeving.Procedureverordening

/-- De uiterste dag voor een gewone behandeling zonder uitstel, volgens het recht dat voor dit verzoek geldt. -/
@[artikel "79" 3]
def uiterlijkVolgensUnierecht (indiening : Dag) (oud : Procedurerichtlijn.Verlenging) (nieuw : Nat) : Dag :=
  match art79_lid3_procedurerecht indiening with
  | .richtlijn2013_32 => Procedurerichtlijn.art31_lid3_uiterlijk indiening oud
  | .verordening => art35_uiterlijk .gewoon indiening nieuw

/-- **De langste termijn is een half jaar korter geworden**: van anderhalf jaar naar een jaar. Elke verlenging die nu mag, mocht vroeger ook. -/
theorem verlenging_korter :
    (∀ g n, Behandeling.gewoon.verlengingToegestaan g n = true → ({ gewoon := n } : Procedurerichtlijn.Verlenging).toegestaan = true) ∧
    ({ gewoon := 9, uitzonderlijk := 3 } : Procedurerichtlijn.Verlenging).toegestaan = true ∧
    ∀ g, Behandeling.gewoon.verlengingToegestaan g (9 + 3) = false := by
  refine ⟨fun g n h => ?_, rfl, fun g => ?_⟩
  · have := art35_hoogstensEenJaar g n h
    simp only [Procedurerichtlijn.Verlenging.toegestaan, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · simp [Behandeling.verlengingToegestaan, Behandeling.verlengbaarMet]

/-- Uitstel wegens een onzekere situatie in het land van herkomst kan nog steeds om dezelfde redenen, zolang de zaak niet versneld is. -/
theorem uitstel_zelfdeRedenen (o t g : Bool) :
    art35_lid7_uitstelMogelijk .gewoon o t g = Procedurerichtlijn.art31_lid4_uitstelMogelijk o t g := by
  cases o <;> cases t <;> cases g <;> rfl

/-- De grens van 21 maanden is gebleven. De verordening is er nooit strenger in: zij telt door tot een werkdag. -/
theorem grens21_gebleven (indiening : Dag) : Procedurerichtlijn.art31_lid5_uiterlijk indiening ≤ art35_lid7_uiterlijk indiening :=
  art73_nietVroeger indiening 21

set_option maxRecDepth 8000 in
/-- **Eén dag maakt een half jaar uit.** Bij een complexe zaak met de volle verlenging moet op een verzoek van 11 juni 2026 uiterlijk
11 december 2027 zijn beslist, en op een verzoek van 12 juni 2026 uiterlijk 14 juni 2027. -/
theorem overgang_eenDag :
    Kalender.datumVan (uiterlijkVolgensUnierecht (Datum.nr ⟨2026, 6, 11⟩) { gewoon := 9, uitzonderlijk := 3 } 6) = ⟨2027, 12, 11⟩ ∧
    Kalender.datumVan (uiterlijkVolgensUnierecht (Datum.nr ⟨2026, 6, 12⟩) { gewoon := 9, uitzonderlijk := 3 } 6) = ⟨2027, 6, 14⟩ := by
  decide

/-- Waartegen art. 67 lid 1 beroep openstelt, in de woorden van art. 46 van de richtlijn. -/
@[artikel "67" 1]
def Beslissing.volgensRichtlijn : Beslissing → Procedurerichtlijn.Bestreden
  | .intrekking _ => .intrekking
  | _ => .beslissingOpVerzoek

/-- **Ook de verordening noemt het niet tijdig beslissen niet.** Alles waartegen art. 67 lid 1 beroep geeft, stond al in art. 46 van de
richtlijn, en te laat beslissen hoort daar niet bij. -/
theorem nietTijdig_ookNuNiet (b : Beslissing) :
    Procedurerichtlijn.art46_lid1_genoemd b.volgensRichtlijn = true ∧ b.volgensRichtlijn ≠ .nietTijdigBeslist := by
  cases b <;> exact ⟨rfl, nofun⟩

end Wetgeving.Procedureverordening
