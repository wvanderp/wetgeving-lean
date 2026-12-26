import Basis.Tijd
import Wetgeving.Europa.Procedureverordening.H03.Afdoening

/-!
# Procedureverordening, art. 67 en 68: beroep, en blijven tijdens het beroep

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227).

Art. 68 lid 3 onder b is gewijzigd door Verordening (EU) 2026/463. In de oorspronkelijke tekst stonden de punten b en c van art. 38 lid 1 er
niet bij; wie naar een veilig derde land moest, mocht toen het beroep hier afwachten.
-/

namespace Wetgeving.Procedureverordening

/-- De beslissingen waar art. 67 en 68 onderscheid tussen maken. -/
@[artikel "67" 1, artikel "68" 3]
inductive Beslissing where
  /-- `versneld`: op het moment van de beslissing deed zich een geval van art. 42 lid 1 of 3 voor. `grensprocedure`: die van art. 43. -/
  | ongegrond (versneld grensprocedure : Bool)
  | nietOntvankelijk (grond : NietOntvankelijk) (grensprocedure : Bool)
  | implicietIngetrokken
  /-- Een volgend verzoek dat ongegrond of kennelijk ongegrond is. -/
  | volgendVerzoekOngegrond
  /-- Intrekking van bescherming. `openbareOrde`: op een van de gronden die lid 3 onder e noemt. -/
  | intrekking (openbareOrde : Bool)
  deriving DecidableEq, Repr

/-- Art. 68 lid 3: in deze gevallen is er geen recht om het beroep hier af te wachten. -/
@[artikel "68" 3]
def Beslissing.zonderBlijfrecht (nietBegeleideMinderjarige : Bool) : Beslissing → Bool
  | .ongegrond versneld grens => versneld || (grens && !nietBegeleideMinderjarige)
  | .nietOntvankelijk _ grens => !(grens && nietBegeleideMinderjarige)
  | .implicietIngetrokken | .volgendVerzoekOngegrond => true
  | .intrekking openbareOrde => openbareOrde

/-- Art. 68 lid 2, 3 en 4: de verzoeker mag blijven. `beroepOpen`: de beroepstermijn loopt nog, of er is op tijd beroep ingesteld en nog niet
beslist. `toegestaan`: de rechter heeft dat op verzoek of ambtshalve bepaald. -/
@[artikel "68" 2, artikel "68" 4]
def art68_magBlijven (b : Beslissing) (nietBegeleideMinderjarige beroepOpen toegestaan : Bool) : Bool :=
  beroepOpen && (!b.zonderBlijfrecht nietBegeleideMinderjarige || toegestaan)

/-- Art. 68 lid 7: in hoger beroep is er geen recht om te blijven; alleen de rechter kan het toestaan. -/
@[artikel "68" 7]
def art68_lid7_magBlijven (toegestaan : Bool) : Bool := toegestaan

/-- Art. 67 lid 7: binnen welke grenzen een lidstaat de beroepstermijn moet kiezen, voor een termijn in hele weken. Kort is vijf tot tien
dagen, anders is het twee weken tot een maand. Vier weken passen in elke maand. -/
@[artikel "67" 7]
def art67_lid7_toegestaan (kort : Bool) (inWeken : Nat) : Bool :=
  if kort then decide (5 ≤ weken inWeken) && decide (weken inWeken ≤ 10) else decide (2 ≤ inWeken) && decide (inWeken ≤ 4)

/-- Art. 67 lid 7 onder a: voor welke beslissingen de korte termijn geldt. Bij ongegrond alleen als zich een geval van art. 42 voordoet. -/
@[artikel "67" 7]
def Beslissing.korteBeroepstermijn : Beslissing → Bool
  | .ongegrond versneld _ => versneld
  | .nietOntvankelijk _ _ | .implicietIngetrokken => true
  -- Een volgend verzoek is zelf een geval van art. 42 (lid 1 onder g).
  | .volgendVerzoekOngegrond => true
  | .intrekking _ => false

/-- **Wie een kans heeft op een ander oordeel, mag blijven; in de zwakke zaken beslist de rechter.** In een gewone procedure is er bij
afwijzing altijd een recht om te blijven, met of zonder toestemming. -/
theorem art68_gewoneAfwijzing (m t : Bool) : art68_magBlijven (.ongegrond false false) m true t = true := by cases m <;> rfl

/-- Een niet-ontvankelijk verzoek geeft geen blijfrecht, behalve voor een kind zonder begeleiding aan de grens. -/
theorem art68_nietOntvankelijk (g : NietOntvankelijk) (m : Bool) :
    art68_magBlijven (.nietOntvankelijk g false) m true false = false ∧
    art68_magBlijven (.nietOntvankelijk g true) true true false = true := by cases m <;> exact ⟨rfl, rfl⟩

/-- Is de beroepstermijn ongebruikt voorbij, dan helpt ook toestemming van de rechter niet. -/
theorem art68_zonderBeroep (b : Beslissing) (m t : Bool) : art68_magBlijven b m false t = false := rfl

/-- Eén week past alleen in de korte termijn en twee weken alleen in de gewone. -/
theorem art67_lid7_weken (n : Nat) :
    (art67_lid7_toegestaan true n = true ↔ n = 1) ∧ (art67_lid7_toegestaan false n = true ↔ 2 ≤ n ∧ n ≤ 4) := by
  refine ⟨?_, by simp [art67_lid7_toegestaan]⟩
  constructor
  · intro h
    have h := Bool.and_eq_true_iff.1 h
    have h1 := of_decide_eq_true h.1
    have h2 := of_decide_eq_true h.2
    unfold weken at h1 h2
    omega
  · rintro rfl; rfl

/-- **In hoger beroep vervalt het recht om te blijven, ook in een gewone zaak.** Wat bij de rechtbank vanzelf ging, moet de vreemdeling dan aan de rechter vragen. -/
theorem art68_lid7_hogerBeroep (m : Bool) :
    art68_magBlijven (.ongegrond false false) m true false = true ∧ art68_lid7_magBlijven false = false ∧ art68_lid7_magBlijven true = true := by
  cases m <;> exact ⟨rfl, rfl, rfl⟩

end Wetgeving.Procedureverordening
