import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Inzet

/-!
# Wiv 2017, hoofdstuk 4: rechtspersonen en maatregelen (art. 71–73)

Bron: zie `H01/Begrippen.lean`. Wie toestemming geeft en hoe lang, staat in `H03/Bevoegdheden.lean`; wie een instructie
krijgt, in `H03/Inzet.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 71: welke algemene artikelen voor een bevoegdheid gelden. Voor hoofdstuk 4 zijn dat er drie; voor § 3.2.5 alle. Voor
open bronnen (§ 3.2.3) noemen art. 28, 29 en 31 de paragraaf zelf; art. 30 noemt haar niet. -/
@[artikel "71"]
def algemeneArtikelen (p : Paragraaf) : List Nat :=
  match p with
  | .bijzonder => [28, 29, 30, 31]
  | _ => [28, 29, 31]

/-- De schakelbepaling klopt met hoe `Inzet.toegestaan` rekent: de rechtbank komt er wegens het beroepsgeheim precies bij als
art. 30 geldt. -/
theorem art71_beroepsgeheim (d : Dienst) (b : Bevoegdheid) (g : Grond) :
    (Inzet.mk d b g (.journalist true)).rechtbankWegensGeheim = (algemeneArtikelen b.paragraaf).contains 30 := by cases b <;> rfl

/-- Art. 72 lid 1: waarvoor een rechtspersoon dient. -/
@[artikel "72" 1]
inductive Rechtspersoondoel where
  | voorbereidingOperatie | ondersteuningOperatie | ander
  deriving DecidableEq, Repr

/-- Art. 72 lid 1–3: loopt de inzet van een rechtspersoon op een dag nog binnen de toestemming? De afbouw telt mee, zolang
die nodig is. -/
@[artikel "72" 1, artikel "72" 2, artikel "72" 3]
def art72_inzetLoopt (doel : Rechtspersoondoel) (door : Verlener) (vanaf eindOnderzoek afbouwNodig dag : Dag) : Bool :=
  doel != .ander && Bevoegdheid.rechtspersoon.verleners.contains door && decide (vanaf ≤ dag) &&
    decide (dag ≤ eindOnderzoek + afbouwNodig)

/-- Een dekmantelbedrijf hoeft niet elke drie maanden opnieuw te worden goedgekeurd, anders dan een tap; het kan nog
doorlopen als het onderzoek al klaar is. -/
theorem art72_geenVerlenging :
    let start := Datum.nr ⟨2020, 1, 1⟩
    let eind := Datum.nr ⟨2024, 1, 1⟩
    art72_inzetLoopt .ondersteuningOperatie .aangewezenAmbtenaar start eind (weken 26) (Datum.nr ⟨2024, 6, 1⟩) = true ∧
      art72_inzetLoopt .ondersteuningOperatie .aangewezenAmbtenaar start eind (weken 26) (Datum.nr ⟨2024, 8, 1⟩) = false ∧
      Bevoegdheid.tap.geldigheid = .termijn (.maanden 3) := by decide +kernel

/-- Art. 72 lid 4: de instemming en voorhang van art. 4.7 Comptabiliteitswet 2016 gelden niet voor een rechtspersoon van een
dienst. -/
@[artikel "72" 4]
def art72_lid4_voorhangNodig (doel : Rechtspersoondoel) : Bool := doel == .ander

vereist Comptabiliteitswet2016 art "4.7" voor art72_lid4_voorhangNodig
  omdat "lid 1 onder a en lid 4: oprichten van een privaatrechtelijke rechtspersoon"

theorem art72_lid4_geheim (doel : Rechtspersoondoel) (v e a dag : Dag) (d : Verlener) (h
    : art72_inzetLoopt doel d v e a dag = true) :
    art72_lid4_voorhangNodig doel = false := by cases doel <;> simp_all [art72_inzetLoopt, art72_lid4_voorhangNodig]

/-- Art. 73 lid 3: een maatregel geeft het minste nadeel en voldoet aan art. 26 lid 2–4. Lid 5 van art. 26 ("zo gericht
mogelijk") staat er niet bij. -/
@[artikel "73" 1, artikel "73" 3]
def art73_maatregelInOrde (p : Proportionaliteit) : Bool :=
  p.minsteNadeel && p.nadeelNietOnevenredig && p.evenredigAanDoel && !p.doelBereikt && !p.lichterVolstaat

/-- **Alleen gerichtheid valt weg.** Een maatregel die verder aan alles voldoet maar niet zo gericht mogelijk is, voldoet aan
de letter van art. 73 lid 3 en niet aan art. 26. Art. 26 lid 5 spreekt wel over elke "bevoegdheid"; `Inzet.toegestaan` past
het daarom ook op hoofdstuk 4 toe. -/
theorem art73_lid3_gericht (p : Proportionaliteit) :
    (art73_maatregelInOrde p = true ∧ p.inOrde = false) ↔ (art73_maatregelInOrde p = true ∧ p.zoGerichtMogelijk = false) := by
  obtain ⟨a, b, c, d, e, f⟩ := p
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
