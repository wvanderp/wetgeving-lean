import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenbesluit 2000, art. 3.1 lid 2 en 3 (oud): uitzetting tijdens een asielaanvraag van vóór 12 juni 2026

Bron: BWBR0011825, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0011825/2024-01-01>

Deze leden zijn op 12 juni 2026 vervallen (Stb. 2026, 128). Op een asielaanvraag van vóór die dag blijven zij van toepassing: rechtmatig verblijf tijdens de procedure is onderwerp a van het
overgangsrecht (Stb. 2026, 127, art. IX lid 6). Voor latere aanvragen geldt art. 10 van de Procedureverordening.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

open Vreemdelingenwet2000 (stb2026_127_artIX_lid6_oudRecht Verblijf)

/-- Art. 3.1 lid 2: de uitzonderingen a–e bij een eerste of volgende asielaanvraag. -/
@[artikel "3.1"]
structure Asieluitzonderingen where
  a_opvolgendNaAfwijzingOpvolgende : Bool := false
  b_eerderNietInBehandeling : Bool := false
  c_overleveringAanLidstaatOfTribunaal : Bool := false
  d_uitleveringAanDerdeLand : Bool := false
  e_louterVertraging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.1 lid 2 en 3: een asielaanvraag schort de uitzetting op, tenzij een uitzondering geldt;
de uitzonderingen gelden niet bij strijd met het Vluchtelingenverdrag, Unierecht, het EVRM of het
Antifolterverdrag. -/
@[artikel "3.1"]
def art3_1_lid2_3_achterwege (u : Asieluitzonderingen) (verdragsschendingBijUitzetting : Bool) : Bool :=
  verdragsschendingBijUitzetting ||
    !(u.a_opvolgendNaAfwijzingOpvolgende || u.b_eerderNietInBehandeling ||
      u.c_overleveringAanLidstaatOfTribunaal || u.d_uitleveringAanDerdeLand || u.e_louterVertraging)

/-- De procedure van een asielzoeker in de zin van art. 8 onder f van de wet, naar de dag van zijn aanvraag. -/
def asielprocedure (ingediend : Dag) (oud : Asieluitzonderingen) (verdragsschending : Bool)
    (nieuw : Procedureverordening.Verzoekersituatie) : Vreemdelingenwet2000.Procedure :=
  if stb2026_127_artIX_lid6_oudRecht .verblijfTijdensProcedure ingediend then
    .oudeAsielaanvraag (art3_1_lid2_3_achterwege oud verdragsschending) (nieuw.volgendVerzoek == .geen)
  else .asielaanvraag nieuw

/-- Bij dreigende schending van een verdrag blijft uitzetting onder het oude recht altijd achterwege. -/
theorem asiel_oud_verdrag (u : Asieluitzonderingen) : art3_1_lid2_3_achterwege u true = true := rfl

/-- **Gevaar voor de openbare orde is een nieuwe reden om het verblijf te verliezen.** Tot 12 juni 2026 stond het niet bij de uitzonderingen voor asiel; bij reguliere aanvragen wel. Wie een dag
eerder asiel vroeg, mag de beslissing dus afwachten, en wie een dag later kwam niet. -/
theorem asiel_gevaarNieuw (op : Dag) :
    let gevaar : Procedureverordening.Verzoekersituatie := { gevaar := true }
    Vreemdelingenwet2000.verblijftInStrijd
      { status := .andere, procedure := some (asielprocedure (Datum.nr ⟨2026, 6, 11⟩) {} false gevaar) } op = false ∧
    Vreemdelingenwet2000.verblijftInStrijd
      { status := .andere, procedure := some (asielprocedure (Datum.nr ⟨2026, 6, 12⟩) {} false gevaar) } op = true := by
  have h1 : asielprocedure (Datum.nr ⟨2026, 6, 11⟩) {} false { gevaar := true } = .oudeAsielaanvraag true true := by decide
  have h2 : asielprocedure (Datum.nr ⟨2026, 6, 12⟩) {} false { gevaar := true } = .asielaanvraag { gevaar := true } := by decide
  simp only [h1, h2]
  exact ⟨rfl, rfl⟩

end Wetgeving.Vreemdelingenbesluit2000
