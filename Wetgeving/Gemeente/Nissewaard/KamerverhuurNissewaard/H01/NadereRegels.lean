import Basis.Verwijzing
import Basis.Looptijd

/-!
# Nadere regels Kamerverhuur 2022 (CVDR679262/1)

Vastgesteld door het college op 21 juni 2022 op grond van APV 2:37b lid 2, geldend van 9 juli 2022
zonder einddatum. Zij vervangen de Nadere regels Kamerverhuur 2021. De bijlagen die het formulier
vraagt, zijn hier niet afzonderlijk uitgewerkt.
-/

namespace Wetgeving.KamerverhuurNissewaard

/-- Art. 3: de looptijd. -/
@[artikel "3"]
def nadereRegels_looptijd : Looptijd := ⟨⟨2022, 7, 9⟩, none⟩

/-- Hoe een aanvraag is gedaan. -/
structure Aanvraag where
  /-- Lid 2: door de eigenaar van het kamerverhuurbedrijf. -/
  doorEigenaar : Bool
  /-- Lid 3: met het formulier van bijlage I. -/
  formulierBijlageI : Bool
  /-- Lid 4: schriftelijk bij het college. -/
  schriftelijkBijCollege : Bool
  /-- Lid 4: langs elektronische weg ingediend. -/
  elektronisch : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 2:37b lid 2**, art. 1 leden 2–4: de aanvraag voldoet. -/
@[artikel "1"]
def art1_voldoet (a : Aanvraag) : Bool :=
  a.doorEigenaar && a.formulierBijlageI && a.schriftelijkBijCollege && !a.elektronisch

/-- Een huurder die kamers onderverhuurt, kan de vergunning niet aanvragen; een e-mail volstaat
niet. -/
example : art1_voldoet ⟨true, true, true, false⟩ = true ∧ art1_voldoet ⟨false, true, true, false⟩ = false ∧
    art1_voldoet ⟨true, true, true, true⟩ = false := by decide

end Wetgeving.KamerverhuurNissewaard
