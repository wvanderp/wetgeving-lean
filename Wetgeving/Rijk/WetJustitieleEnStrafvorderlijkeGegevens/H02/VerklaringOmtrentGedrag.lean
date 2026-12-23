import Basis.Verwijzing
import Basis.Kalender

/-!
# Wet justitiële en strafvorderlijke gegevens: verklaring omtrent het gedrag

Bron: BWBR0014194, toestand 2023-11-01_0, geldend op 9 februari 2024. Art. 28–30 en 35.

APV 2:28a lid 2 onder h vraagt een verklaring omtrent het gedrag, "opgesteld binnen drie maanden
voorafgaand aan de aanvraag". De wet zelf kent geen geldigheidsduur; de drie maanden komen uit de APV.
-/

namespace Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens

/-- Van wie een verklaring afkomstig is. -/
inductive Afgever where
  | minister
  | burgemeester
  | buitenlandseAutoriteit
  | ander
  deriving DecidableEq, Repr

/-- Een overgelegde verklaring. -/
structure Verklaring where
  afgever : Afgever
  /-- Onderzoek naar het gedrag van de betrokkene, gelet op het doel van de aanvraag (art. 28). -/
  onderzoekNaarGedrag : Bool
  /-- Uitkomst: niet gebleken van bezwaren (art. 28). -/
  geenBezwarenGebleken : Bool
  opgesteldOp : Dag
  deriving DecidableEq, Repr

/-- Art. 28: is dit een verklaring omtrent het gedrag? -/
@[artikel "28"]
def art28_vog (v : Verklaring) : Bool :=
  v.afgever == .minister && v.onderzoekNaarGedrag && v.geenBezwarenGebleken

/-- Art. 30 lid 1: waar een natuurlijk persoon de aanvraag indient. -/
@[artikel "30" 1]
def art30_lid1_indienenBij (ingezeteneInBasisregistratie : Bool) : Afgever :=
  if ingezeteneInBasisregistratie then .burgemeester else .minister

/-- Art. 35 lid 1: de minister weigert als een geregistreerd strafbaar feit bij herhaling het doel in de
weg staat. Lid 3: een feit met een onherroepelijke vrijspraak telt niet mee. -/
@[artikel "35" 1]
def art35_weigert (feiten : List (Bool × Bool)) : Bool :=
  feiten.any fun (staatDoelInDeWeg, onherroepelijkVrijgesproken) =>
    staatDoelInDeWeg && !onherroepelijkVrijgesproken

/-- Koppelpunt voor APV 2:28a lid 2 onder h: een VOG, opgesteld ten hoogste `maanden` maanden vóór de
aanvraag. De grensdag zelf telt mee. -/
def vogOpgesteldBinnen (maanden : Nat) (v : Verklaring) (aanvraag : Dag) : Bool :=
  art28_vog v && decide (v.opgesteldOp ≤ aanvraag) &&
    decide (aanvraag ≤ Kalender.maandenLater v.opgesteldOp maanden)

/-- De burgemeester neemt de aanvraag aan maar geeft de verklaring niet af. -/
theorem art28_burgemeesterGeeftNietAf (o g : Bool) (d : Dag) :
    art28_vog ⟨.burgemeester, o, g, d⟩ = false := rfl

set_option maxRecDepth 8000 in
/-- Een VOG van 15 maart 2024 is bruikbaar bij een aanvraag tot en met 15 juni. -/
example :
    vogOpgesteldBinnen 3 ⟨.minister, true, true, Datum.nr ⟨2024, 3, 15⟩⟩ (Datum.nr ⟨2024, 6, 15⟩) = true ∧
    vogOpgesteldBinnen 3 ⟨.minister, true, true, Datum.nr ⟨2024, 3, 15⟩⟩ (Datum.nr ⟨2024, 6, 16⟩) = false :=
  by decide

end Wetgeving.WetJustitieleEnStrafvorderlijkeGegevens
