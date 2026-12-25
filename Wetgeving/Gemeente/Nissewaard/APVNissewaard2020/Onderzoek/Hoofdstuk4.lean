import Basis.Verwijzing
import Basis.Looptijd

/-!
# Uitvoeringsbesluiten bij APV-hoofdstuk 4: stand op 9 februari 2024

Gezocht in CVDR en in het Gemeenteblad van Nissewaard. De aanwijzing van collectieve
festiviteiten (4:2 lid 1 b) staat in `Wetgeving.Gemeente.Nissewaard.CollectieveFestiviteitenNissewaard`.
-/

namespace Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk4

/-- De grondslagen in hoofdstuk 4 en wat ervoor is gevonden. -/
def grondslagen : List Grondslagonderzoek := [
  ⟨"4:2", [2], "collectieve festiviteiten met langere sportverlichting", .nietGevonden⟩,
  ⟨"4:3", [3, 4], "meldingsformulier incidentele festiviteit en plaats van indiening",
    .nietGevonden⟩,
  ⟨"4:7", [], "weggedeelten en tijden voor straatvegen", .nietGevonden⟩,
  ⟨"4:10", [3], "waardevolle bomen, houtwallen en struiken", .nietGevonden⟩,
  ⟨"4:11", [4], "voorschriften bij een herplantplicht", .nietGevonden⟩,
  ⟨"4:13", [1, 2], "plaatsen en nadere regels voor opslag", .nietGevonden⟩,
  ⟨"4:19", [1, 2], "kampeerplaatsen", .pasLater "CVDR750300/1" ⟨2025, 12, 19⟩⟩]

/-- Voor geen enkele van deze grondslagen is op de onderzoeksdatum een geldend besluit bekend. -/
theorem nietsBekend : metBesluit grondslagen = [] := by decide

theorem grondslagen_kloppen : grondslagen.all (·.status.klopt) = true := by decide

/-- APV 4:19 lid 1 (uitzondering op het kampeerverbod van 4:18): is de plaats aangewezen door een
besluit dat op die dag geldt? De eerste bekende aanwijzing geldt vanaf 19 december 2025. -/
@[artikel "4:19" 1]
def art4_19_aangewezen (inBesluitCVDR750300 : Bool) (op : Datum) : Bool :=
  inBesluitCVDR750300 && (Looptijd.mk ⟨2025, 12, 19⟩ none).geldtOp op

/-- Bij het onderzoek gold de aanwijzing nog niet, op de peildatum wel: dan beslist de plaats. -/
theorem art4_19_sindsOnderzoek (b : Bool) :
    art4_19_aangewezen b onderzoeksdatum = false ∧ art4_19_aangewezen b peildatum = b := by
  cases b <;> decide

end Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk4
