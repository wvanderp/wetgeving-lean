import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Gemeente.Nissewaard.CamperplaatsenNissewaard.H01.Camperplaatsen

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
  ⟨"4:19", [1, 2], "kampeerplaatsen", .pasLater "CVDR750300/1" CamperplaatsenNissewaard.art5_looptijd.van⟩]

/-- Voor geen enkele van deze grondslagen is op de onderzoeksdatum een geldend besluit bekend. -/
theorem nietsBekend : metBesluit grondslagen = [] := by decide

theorem grondslagen_kloppen : grondslagen.all (·.status.klopt) = true := by decide

end Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk4
