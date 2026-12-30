import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.RechtenBetrokkene
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Verdachte

/-!
# Het Wetboek van Strafvordering en de Wet justitiële en strafvorderlijke gegevens: inzage in de strafrechtsketendatabank

Voor de databank met strafrechtsketennummers (art. 27b lid 4) neemt lid 5 een reeks artikelen van de Wet justitiële en strafvorderlijke gegevens over.
Inzage regelt lid 6 zelf.
-/

namespace Wetgeving.WetboekVanStrafvordering

open WetJustitieleEnStrafvorderlijkeGegevens (Verzoek Afwijzingsgrond afwijzingMag)

/-- Art. 27b lid 5: de artikelen van de Wet justitiële en strafvorderlijke gegevens die ook voor de databank gelden. Van art. 1 zijn dat alleen de
onderdelen i, j en l tot en met z. -/
@[artikel "27b" 5]
def art27b_lid5_artikelen : List String :=
  ["1", "3", "7", "7a", "7b", "7d", "7e", "7f", "15", "16", "16a", "17a", "17b", "20", "22", "23", "24", "25", "26", "26a", "26b", "26c", "26d",
   "26e", "26f", "26g", "26h", "27"]

/-- Het artikel van de Wet justitiële en strafvorderlijke gegevens waarop een verzoek berust. -/
def grondslagVerzoek : Verzoek → String
  | .overzicht => "18"
  | .rectificatie | .vernietiging => "22"

/-- De laatste dag voor antwoord op een verzoek over de databank: bij inzage die van lid 6, anders via lid 5 die van de overgenomen wet. -/
@[artikel "27b" 5, artikel "27b" 6]
def databank_uitersteDag (v : Verzoek) (ontvangen : Dag) : Option Dag :=
  match v with
  | .overzicht => some (art27b_lid6_uitersteDag ontvangen)
  | v => if art27b_lid5_artikelen.contains (grondslagVerzoek v) then some (uitersteDag ontvangen (weken v.weken)) else none

/-- **Bij de databank is er altijd binnen vier weken antwoord.** Voor inzage in gewone justitiële gegevens mag de minister er zes weken over doen. -/
theorem databank_vierWeken (v : Verzoek) (ontvangen : Dag) : databank_uitersteDag v ontvangen = some (art27b_lid6_uitersteDag ontvangen) ∧
    art27b_lid6_uitersteDag ontvangen = uitersteDag ontvangen (weken 4) ∧ Verzoek.overzicht.weken = 6 := by cases v <;> exact ⟨rfl, rfl, rfl⟩

/-- **De minister mag inzage weigeren, maar de wet zegt niet waarom.** Lid 6 rekent op een afwijzing. De gronden daarvoor staan in art. 21 van de Wet
justitiële en strafvorderlijke gegevens, dat zonder grond geen afwijzing toelaat, en juist dat artikel neemt lid 5 niet over. -/
theorem databank_geenWeigeringsgrond (n s : Bool) : art27b_lid5_artikelen.contains "21" = false ∧ art27b_lid5_artikelen.contains "18" = false ∧
    art27b_lid5_artikelen.contains "22" = true ∧ afwijzingMag [] n s = false := by cases n <;> cases s <;> decide

verkeerdeVerwijzing in "27b" lid 6, staat "27b" lid 3, bedoeld "27b" lid 4,
  omdat "de gegevens die worden verwerkt staan in lid 4; lid 3 gaat over het uitwisselen"
verkeerdeVerwijzing in "27b" lid 6, staat "18", bedoeld WetJustitieleEnStrafvorderlijkeGegevens "18",
  omdat "de naam van de wet ontbreekt; dit wetboek heeft geen art. 18 met onderdelen a tot en met g"

end Wetgeving.WetboekVanStrafvordering
