import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H09.Raad

/-!
# Aanwijzingsbesluit veiligheidsrisicogebieden Nissewaard 2023–2024 (CVDR693516)

Besluit van de burgemeester van 14 maart 2023 op grond van art. 151b Gemeentewet en APV 2:76.
Bron: Gemeenteblad 2023, 112438 (15 maart 2023).
-/

namespace Wetgeving.VeiligheidsrisicogebiedenNissewaard

/-- De gebieden van art. 1, omsloten door en met inbegrip van de genoemde straten en wateren. -/
inductive Gebied where
  /-- Schenkelweg, watergang ten zuiden van de Fietsenmaker en ten zuiden van de Hekelingseweg,
  Hekelingseweg, Vierambachtenboezem, Beneden Molendijk (noordzijde speelplaats). -/
  | a
  /-- Saturnusstraat, De Olmen, Abelenstraat, Beukenlaan, De Waarsman, Kikkerveen, watergang nabij de
  apotheek, De Schouw, Gaard, watergang ten westen van de Bessengaard, de Kalmoesdreef en de
  Roggedreef, fietspad naar het westen, Gaffelvoorde, Ploegvoorde, Heemraadlaan, Galileïlaan. -/
  | b
  /-- Verdilaan, Oberonweg, Akkersweg, Akkerdonk, watergang ten noordwesten van de Majoraandonk,
  Meeldijk, watergang ten noorden van het Parelgras, A. van de Horstpad, J. Wagenaarstraat, Jan
  Damenweg, Bachbaan, Componistenpad. -/
  | c
  /-- Vlinderveen, De Dijkgraaf, De Schouw. -/
  | d
  deriving DecidableEq, Repr

/-- Art. 3: van 16 maart 2023 tot en met 15 maart 2024. -/
@[artikel "3"]
def art3_looptijd : Looptijd := ⟨⟨2023, 3, 16⟩, some ⟨2024, 3, 15⟩⟩

/-- Koppelpunt voor APV 2:76: een plek in gebied `g` (`none`: in geen van de gebieden) is op datum
`op` aangewezen als veiligheidsrisicogebied. -/
@[artikel "1"]
def art1_aangewezen (g : Option Gebied) (op : Datum) : Bool := g.isSome && art3_looptijd.geldtOp op

/-- Het besluit in de vorm van art. 151b Gemeentewet. Volgens de overwegingen zijn er wapens
aangetroffen en zijn er geweldsincidenten met messen geweest, en is het driehoeksoverleg gevoerd. Of duur
en gebied strikt noodzakelijk zijn, blijft een oordeel. -/
def besluit151b (striktNoodzakelijk : Bool) : Gemeentewet.Art151b_Aanwijzing where
  verleendBijVerordening := true
  verstoringDoorWapens := true
  ernstigeVrees := true
  overleg := [.burgemeester, .officierVanJustitie, .hoofdTerritoriaalOnderdeel]
  striktNoodzakelijk := striktNoodzakelijk
  opSchriftMetGebiedEnDuur := true
  van := art3_looptijd.van.nr
  tot := (⟨2024, 3, 16⟩ : Datum).nr

/-- Het besluit is rechtmatig als duur en gebied strikt noodzakelijk zijn. -/
theorem besluit151b_rechtmatig (n : Bool) : (besluit151b n).rechtmatig = n := by
  cases n <;> decide

/-- `tot` is de dag na de laatste dag van art. 3. -/
theorem besluit151b_duur :
    art3_looptijd.totEnMet.map (·.nr + 1) = some (besluit151b true).tot := by decide

/-- Op 9 februari 2024 waren alle vier de gebieden aangewezen. -/
theorem art1_februari2024 (g : Option Gebied) : art1_aangewezen g ⟨2024, 2, 9⟩ = g.isSome := by
  have : art3_looptijd.geldtOp ⟨2024, 2, 9⟩ = true := by decide
  simp [art1_aangewezen, this]

/-- Op de peildatum wijst dit besluit niets meer aan. -/
theorem art1_peildatum (g : Option Gebied) : art1_aangewezen g peildatum = false := by
  have : art3_looptijd.geldtOp peildatum = false := by decide
  simp [art1_aangewezen, this]

/-- De laatste dag telt mee. -/
example : art1_aangewezen (some .a) ⟨2024, 3, 15⟩ = true ∧
    art1_aangewezen (some .a) ⟨2024, 3, 16⟩ = false := by decide

end Wetgeving.VeiligheidsrisicogebiedenNissewaard
