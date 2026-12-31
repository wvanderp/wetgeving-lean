import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, Boek 3: stukken bij een buitenlandse beslissing

Bron: BWBR0001827, toestand 14 juli 2026. Art. 986 lid 3 en 4. <https://wetten.overheid.nl/BWBR0001827/2026-07-14>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Wat de rechtbank naast het afschrift kan verlangen (art. 986 lid 3). -/
@[artikel "986" 3]
inductive Stukeis where
  /-- Een authentiek afschrift (art. 986 lid 2). -/
  | authentiekAfschrift
  | legalisatie
  /-- Een vertaling in het Nederlands die voor eensluidend is verklaard. -/
  | vertaling
  deriving DecidableEq, Repr

/-- Wie een vertaling voor eensluidend verklaart (art. 986 lid 3). -/
@[artikel "986" 3]
inductive Eensluidendverklaarder where
  | beedigdVertalerNederland
  /-- Een beëdigde vertaler, toegelaten in het land waar de beslissing is gegeven. -/
  | beedigdVertalerLandVanBeslissing
  /-- De diplomatieke of consulaire vertegenwoordiger van dat land in Nederland. -/
  | vertegenwoordigerInNederland
  | ander
  deriving DecidableEq, Repr

/-- Wat de verzoeker overlegt. -/
@[artikel "986" 3]
inductive Overgelegdstuk where
  | authentiekAfschrift
  | legalisatie
  | vertaling (eensluidendVolgens : Eensluidendverklaarder)
  deriving DecidableEq, Repr

/-- Art. 986 lid 3: aan welke eis dit stuk voldoet. Een vertaling telt alleen als een van de drie genoemden haar voor eensluidend verklaart. -/
@[artikel "986" 3]
def Overgelegdstuk.voldoetAan : Overgelegdstuk → Option Stukeis
  | .authentiekAfschrift => some .authentiekAfschrift
  | .legalisatie => some .legalisatie
  | .vertaling .ander => none
  | .vertaling _ => some .vertaling

/-- Hoe de rechtbank met de stukken verder gaat. -/
@[artikel "986" 4]
inductive Stukkenvervolg where
  | voldoende
  /-- Lid 4: "wordt de verzoeker de gelegenheid tot aanvulling gegeven". -/
  | gelegenheidTotAanvulling
  | onvoldoende
  deriving DecidableEq, Repr

/-- Art. 986 lid 3 en 4: de rechtbank kijkt of de stukken er zijn die zij `verlangd` heeft. Ontbreekt er iets, dan krijgt de verzoeker eerst de gelegenheid tot aanvulling. -/
@[artikel "986" 3, artikel "986" 4]
def art986_stukken (verlangd : List Stukeis) (overgelegd : List Overgelegdstuk) (gelegenheidGehad : Bool) : Stukkenvervolg :=
  if verlangd.all (overgelegd.filterMap (·.voldoetAan)).contains then .voldoende else if gelegenheidGehad then .onvoldoende else .gelegenheidTotAanvulling

/-- **Een verzoek strandt nooit op de stukken zonder dat de verzoeker ze mocht aanvullen**, en wat de rechtbank niet heeft verlangd, kan niet ontbreken. -/
theorem art986_lid4_eerstAanvullen (v : List Stukeis) (o : List Overgelegdstuk) :
    art986_stukken v o false ≠ .onvoldoende ∧ art986_stukken [] o true = .voldoende := by
  refine ⟨?_, by simp [art986_stukken]⟩
  unfold art986_stukken; split <;> simp

/-- **Een vertaling door een vriend telt niet, die van een beëdigde vertaler wel**, ook als die in het andere land is toegelaten. -/
theorem art986_lid3_vertaling :
    let met (v : Eensluidendverklaarder) := art986_stukken [.authentiekAfschrift, .vertaling] [.authentiekAfschrift, .vertaling v]
    met .ander false = .gelegenheidTotAanvulling ∧ met .ander true = .onvoldoende ∧ met .beedigdVertalerNederland true = .voldoende ∧
      met .beedigdVertalerLandVanBeslissing true = .voldoende ∧ met .vertegenwoordigerInNederland true = .voldoende := by decide

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
