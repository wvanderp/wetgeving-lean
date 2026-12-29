import Basis.Verwijzing
import Wetgeving.Rijk.Winkeltijdenwet.H01.Verboden

/-!
# Winkeltijdenwet, art. 1 en 6: het winkelbegrip voor de APV en de rustdagontheffing

Bron: BWBR0007952, toestand 1 januari 2022, geldend op 9 februari 2024. Zie `Verboden`.

APV 2:28 lid 2 a, 5:14 lid 2 a en 5:23 lid 2 verwijzen naar de winkel van art. 1. De APV voegt
telkens een eigen voorwaarde toe; die staat hier als feit naast de kenmerken van art. 1.
-/

namespace Wetgeving.Winkeltijdenwet

/-- Een ruimte met de kenmerken van art. 1. -/
structure Ruimte where
  voorPubliekToegankelijk : Bool
  besloten : Bool
  /-- Er plegen goederen (roerende lichamelijke zaken, geen betaalmiddelen) aan particulieren te
  worden verkocht. -/
  goederenAanParticulieren : Bool
  deriving DecidableEq, Repr

/-- Art. 1: de ruimte is een winkel. -/
@[artikel "1"]
def Ruimte.isWinkel (r : Ruimte) : Bool :=
  art1_winkel r.voorPubliekToegankelijk r.besloten r.goederenAanParticulieren

/-- **Koppelpunt APV 2:28 lid 2 onder a**: de inrichting bevindt zich in een winkel en haar
activiteiten vormen een nevenactiviteit van de winkelactiviteit. -/
def nevenactiviteitInWinkel (r : Ruimte) (nevenactiviteitVanWinkelactiviteit : Bool) : Bool :=
  r.isWinkel && nevenactiviteitVanWinkelactiviteit

/-- **Koppelpunt APV 5:14 lid 2 onder a** (`winkelbezorging`): aan huis afleveren van goederen in
het kader van de exploitatie van een winkel. -/
def bezorgingVanuitWinkel (r : Ruimte) (aanHuisAfleverenVanGoederen inKaderVanExploitatie : Bool) :
    Bool :=
  r.isWinkel && aanHuisAfleverenVanGoederen && inKaderVanExploitatie

/-- **Koppelpunt APV 5:23 lid 2** (`winkelruimte`): de ruimte is uitsluitend of nagenoeg geheel, en
voortdurend, als winkel in gebruik. "Nagenoeg geheel" en "voortdurend" zijn open normen. -/
def voortdurendWinkelruimte (r : Ruimte) (nagenoegGeheelAlsWinkel voortdurend : Bool) : Bool :=
  r.isWinkel && nagenoegGeheelAlsWinkel && voortdurend

/-- Bezorging vanuit een magazijn dat niet voor het publiek toegankelijk is (een webwinkel) valt niet
onder de uitzondering van APV 5:14 lid 2 onder a. -/
theorem webwinkel_geenUitzondering (b g x y : Bool) :
    bezorgingVanuitWinkel ⟨false, b, g⟩ x y = false := by
  simp [bezorgingVanuitWinkel, Ruimte.isWinkel, art1_winkel]

/-- Een kapperszaak verkoopt diensten en is dus geen winkel; een kledingzaak wel. -/
example : (Ruimte.isWinkel ⟨true, true, false⟩) = false ∧
    (Ruimte.isWinkel ⟨true, true, true⟩) = true := by decide

/-! ## Art. 6: ontheffing wegens een andere rustdag -/

/-- Art. 6 lid 1: burgemeester en wethouders **moeten** de ontheffing op verzoek verlenen. -/
@[artikel "6" 1]
def art6_lid1_moetVerlenen (opVerzoek kerkgenootschapMetAndereRustdag verklaringTeGoederTrouw : Bool) :
    Bool :=
  opVerzoek && (kerkgenootschapMetAndereRustdag || verklaringTeGoederTrouw)

/-- Art. 6 lid 1: een verleende ontheffing heft het verbod van art. 2 lid 1 onder a op. -/
@[artikel "6" 1]
def art6_ontheffing (verleend : Bool) : Verbod → Tijdstip → Bool
  | .lid1a, _ => verleend
  | _, _ => false

/-- Art. 6 lid 2: het voorschrift dat de winkel op de andere rustdag gesloten is. -/
@[artikel "6" 2]
def art6_lid2_gesloten (verleend andereRustdag : Bool) : Bool := verleend && andereRustdag

/-- Een winkelier krijgt de ontheffing op elk van beide gronden van lid 1, maar alleen op verzoek. Verleent
het college haar precies wanneer het moet, dan is een open winkel op een gewone zondagmiddag geen
overtreding als een van de gronden zich voordoet, en anders wel. -/
theorem art6_lid1_zondagOpen (opVerzoek kerkgenootschap verklaring : Bool) :
    art2_lid1_overtreding (fun _ _ => false)
      (art6_ontheffing (art6_lid1_moetVerlenen opVerzoek kerkgenootschap verklaring))
      { zondag := true, minuut := 12 * 60 } = false ↔
    opVerzoek = true ∧ (kerkgenootschap = true ∨ verklaring = true) := by
  revert opVerzoek kerkgenootschap verklaring
  decide

/-- De ontheffing heft alleen onder a op: op eerste Kerstdag op zondag blijft de winkel dicht. -/
theorem art6_kerstOpZondag :
    art2_lid1_overtreding (fun _ _ => false) (art6_ontheffing true)
      { zondag := true, feestdagen := [.eersteKerstdag], minuut := 12 * 60 } = true := by decide

end Wetgeving.Winkeltijdenwet
