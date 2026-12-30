import Basis.Verwijzing
import Wetgeving.Rijk.WetOpDeHuurtoeslag.H02.HuurgrensEnNorminkomen

/-!
# Huisvestingswet 2014, art. 1, 7 en 8: middeldure huur en de huisvestingsvergunning

Bron: BWBR0035303, toestand 1 november 2026.
<https://wetten.overheid.nl/BWBR0035303/2026-11-01>

Alleen wat de huurtitel van het Burgerlijk Wetboek (art. 7:247b, 7:267–7:270 en 7:274) nodig heeft. Bedragen in centen per maand.
-/

namespace Wetgeving.Huisvestingswet2014

/-- Art. 1 lid 1: middeldure huurwoonruimte: een zelfstandige woning met een huur tussen de grens van de huurtoeslag en die van art. 3 lid 2 van de Uitvoeringswet huurprijzen woonruimte (`bovengrens`, bij maatregel vastgesteld en nog niet in Lean).
`naarKwaliteit`: de maximale huur volgens het puntenstelsel; `overeengekomen`: de huur bij de aanvang. Een van de twee is genoeg. -/
@[artikel "1" 1]
def art1_middeldureHuur (zelfstandigeWoning : Bool) (naarKwaliteit overeengekomen bovengrens : Nat) : Bool :=
  zelfstandigeWoning && ((decide (WetOpDeHuurtoeslag.art13_lid1_huurgrens true < naarKwaliteit) && decide (naarKwaliteit ≤ bovengrens)) ||
    (decide (WetOpDeHuurtoeslag.art13_lid1_huurgrens true < overeengekomen) && decide (overeengekomen ≤ bovengrens)))

/-- Hoe een woning onder hoofdstuk 2 valt (art. 7 lid 1). -/
@[artikel "7" 1]
structure Vergunningstelsel where
  /-- De huisvestingsverordening van de gemeente wijst deze categorie woonruimte aan. -/
  aangewezen : Bool := false
  /-- Deze persoon heeft een huisvestingsvergunning voor de woning. -/
  vergunning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8 lid 1: mag deze persoon de woning voor bewoning in gebruik nemen? -/
@[artikel "7" 1, artikel "8" 1]
def Vergunningstelsel.magBewonen (v : Vergunningstelsel) : Bool := !v.aangewezen || v.vergunning

/-- **Een kamer is nooit middeldure huur, en een dure woning met weinig punten wel**: de kwaliteit of de afgesproken prijs beslist. Precies op de huurtoeslaggrens telt de woning nog niet mee. -/
theorem art1_middelduur (k h b : Nat) : art1_middeldureHuur false k h b = false ∧ art1_middeldureHuur true 100000 150000 118000 = true ∧ art1_middeldureHuur true 80000 100000 118000 = true ∧ art1_middeldureHuur true 80000 150000 118000 = false ∧
    art1_middeldureHuur true 93293 93293 118000 = false ∧ art1_middeldureHuur true 93294 0 118000 = true ∧ art1_middeldureHuur true 0 118000 118000 = true ∧ ({ aangewezen := true } : Vergunningstelsel).magBewonen = false ∧
    ({ aangewezen := true, vergunning := true } : Vergunningstelsel).magBewonen = true ∧ ({} : Vergunningstelsel).magBewonen = true := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end Wetgeving.Huisvestingswet2014
