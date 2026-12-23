import Basis.Verwijzing
import Wetgeving.Rijk.Scheepvaartverkeerswet.H01.Begrippen

/-!
# Scheepvaartverkeerswet, hoofdstuk 2: verkeerstekens en regelruimte (art. 3–8 en 42)

Bron: zie `H01/Begrippen`.

De wet zelf regelt één soort voorwerp in of boven het water: het **verkeersteken** (art. 1 lid 1
onder g). Alleen het bevoegd gezag laat dat aanbrengen of verwijderen (art. 5 lid 1). Andere regels
voor voorwerpen staan in de reglementen krachtens art. 4, zoals het BPR, dat APV 5:24 lid 4 apart
noemt. APV 5:24 lid 4 zegt "door de Scheepvaartverkeerswet", niet "bij of krachtens".
-/

namespace Wetgeving.Scheepvaartverkeerswet

/-- Een voorwerp in, naast of boven het water. -/
structure Voorwerp where
  water : Water
  /-- Art. 1 lid 1 onder g: geeft aan het scheepvaartverkeer een inlichting over de toestand
  (onder 1°) of een inlichting, aanbeveling, gebod of verbod voor het gedrag (onder 2°). -/
  geeftInlichtingOfBevel : Bool
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder g: verkeersteken. -/
@[artikel "1" 1]
def art1_lid1_g_verkeersteken (v : Voorwerp) : Bool :=
  art1_lid1_d_scheepvaartweg v.water && v.geeftInlichtingOfBevel

/-- Art. 5 lid 1: over het aanbrengen of verwijderen van een verkeersteken beslist het bevoegd
gezag. Dit is het koppelpunt voor APV 5:24 lid 4: voor een voorwerp dat een verkeersteken is,
voorziet de wet; voor een steiger of meerpaal niet. -/
@[artikel "5" 1]
def art5_voorziet (v : Voorwerp) : Bool := art1_lid1_g_verkeersteken v

/-- Art. 5 lid 1: het teken is geplaatst op beslissing van het bevoegd gezag. -/
@[artikel "5" 1]
def art5_lid1_bevoegdGeplaatst (v : Voorwerp) (a : Aanwijzingen) (door : BevoegdGezag) : Bool :=
  art5_voorziet v && art2_bevoegdGezag v.water.beheerder a == some door

/-- Een steiger is geen verkeersteken, dus daar blijft APV 5:24 gelden (voor zover ook het BPR en
de andere regelingen niet voorzien). -/
theorem art5_steiger (w : Water) : art5_voorziet ⟨w, false⟩ = false := by
  simp [art5_voorziet, art1_lid1_g_verkeersteken]

/-- Art. 3 lid 1 en 2: de belangen waarvoor art. 4 mag worden toegepast. -/
@[artikel "3"]
inductive Art3_Belang where
  | veiligVlotVerkeer
  | instandhoudingScheepvaartweg
  | schadeWaterhuishoudingOeversWerken
  | externeVeiligheid
  | verontreinigingDoorSchepen
  /-- Lid 2 onder a: hinder of gevaar voor personen te water. Alleen naast een belang van lid 1. -/
  | personenTeWater
  /-- Lid 2 onder b: landschappelijke of natuurwetenschappelijke waarden. Idem. -/
  | landschapEnNatuur
  deriving DecidableEq, Repr

/-- Lid 1: een zelfstandig belang. -/
def Art3_Belang.lid1 : Art3_Belang → Bool
  | .personenTeWater | .landschapEnNatuur => false
  | _ => true

/-- Art. 3: regels krachtens art. 4 dienen ten minste één belang van lid 1. -/
@[artikel "3"]
def art3_regelToegestaan (belangen : List Art3_Belang) : Bool := belangen.any Art3_Belang.lid1

/-- Art. 42: de gemeenteraad mag over hetzelfde onderwerp regels stellen, voor zover die niet in
strijd zijn met regels bij of krachtens deze wet. Dit is de grondslag voor de aanvullende APV-regels
op het water. -/
@[artikel "42"]
def art42_gemeenteMagRegelen (strijdigMetHogereRegel : Bool) : Bool := !strijdigMetHogereRegel

end Wetgeving.Scheepvaartverkeerswet
