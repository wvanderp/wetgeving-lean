import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Dwangsom
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.BijzondereBehandeling

/-!
# Awb, afdeling 8.2.4a: beroep bij niet tijdig handelen

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:55b–8:55f.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Een beroep tegen niet tijdig handelen. -/
@[artikel "8:55b", artikel "8:55f"]
inductive NietTijdigBeroep where
  /-- Art. 6:2 onder b: er is niet tijdig een besluit genomen. -/
  | besluit
  /-- Art. 8:55f: een beschikking van rechtswege (art. 4:20b) is niet tijdig bekendgemaakt. -/
  | bekendmakingVanRechtswege
  deriving DecidableEq, Repr

/-- Art. 8:55f: ook in dat tweede geval kan een belanghebbende beroep instellen, en geldt de hele afdeling. -/
@[artikel "8:55f" 1, artikel "8:55f" 2]
def NietTijdigBeroep.afdelingGeldt : NietTijdigBeroep → Bool
  | .besluit | .bekendmakingVanRechtswege => true

/-- Art. 8:55b lid 1 en 3: de laatste dag voor de uitspraak. Zonder zitting acht weken; met zitting "zo mogelijk"
dertien weken. `compleet`: de dag waarop het beroepschrift is ontvangen en voldoet aan art. 6:5. Ook de dertien weken
zijn vanaf die dag gerekend; lid 3 noemt geen begin. -/
@[artikel "8:55b" 1, artikel "8:55b" 3]
def art8_55b_uitspraakUiterlijk (compleet : Dag) (zittingNodig : Bool) : Option Dag :=
  AlgemeneTermijnenwet.einddag compleet (.weken (if zittingNodig then 13 else 8))

/-- Art. 8:55b lid 2 en 3: acht de rechter een zitting nodig, dan meldt hij dat zo spoedig mogelijk en behandelt hij de
zaak zo mogelijk versneld (art. 8:52). -/
@[artikel "8:55b" 2, artikel "8:55b" 3]
def art8_55b_zittingInOrde (gemeld versneldMogelijk versneld : Bool) : Bool := gemeld && (!versneldMogelijk || versneld)

/-- Art. 8:55c: bij een gegrond beroep stelt de rechter desgevraagd de verbeurde dwangsom vast, in euro. -/
@[artikel "8:55c"]
def art8_55c_dwangsom (gegrond gevraagd : Bool) (eersteDwangsomdag nu : Dag) : Option Nat :=
  if gegrond && gevraagd then some (art4_17_dwangsom eersteDwangsomdag nu) else none

vereist WetboekVanBurgerlijkeRechtsvordering art "611c" voor art8_55c_dwangsom
  omdat "art. 8:55c en 8:55d lid 2: verschuldigd aan en ten uitvoer te leggen door de aanvrager"
vereist WetboekVanBurgerlijkeRechtsvordering art "611g" voor art8_55c_dwangsom
  omdat "art. 8:55c en 8:55d lid 2: verjaring van de dwangsom"

/-- De uitspraak op een gegrond beroep tegen niet tijdig beslissen (art. 8:55d). -/
@[artikel "8:55d"]
structure Beslisopdracht where
  /-- De dag waarop de uitspraak is verzonden. -/
  verzonden : Dag
  /-- Lid 3: in bijzondere gevallen of wegens andere voorschriften een andere termijn. -/
  andereTermijn : Option Dag := none
  /-- Lid 2: de nadere dwangsom, in euro per dag. -/
  dwangsomPerDag : Nat
  deriving DecidableEq, Repr

/-- Art. 8:55d lid 1 en 3: uiterlijk op deze dag moet het besluit zijn bekendgemaakt. -/
@[artikel "8:55d" 1, artikel "8:55d" 3]
def Beslisopdracht.uitersteDag (o : Beslisopdracht) : Option Dag :=
  o.andereTermijn <|> AlgemeneTermijnenwet.einddag o.verzonden (.weken 2)

/-- Art. 8:55d lid 1: is het besluit al bekendgemaakt, dan komt er geen opdracht. -/
@[artikel "8:55d" 1]
def art8_55d_opdrachtNodig (gegrond bekendgemaakt : Bool) : Bool := gegrond && !bekendgemaakt

/-- Art. 8:55d lid 2: de nadere dwangsom die is verbeurd op de dag van bekendmaking, in euro. Een maximum noemt de wet
niet. -/
@[artikel "8:55d" 2]
def Beslisopdracht.verbeurd (o : Beslisopdracht) (bekendgemaakt : Dag) : Nat :=
  match o.uitersteDag with
  | some u => (bekendgemaakt - u) * o.dwangsomPerDag
  | none => 0

/-- Zolang het bestuursorgaan op tijd is, verbeurt het niets. -/
theorem Beslisopdracht.opTijdNiets (o : Beslisopdracht) (u b : Dag) (hu : o.uitersteDag = some u) (h : b ≤ u) :
    o.verbeurd b = 0 := by
  simp [Beslisopdracht.verbeurd, hu, Nat.sub_eq_zero_of_le h]

/-- Art. 8:55e lid 1: op verzet wordt binnen zes weken beslist. -/
@[artikel "8:55e" 1]
def art8_55e_lid1_uiterlijk (verzetGedaan : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verzetGedaan (.weken 6)

/-- Art. 8:55e lid 3: na gegrond verzet beslist de rechter zo spoedig mogelijk op het beroep. -/
@[artikel "8:55e" 3]
def art8_55e_lid3_moetOpBeroep (u : Verzetuitspraak) : Bool := !u.eersteUitspraakBlijft

end Wetgeving.Awb
