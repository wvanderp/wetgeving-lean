import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Toegangsvorm

/-!
# Burgerlijk Wetboek Boek 2: de digitale algemene vergadering van nv, bv en coöperatie (art. 2:53a lid 3, 2:117a, 2:117aa en 2:227a)

Bron: BWBR0003045, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>

De voorwaarden voor het gebruik van het middel (art. 2:117a lid 3, 2:117aa lid 5 en 2:227a lid 3) staan in `Boek2/NvStemmen.lean` en `Boek2/BvVergadering.lean`, de oproeping in `Boek2/NvVergadering.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:117a lid 6, 2:117aa lid 1 en 2:227a lid 6: aandelen of certificaten staan op "een gereglementeerde markt … of een met een gereglementeerde markt vergelijkbaar systeem uit een staat die geen
lidstaat is". Ruimer dan `Notering.beurs`, dat New York niet meetelt, en smaller dan `Notering.ruim`, dat ook een multilaterale handelsfaciliteit kent. -/
@[artikel "2:117a" 6, artikel "2:117aa" 1, artikel "2:227a" 6]
def Notering.digitaleBeurskring (n : Notering) : Bool := n == .gereglementeerdeMarkt || n == .vergelijkbaarBuitenEU

/-- Art. 2:117aa lid 3: een omstandigheid waaronder een vergadering van een beursvennootschap alleen digitaal is. -/
@[artikel "2:117aa" 3]
structure Digitaalomstandigheid where
  /-- "Bij … de statuten" bepaald; anders "krachtens de statuten". -/
  inStatutenZelf : Bool := true
  /-- Zij is vermeld "bij de oproeping voor de algemene vergadering waarin een voorstel tot wijziging van de statuten als bedoeld in lid 2 wordt gedaan". -/
  inOproepingStatutenwijziging : Bool := false
  /-- Zij doet zich voor bij de vergadering waar het om gaat. -/
  doetZichVoor : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:117aa lid 3: de omstandigheid telt. Staat zij niet in de statuten zelf, dan moesten de aandeelhouders haar kennen toen zij over de statuten stemden (lezing: anders telt zij niet). -/
@[artikel "2:117aa" 3]
def Digitaalomstandigheid.telt (o : Digitaalomstandigheid) : Bool := o.doetZichVoor && (o.inStatutenZelf || o.inOproepingStatutenwijziging)

/-- Wat bij een nv, bv of coöperatie is geregeld over de toegang tot haar vergaderingen. -/
@[artikel "2:117a" 1, artikel "2:117aa" 2, artikel "2:117aa" 3, artikel "2:227a" 1]
structure Toegangsregeling where
  /-- De vormen op afstand die de statuten toelaten. Bij een beursvennootschap: voor een andere vergadering dan die over de jaarrekening (art. 2:117aa lid 2 onder b). -/
  statuten : List Toegangsvorm := []
  /-- Art. 2:117aa lid 2 onder a: de statuten laten toe dat de vergadering over de jaarrekening ook elektronisch toegankelijk is. -/
  jaarrekeningHybride : Bool := false
  omstandigheden : List Digitaalomstandigheid := []
  nood : Option Noodvergadering := none
  deriving DecidableEq, Repr

/-- Art. 2:117a lid 1, 2:117aa lid 2 en 3 en 2:227a lid 1 en 6: deze vorm is volgens de statuten toegelaten. Een beursvennootschap stelt haar jaarrekening nooit alleen digitaal vast, en vergadert
verder alleen digitaal onder vooraf bepaalde omstandigheden. Een zaal vraagt geen regel in de statuten; of de statuten de zaal uitsluiten, telt hier niet. -/
@[artikel "2:117a" 1, artikel "2:117a" 6, artikel "2:117aa" 1, artikel "2:117aa" 2, artikel "2:117aa" 3, artikel "2:227a" 1, artikel "2:227a" 6]
def Toegangsregeling.volgensStatuten (t : Toegangsregeling) (n : Notering) (overJaarrekening : Bool) : Toegangsvorm → Bool
  | .fysiek => true
  | .hybride => if n.digitaleBeurskring && overJaarrekening then t.jaarrekeningHybride else t.statuten.contains .hybride
  | .digitaal => t.statuten.contains .digitaal && (!n.digitaleBeurskring || (!overJaarrekening && t.omstandigheden.any (·.telt)))

/-- Art. 2:117a lid 1 en 5, 2:117aa lid 2, 3 en 7 en 2:227a lid 1, 5 en 6: de vergadering mag in deze vorm, volgens de statuten of omdat het bestuur in een noodgeval digitaal laat vergaderen. -/
@[artikel "2:117a" 1, artikel "2:117a" 5, artikel "2:117aa" 2, artikel "2:117aa" 7, artikel "2:227a" 1, artikel "2:227a" 5, artikel "2:227a" 6]
def Toegangsregeling.toegestaan (t : Toegangsregeling) (n : Notering) (overJaarrekening : Bool) (v : Toegangsvorm) : Bool :=
  t.volgensStatuten n overJaarrekening v || (v == .digitaal && t.nood.any (·.geldt))

/-- Art. 2:117a, 2:117aa en 2:227a: de toegang op afstand is in orde: de vergadering mag in deze vorm en het middel voldoet. Of hij ook aan de gestelde voorwaarden voldoet, staat in `art2_117a_kanMeedoen` en `art2_227a_kanMeedoen`. Dit geldt ook in een noodgeval (art. 2:117a lid 5, 2:117aa lid 7 en 2:227a lid 5, slot). -/
@[artikel "2:117a" 1, artikel "2:117a" 2, artikel "2:117a" 4, artikel "2:117a" 5, artikel "2:117aa" 2, artikel "2:117aa" 4, artikel "2:117aa" 6, artikel "2:117aa" 7, artikel "2:227a" 2, artikel "2:227a" 4,
  artikel "2:227a" 5, artikel "2:227a" 6]
def Toegangsregeling.opAfstand (t : Toegangsregeling) (n : Notering) (overJaarrekening : Bool) (v : Toegangsvorm) (m : Vergadermiddel) (metStemrecht : Bool) : Bool :=
  v.elektronisch && t.toegestaan n overJaarrekening v && m.voldoet metStemrecht

/-- **Een beursvennootschap stelt haar jaarrekening alleen in een noodgeval volledig digitaal vast**, wat de statuten ook zeggen; een andere nv of bv kan het zo in haar statuten zetten. -/
theorem art2_117aa_jaarrekening (t : Toegangsregeling) (n : Notering) (h : n.digitaleBeurskring = true) :
    (t.toegestaan n true .digitaal = true ↔ t.nood.any (·.geldt) = true) ∧ ({ statuten := [.digitaal] } : Toegangsregeling).toegestaan .geen true .digitaal = true := by
  refine ⟨?_, by decide⟩
  simp [Toegangsregeling.toegestaan, Toegangsregeling.volgensStatuten, h]

/-- **Zonder regel in de statuten vergadert een nv of bv in een zaal**, tenzij er nood is. Een handelsplatform dat geen gereglementeerde markt is, telt niet als beurs; een beurs in New York wel. -/
theorem art2_117a_zonderStatuten (n : Notering) (j : Bool) (v : Toegangsvorm) : (({} : Toegangsregeling).toegestaan n j v = true ↔ v = .fysiek) ∧
    Notering.multilateraleHandelsfaciliteit.digitaleBeurskring = false ∧ Notering.vergelijkbaarBuitenEU.digitaleBeurskring = true ∧ Notering.vergelijkbaarBuitenEU.beurs = false := by
  cases n <;> cases j <;> cases v <;> decide

/-- **Een beursfonds vergadert alleen digitaal onder omstandigheden die vooraf vaststaan.** Zijn die niet in de statuten zelf opgenomen, dan stonden zij in de oproeping voor de statutenwijziging. Ook dan kan de
vergadering over de jaarrekening niet alleen digitaal, en mag zij pas hybride als de statuten dat voor haar zeggen. -/
theorem art2_117aa_omstandigheden : let b := Notering.gereglementeerdeMarkt; let t : Toegangsregeling := { statuten := [.hybride, .digitaal], omstandigheden := [{}] }
    let o (x : Digitaalomstandigheid) : Toegangsregeling := { t with omstandigheden := [x] }
    t.toegestaan b false .digitaal = true ∧ t.toegestaan b false .hybride = true ∧ t.toegestaan b true .digitaal = false ∧ t.toegestaan b true .hybride = false ∧ ({ t with jaarrekeningHybride := true } : Toegangsregeling).toegestaan b true .hybride = true ∧
    ({ t with omstandigheden := [] } : Toegangsregeling).toegestaan b false .digitaal = false ∧ ({ t with omstandigheden := [] } : Toegangsregeling).toegestaan .geen false .digitaal = true ∧
    (o { doetZichVoor := false }).toegestaan b false .digitaal = false ∧ (o { inStatutenZelf := false }).toegestaan b false .digitaal = false ∧ (o { inStatutenZelf := false, inOproepingStatutenwijziging := true }).toegestaan b false .digitaal = true ∧
    ({ t with statuten := [.hybride] } : Toegangsregeling).toegestaan b false .digitaal = false ∧ ({ statuten := [.digitaal], jaarrekeningHybride := true } : Toegangsregeling).toegestaan .geen true .hybride = false := by decide

/-- **Wie op afstand komt, moet kunnen stemmen en meepraten, ook in een noodgeval.** Voor een certificaathouder hoeft de stemknop niet. -/
theorem art2_117a_opAfstand : let nood : Toegangsregeling := { nood := some { uitzonderlijk := true, continuiteitInGevaar := true, inOproeping := true } }; let s : Toegangsregeling := { statuten := [.hybride] }
    nood.opAfstand .gereglementeerdeMarkt true .digitaal {} true = true ∧ nood.opAfstand .geen false .digitaal { beraadslaagt := false } true = false ∧ nood.opAfstand .geen false .hybride {} true = false ∧
    s.opAfstand .geen false .hybride {} true = true ∧ s.opAfstand .geen false .hybride { stemt := false } true = false ∧ s.opAfstand .geen false .hybride { stemt := false } false = true ∧ s.opAfstand .geen false .fysiek {} true = false ∧
    s.opAfstand .geen false .digitaal {} true = false := by decide

/-- Art. 2:53a lid 3 met 2:227a lid 1 tot en met 3: bij een coöperatie of onderlinge beslissen de statuten, zoals bij een bv. Een noodbesluit van het bestuur (art. 2:227a lid 5) noemt art. 2:53a niet, en lid 6
over de beurs ook niet. -/
@[artikel "2:53a" 3, artikel "2:227a" 1]
def art2_53a_lid3_toegestaan (statuten : List Toegangsvorm) (v : Toegangsvorm) : Bool := ({ statuten } : Toegangsregeling).volgensStatuten .geen false v

/-- **Een coöperatie vergadert alleen digitaal als haar statuten dat toelaten; een bv kan het ook bij nood.** Dat een noodgeval bij de coöperatie niets verandert, volgt uit art. 2:53a lid 3, dat art. 2:227a lid 5 niet noemt; haar regel heeft er daarom geen invoer voor. -/
theorem art2_53a_lid3_geenNood (b : Noodvergadering) (h : b.geldt = true) (j : Bool) : art2_53a_lid3_toegestaan [] .digitaal = false ∧ art2_53a_lid3_toegestaan [.digitaal] .digitaal = true ∧
    ({ nood := some b } : Toegangsregeling).toegestaan .geen j .digitaal = true := by
  refine ⟨by decide, by decide, ?_⟩
  simp [Toegangsregeling.toegestaan, h]

end Wetgeving.BurgerlijkWetboek
