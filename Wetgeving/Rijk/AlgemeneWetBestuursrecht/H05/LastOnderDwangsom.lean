import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Geldschulden
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Bestuursdwang

/-!
# Awb, afdeling 5.3.2 (art. 5:31d–5:39): betaling, invordering en verjaring van dwangsommen

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

De last zelf, het bedrag en het maximum (art. 5:31d–5:32b) staan in `Herstelsancties.lean`. Art. 5:36 is vervallen.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-- Art. 5:32 lid 1 en 2: het bestuursorgaan kan voor een dwangsom kiezen. Dat kan niet als het beschermde belang zich
daartegen verzet, bijvoorbeeld omdat betalen dan een alternatief voor naleven zou zijn. -/
@[artikel "5:32" 1, artikel "5:32" 2]
def art5_32_magDwangsomKiezen (bevoegdTotBestuursdwang belangVerzetZich : Bool) : Bool :=
  art5_32_bevoegd bevoegdTotBestuursdwang .dwangsom && !belangVerzetZich

/-- Art. 5:33: de laatste dag om een verbeurde dwangsom te betalen: zes weken na de dag waarop zij van rechtswege is
verbeurd. Er is geen beschikking voor nodig, anders dan bij art. 4:87. -/
@[artikel "5:33"]
def art5_33_laatsteBetaaldag (verbeurd : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verbeurd (.weken 6)

/-- Wat het bestuursorgaan op verzoek van de overtreder kan doen (art. 5:34 lid 1). -/
@[artikel "5:34"]
inductive Art5_34_Beslissing where
  | opheffen | looptijdOpschorten | dwangsomVerminderen
  deriving DecidableEq, Repr

/-- Art. 5:34: het bestuursorgaan dat de last oplegde, kan zo beslissen. `onmogelijk`: blijvende of tijdelijke, gehele
of gedeeltelijke onmogelijkheid om te voldoen (lid 1). `verbeurd`: er is al een dwangsom verbeurd; lid 2 laat dan niet
toe de last na een jaar op te heffen. -/
@[artikel "5:34" 1, artikel "5:34" 2]
def art5_34_toegestaan (verzoekOvertreder onmogelijk verbeurd : Bool) (vanKrachtSinds nu : Dag) :
    Art5_34_Beslissing → Bool
  | .opheffen => verzoekOvertreder && (onmogelijk || (decide (jarenLater vanKrachtSinds 1 ≤ nu) && !verbeurd))
  | .looptijdOpschorten | .dwangsomVerminderen => verzoekOvertreder && onmogelijk

/-- Waardoor de verjaring van een verbeurde dwangsom langer duurt (art. 5:35 lid 2 en 5:37a lid 2–4). -/
@[artikel "5:35" 2, artikel "5:37a"]
inductive Art5_35_Verlenging where
  /-- Art. 5:35 lid 2: een rechtsmiddel tegen de last staat open of loopt; de dag waarop onherroepelijk is beslist. -/
  | rechtsmiddelTegenLast (onherroepelijk : Option Dag)
  /-- Art. 5:37a lid 2: een verzoek om invordering loopt; de dag waarop daarop onherroepelijk is beslist. -/
  | verzoekLoopt (onherroepelijk : Option Dag)
  /-- Art. 5:37a lid 3: een rechtsmiddel tegen de afwijzing van het verzoek, of tegen het uitblijven van een beslissing,
  staat open of loopt. De verlenging duurt tot de termijn ongebruikt is verstreken (a), onherroepelijk is beslist (b) of
  alsnog een invorderingsbeschikking is gegeven (c). -/
  | rechtsmiddelTegenAfwijzing (einde : Option Dag)
  /-- Art. 5:37a lid 4: de invorderingsbeschikking is geschorst; het aantal dagen van de schorsing. -/
  | schorsing (dagen : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:35 lid 2 en 5:37a lid 2–4: de nieuwe laatste dag van een termijn die zonder verlenging op `einde` afloopt.
`none`: de verjaring is nog niet uit te rekenen, omdat de procedure nog loopt. -/
@[artikel "5:35" 2, artikel "5:37a" 2, artikel "5:37a" 3, artikel "5:37a" 4]
def Art5_35_Verlenging.pasToe (einde : Dag) : Art5_35_Verlenging → Option Dag
  | .rechtsmiddelTegenLast d | .verzoekLoopt d | .rechtsmiddelTegenAfwijzing d => d.map (max einde)
  | .schorsing n => some (einde + n)

/-- Art. 5:35 en 5:37a: de laatste dag waarop een verbeurde dwangsom nog kan worden ingevorderd. De termijn is een jaar
na de dag van verbeurte, in plaats van de vijf jaar van art. 4:104. Een invorderingsbeschikking binnen de termijn stuit
haar (art. 5:37a lid 1); de nieuwe termijn is even lang als de oorspronkelijke (art. 4:110 lid 2), dus weer een jaar.
`verlenging` is wat op de laatste dag van de (nieuwe) termijn aan de orde is. -/
@[artikel "5:35" 1, artikel "5:35" 2, artikel "5:37a" 1]
def art5_35_laatsteDag (verbeurd : Dag) (invorderingsbeschikking : Option Dag)
    (verlenging : Option Art5_35_Verlenging) :
    Option Dag :=
  let eerste := jarenLater verbeurd 1
  let einde := match invorderingsbeschikking with
    | some d => if d ≤ eerste then jarenLater d 1 else eerste
    | none => eerste
  match verlenging with
  | none => some einde
  | some v => v.pasToe einde

/-- Verbeurd op 1 maart 2024 en een invorderingsbeschikking op 1 februari 2025: de vordering verjaart na 1 februari
2026. -/
example : (art5_35_laatsteDag (Datum.nr ⟨2024, 3, 1⟩) (some (Datum.nr ⟨2025, 2, 1⟩)) none).map Kalender.datumVan =
    some ⟨2026, 2, 1⟩ := by set_option maxRecDepth 8000 in decide

/-- Een verlenging maakt de termijn nooit korter. -/
theorem art5_35_lid2_nietKorter (e d : Dag) (v : Art5_35_Verlenging) (h : v.pasToe e = some d) : e ≤ d := by
  cases v with
  | schorsing n => simp only [Art5_35_Verlenging.pasToe, Option.some.injEq] at h; exact h ▸ Nat.le_add_right _ _
  | rechtsmiddelTegenLast o | verzoekLoopt o | rechtsmiddelTegenAfwijzing o =>
    cases o with
    | none => simp [Art5_35_Verlenging.pasToe] at h
    | some x =>
      simp only [Art5_35_Verlenging.pasToe, Option.map_some, Option.some.injEq] at h
      exact h ▸ Nat.le_max_left _ _

/-- Art. 5:37 lid 1 en 2: het bestuursorgaan moet een beschikking over de invordering geven: voordat het aanmaant, of
als een belanghebbende erom vraagt. De beslistermijn van lid 3 staat in `art5_31a_uitersteDag`. -/
@[artikel "5:37" 1, artikel "5:37" 2]
def art5_37_beschikkingNodig (wilAanmanen verzoekBelanghebbende : Bool) : Bool := wilAanmanen || verzoekBelanghebbende

/-- Art. 5:37 lid 1: aanmanen kan pas na de invorderingsbeschikking. -/
@[artikel "5:37" 1]
def art5_37_lid1_magAanmanen (beschikking : Option Dag) (nu : Dag) : Bool := beschikking.any (· ≤ nu)

/-- Art. 5:38: het lot van de invorderingsbeschikking na intrekking of wijziging van de last. -/
@[artikel "5:38"]
inductive Art5_38_Gevolg where
  | blijft
  /-- Lid 1: vervallen. -/
  | vervalt
  /-- Lid 1 en 2: vervallen, en vervangen door een beschikking volgens de gewijzigde last. -/
  | vervangen
  deriving DecidableEq, Repr

@[artikel "5:38" 1, artikel "5:38" 2]
def art5_38_gevolg (kanNietInStandBlijven nieuweBeschikking : Bool) : Art5_38_Gevolg :=
  if !kanNietInStandBlijven then .blijft else if nieuweBeschikking then .vervangen else .vervalt

/-- Art. 5:39 lid 1, 2 en 4: de invorderingsbeschikking loopt mee in de procedure over de last, als zij wordt betwist.
-/
@[artikel "5:39" 1, artikel "5:39" 2, artikel "5:39" 4]
def art5_39_lot : Procedure → Bool → Bool → Meelot := medeBetrekking

/-- Art. 5:39 lid 3: in beroep legt de belanghebbende zo mogelijk een afschrift over. -/
@[artikel "5:39" 3]
def art5_39_lid3_afschriftInOrde : Procedure → Bool → Bool → Bool := medeBetrekking_afschriftInOrde

end Wetgeving.Awb
