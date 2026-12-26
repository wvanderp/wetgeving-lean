import Wetgeving.Rijk.Gemeentewet.H14.Controle
import Wetgeving.Rijk.Provinciewet.H09.Staten
import Wetgeving.Rijk.Provinciewet.H11a.Rekenkameronderzoek

/-!
# Provinciewet, hoofdstuk XIV: de administratie en de controle (art. 216–219)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 216 lid 1 en 2: de financiële verordening is volledig: uitgangspunten met waarborgen, waardering en afschrijving (a), grondslagen voor prijzen en tarieven van rechten (b) en de financieringsfunctie (c). -/
@[artikel "216" 1, artikel "216" 2]
def financieleVerordeningVolledig (uitgangspuntenEnWaarborgen waarderingEnAfschrijving grondslagenTarieven financieringsfunctie : Bool) : Bool :=
  uitgangspuntenEnWaarborgen && waarderingEnAfschrijving && grondslagenTarieven && financieringsfunctie

/-- Art. 217 lid 3: de accountantsverklaring is op alle vier de punten goedkeurend. -/
@[artikel "217" 3]
def verklaringGoedkeurend (v : Gemeentewet.Accountantsverklaring) : Bool := v.jaarverslagVerenigbaar && v.volgensRegels && v.specifiekeUitkeringenRechtmatig && v.getrouwBeeld

vereist FinancieleVerhoudingswet art "17" voor verklaringGoedkeurend omdat "specifieke uitkeringen"

/-- Art. 217 lid 1, 2, 4, 5 en 7: de controle is in orde: volgens een verordening, door een aangewezen bevoegde accountant (die in provinciale dienst mag zijn), met een volledig verslag aan provinciale staten en een afschrift aan
gedeputeerde staten. -/
@[artikel "217" 1, artikel "217" 2, artikel "217" 4, artikel "217" 5, artikel "217" 7]
def controleInOrde (c : Gemeentewet.Accountantscontrole) (_inProvincialeDienst : Bool) : Bool :=
  c.verordening && c.aangewezenDoorRaad && c.bevoegdAccountant && c.bevindingenInrichting && c.tabelFouten && c.naarRaadEnCollege

vereist BurgerlijkWetboek art "2:393" lid 1 voor controleInOrde omdat "wie de jaarrekening mag controleren"

/-- Art. 217 lid 6: nadere regels over reikwijdte en verslaglegging kunnen alleen bij algemene maatregel van bestuur, niet krachtens. -/
@[artikel "217" 6]
def art217_lid6_nadereRegels (bijAmvb _krachtensAmvb : Bool) : Bool := bijAmvb

/-- Art. 217 lid 8 en 9: welke artikelen van de Wet toezicht accountantsorganisaties gelden: bij eigen accountants (lid 8), en als de provincie organisatie van openbaar belang is (lid 9). De provincie staat hier op de plaats van de gemeente. -/
@[artikel "217" 8, artikel "217" 9]
def art217_wta (eigenAccountants openbaarBelang : Bool) (a : Gemeentewet.Wta_Adressaat) : List String :=
  let lid8 := match a with
    | .accountant => ["25", "25a", "27"]
    | .gemeente => ["14", "18", "19", "20", "21"]
    | .dagelijkseLeiding => ["15", "16"]
  (if eigenAccountants then lid8 else []) ++ if openbaarBelang && a == .gemeente then ["22", "23", "24"] else []

vereist WetToezichtAccountantsorganisaties art "25" voor art217_wta omdat "de eisen aan de externe accountant"
vereist WetToezichtAccountantsorganisaties art "14" voor art217_wta omdat "de eisen aan de accountantsorganisatie"
vereist WetToezichtAccountantsorganisaties art "15" voor art217_wta omdat "geschiktheid en betrouwbaarheid van de leiding"
vereist WetToezichtAccountantsorganisaties art "22" voor art217_wta omdat "de extra eisen bij een organisatie van openbaar belang"

/-- **Heeft de provincie eigen accountants, dan houdt de rekenkamer toezicht op hun onafhankelijkheid** (art. 185a met art. 217 lid 8). Bij een externe accountant is er niets om toezicht op te houden. -/
theorem art217_rekenkamer (a : Gemeentewet.Wta_Adressaat) : art185a_toezichtOp = ("217", 8) ∧ (art217_wta true false a).isEmpty = false ∧ art217_wta false false a = [] ∧ art217_wta true true .gemeente = ["14", "18", "19", "20", "21", "22", "23", "24"] ∧
    art217_wta false true .gemeente = ["22", "23", "24"] ∧ art217_wta false true .accountant = [] := by cases a <;> decide

/-- Art. 217a lid 1–3: gedeputeerde staten onderzoeken periodiek hun eigen doelmatigheid en doeltreffendheid, volgens een verordening, melden het tijdig aan de rekenkamer en sturen het verslag aan provinciale staten en de rekenkamer. -/
@[artikel "217a" 1, artikel "217a" 2, artikel "217a" 3]
def art217a_voldaan (periodiekOnderzoek verordening rekenkamerTijdigIngelicht verslagAanStaten afschriftAanRekenkamer : Bool) : Bool :=
  periodiekOnderzoek && verordening && rekenkamerTijdigIngelicht && verslagAanStaten && afschriftAanRekenkamer

/-- Art. 218: de laatste dag waarop de verordeningen van art. 216, 217 en 217a naar de minister gaan: twee weken na de vaststelling. -/
@[artikel "218"]
def art218_uiterlijk (artikel : String) (vaststelling : Dag) : Option Dag := if ["216", "217", "217a"].contains artikel then AlgemeneTermijnenwet.einddag vaststelling (.weken 2) else none

/-- Precies deze drie verordeningen kunnen provinciale staten ook niet uit handen geven (art. 152 lid 2 onder e). -/
theorem art218_nietOverdraagbaar : ["216", "217", "217a"].all (fun a => !(Statenbevoegdheid.genoemd a).overdraagbaar false && (art218_uiterlijk a 0).isSome) = true ∧ art218_uiterlijk "145" 0 = none := by decide +kernel

/-- Art. 219: de minister kan "te allen tijde" het beheer en de inrichting van de financiële organisatie onderzoeken; een aanleiding is niet nodig. -/
@[artikel "219"]
def art219_magOnderzoeken (_aanleiding : Bool) : Bool := true

end Wetgeving.Provinciewet
