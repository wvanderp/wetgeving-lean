import Wetgeving.Rijk.Gemeentewet.H14.Controle
import Wetgeving.Rijk.Waterschapswet.H10.AlgemeenBestuur
import Wetgeving.Rijk.Waterschapswet.H14.Jaarrekening

/-!
# Waterschapswet, hoofdstuk XV: de administratie en de controle (art. 108–109c)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Art. 108 lid 1 en 2: de financiële verordening is volledig: uitgangspunten met waarborgen, waardering en afschrijving (a), grondslagen voor prijzen en tarieven van rechten (b) en de financieringsfunctie (c). -/
@[artikel "108" 1, artikel "108" 2]
def financieleVerordeningVolledig (uitgangspuntenEnWaarborgen waarderingEnAfschrijving grondslagenTarieven financieringsfunctie : Bool) : Bool := uitgangspuntenEnWaarborgen && waarderingEnAfschrijving && grondslagenTarieven && financieringsfunctie

/-- Art. 109 lid 3: is de accountantsverklaring op alle drie de punten goedkeurend? Specifieke uitkeringen, die een gemeente wel heeft, tellen hier niet mee. -/
@[artikel "109" 3]
def verklaringGoedkeurend (v : Gemeentewet.Accountantsverklaring) : Bool := v.getrouwBeeld && v.volgensRegels && v.jaarverslagVerenigbaar

/-- Art. 109 lid 1, 2, 4 en 5: is de controle in orde? Volgens een verordening, door een aangewezen bevoegde accountant, met bevindingen over de inrichting, aan het algemeen bestuur en een afschrift aan het dagelijks bestuur. Een tabel van fouten is niet verplicht. -/
@[artikel "109" 1, artikel "109" 2, artikel "109" 4, artikel "109" 5]
def controleInOrde (c : Gemeentewet.Accountantscontrole) : Bool := c.verordening && c.aangewezenDoorRaad && c.bevoegdAccountant && c.bevindingenInrichting && c.naarRaadEnCollege

vereist BurgerlijkWetboek art "2:393" lid 1 voor controleInOrde omdat "wie de jaarrekening mag controleren"

/-- Art. 109 lid 6: nadere regels over reikwijdte en verslaglegging kunnen alleen bij algemene maatregel van bestuur, niet krachtens. -/
@[artikel "109" 6]
def art109_lid6_nadereRegels (bijAmvb _krachtensAmvb : Bool) : Bool := bijAmvb

/-- **De accountant van een waterschap kijkt niet naar specifieke uitkeringen van het Rijk**: een verklaring die een gemeente te weinig zou zijn, is hier goed. Elke andere eis telt. -/
theorem controle_naastGemeentewet (g s r j v a b i t n : Bool) : verklaringGoedkeurend ⟨g, s, r, j⟩ = (g && r && j) ∧ (Gemeentewet.Accountantsverklaring.mk true false true true).goedkeurend = false ∧ verklaringGoedkeurend ⟨true, false, true, true⟩ = true ∧
    controleInOrde ⟨v, a, b, i, t, n⟩ = (v && a && b && i && n) ∧ financieleVerordeningVolledig v a b i = (v && a && b && i) ∧ art109_lid6_nadereRegels v a = v := by
  refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
  decide

/-- Art. 109a lid 1 en 2: onderzoekt het dagelijks bestuur periodiek zijn doelmatigheid en doeltreffendheid, met schriftelijk verslag aan het algemeen bestuur? Een verordening daarover kan, maar hoeft niet, en de rekenkamer hoort niets. -/
@[artikel "109a" 1, artikel "109a" 2]
def art109a_voldaan (periodiekOnderzoek schriftelijkVerslag _verordening : Bool) : Bool := periodiekOnderzoek && schriftelijkVerslag

/-- Art. 109b: de laatste dag waarop de verordeningen van art. 108, 109 en 109a naar gedeputeerde staten gaan: twee weken na de vaststelling. -/
@[artikel "109b"]
def art109b_uiterlijk (artikel : String) (vaststelling : Dag) : Option Dag := if ["108", "109", "109a"].contains artikel then AlgemeneTermijnenwet.einddag vaststelling (.weken 2) else none

/-- Art. 109c: gedeputeerde staten kunnen "te allen tijde" het beheer en de inrichting van de financiële organisatie onderzoeken; een aanleiding is niet nodig. -/
@[artikel "109c"]
def art109c_magOnderzoeken (_aanleiding : Bool) : Bool := true

/-- De provincie ziet elke verordening over geld binnen twee weken en kan altijd komen kijken. De verordening over beleid en controle kan alleen het algemeen bestuur vaststellen (art. 83 lid 2 onder c en e). -/
theorem controle_provincie (p s v a : Bool) : let d := Datum.nr ⟨2026, 11, 2⟩
    ["108", "109", "109a", "81"].map (art109b_uiterlijk · d) = [some (d + 14), some (d + 14), some (d + 14), none] ∧ art109a_voldaan p s v = (p && s) ∧ art109c_magOnderzoeken a = true ∧ BevoegdheidAB.financieleRegels.overdraagbaar false = false := by
  refine ⟨by decide +kernel, rfl, rfl, by decide⟩

end Wetgeving.Waterschapswet
