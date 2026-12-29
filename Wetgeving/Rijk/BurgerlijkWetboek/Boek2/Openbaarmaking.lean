import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.ConsolidatieEnMicro

/-!
# Burgerlijk Wetboek Boek 2: openbaarmaking van de jaarrekening

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:394 lid 1 en 4: de talen die voor openbaarmaking in aanmerking komen. -/
@[artikel "2:394" 1, artikel "2:394" 4]
inductive PublicatietaalJaarrekening where
  | nederlands | frans | duits | engels | anders
  deriving DecidableEq, Repr

/-- Art. 2:394 lid 1 en 3: de jaarrekening wordt binnen acht dagen na vaststelling
openbaar gemaakt, en uiterlijk twaalf maanden na het einde van het boekjaar. -/
@[artikel "2:394" 1, artikel "2:394" 3]
def art2_394_uiterlijk (eindeBoekjaar : Dag) (vastgesteld : Option Dag) : Dag :=
  let jaargrens := Kalender.maandenLater eindeBoekjaar 12
  vastgesteld.elim jaargrens fun d =>
    min jaargrens ((AlgemeneTermijnenwet.einddag d (.dagen 8)).getD (d + 8))

/-- Art. 2:394 lid 1, 3 en 8: een volledig opgemaakte Nederlandse jaarrekening
heeft voorrang, anders mag Frans, Duits of Engels. Bij deponering wordt de
vaststellingsdag vermeld. Voor de gereglementeerde markt kan verzending aan de
AFM volgens art. 5:25o Wft aan lid 1 voldoen. -/
@[artikel "2:394" 1, artikel "2:394" 3, artikel "2:394" 8]
def art2_394_openbaarGemaakt (eindeBoekjaar vaststelling : Dag) (openbaarmakingsdag : Option Dag)
    (nederlandseJaarrekeningGemaakt dagVermeld handelsregisterVormGeldig : Bool)
    (taal : PublicatietaalJaarrekening) (gereglementeerdeMarkt geldigAanAfm : Bool) : Bool :=
  let tijdig := openbaarmakingsdag.any fun d =>
    decide (vaststelling ≤ d ∧ d ≤ art2_394_uiterlijk eindeBoekjaar (some vaststelling))
  let taalGeldig := taal == .nederlands || (!nederlandseJaarrekeningGemaakt &&
    ([PublicatietaalJaarrekening.frans, .duits, .engels]).contains taal)
  tijdig && ((taalGeldig && dagVermeld && handelsregisterVormGeldig) || (gereglementeerdeMarkt && geldigAanAfm))

vereist Handelsregisterwet2007 art "19a" voor art2_394_openbaarGemaakt omdat
  "art. 2:394 lid 1: geldige wijze van elektronische deponering"
vereist WetOpHetFinancieelToezicht art "5:25o" voor art2_394_openbaarGemaakt omdat
  "art. 2:394 lid 8: openbaarmaking via de AFM"

/-- Art. 2:394 lid 2 en 8 onder b: twee maanden na afloop van de opmaaktermijn
moet de opgemaakte maar nog niet geldig vastgestelde rekening onverwijld worden
gepubliceerd als nog niet vastgesteld. Voor een beursvennootschap kan de
voorgeschreven mededeling aan de AFM volstaan. -/
@[artikel "2:394" 2, artikel "2:394" 8]
def art2_394_nietVastgesteld (opmaaktermijnEindigde vandaag : Dag) (geldigVastgesteld gepubliceerdOnverwijld
    vermeldNogNietVastgesteld gereglementeerdeMarkt gemeldAanAfm : Bool) : Bool :=
  let grens := (AlgemeneTermijnenwet.einddag opmaaktermijnEindigde (.maanden 2)).getD
    (Kalender.maandenLater opmaaktermijnEindigde 2)
  decide (vandaag ≤ grens) || geldigVastgesteld ||
    (gepubliceerdOnverwijld && vermeldNogNietVastgesteld) || (gereglementeerdeMarkt && gemeldAanAfm)

/-- Art. 2:394 lid 2, tweede zin: na gerechtelijke vernietiging moeten de bevelen
over de jaarrekening met vermelding van de uitspraak binnen twee maanden naar het register. -/
@[artikel "2:394" 2]
def art2_394_bevelenTijdig (uitspraak : Dag) (gedeponeerd : Option Dag) (uitspraakVermeld : Bool) : Bool :=
  uitspraakVermeld && gedeponeerd.any (fun d => decide (uitspraak ≤ d) &&
    (AlgemeneTermijnenwet.einddag uitspraak (.maanden 2)).all (d ≤ ·))

/-- Art. 2:394 lid 4 en lid 8 onder c: overige gegevens en bestuursverslag worden
in beginsel gelijktijdig openbaar. Voor andere stukken dan accountantsverklaring
en stemrechtloze aandelen kan inzage met afschrift tegen kostprijs volstaan,
met opgave aan het register. Bij gereglementeerde markt geldt ook de AFM-route. -/
@[artikel "2:394" 4, artikel "2:394" 8]
def art2_394_nevenstukken (gegeven : Option OverigGegeven)
    (tegelijkGepubliceerd inzageAfschriftTegenKostprijs ingeschreven
      gereglementeerdeMarkt geldigAanAfm : Bool) : Bool :=
  tegelijkGepubliceerd || (gereglementeerdeMarkt && geldigAanAfm) ||
    (gegeven != some .accountantsverklaring && gegeven != some .stemrechtlozeAandelen &&
      inzageAfschriftTegenKostprijs && ingeschreven)

/-- Art. 2:394 lid 5–7: de rechtspersoon deponeert een verleende ontheffing.
De deponeringsbescheiden worden zeven jaar bewaard en gegevens mogen onder
dezelfde voorwaarden van overdracht als in art. 2:10 lid 4 overgebracht worden,
met uitzondering van de bijzondere regel voor de papieren bestuursadministratie.
Belanghebbenden mogen nakoming van lid 1–5 vorderen. -/
@[artikel "2:394" 5, artikel "2:394" 6, artikel "2:394" 7]
def art2_394_registerplicht (ontheffing ontheffingGedeponeerd gewoneOpenbaarmaking
    belanghebbende : Bool) : Bool × Option Nat × Bool :=
  let nageleefd := if ontheffing then ontheffingGedeponeerd else gewoneOpenbaarmaking
  (nageleefd, art2_10_bewaarjaren .bestuurRechtspersoon, belanghebbende && !nageleefd)

/-- Aan de openbare stukken zijn een registertermijn en bewaarplicht verbonden.
Ook met voor het laatst vastgestelde microcijfers moet de verkorte balans
uit art. 2:395a binnen twaalf maanden gedeponeerd zijn. -/
theorem art2_394_jaargrens (d : Dag) :
    art2_394_uiterlijk d none = Kalender.maandenLater d 12 ∧
    art2_394_registerplicht true false true true = (false, some 7, true) ∧
    art2_394_nevenstukken (some .accountantsverklaring) false true true false false = false ∧
    art2_394_nevenstukken (some .winstbestemming) false true true false false = true ∧
    art2_395a_verkorteBalans false [⟨1, 1, 1⟩] [.balans, .winstEnVerliesrekening] = [.balans] := by
  simp [art2_394_uiterlijk, art2_394_registerplicht, art2_10_bewaarjaren]
  decide

/-- Deponering van een Engelse rekening voldoet alleen bij ontbreken van de
Nederlandse rekening. Een niet-vastgestelde rekening kan na het verstrijken
van de opmaaktermijn alleen met de wettelijke vermelding worden gepubliceerd.
Bij gerechtelijke vernietiging moeten ook de bevelen worden gedeponeerd. -/
theorem art2_394_taalEnVaststelling :
    let b := Datum.nr ⟨2025, 12, 31⟩
    let v := Datum.nr ⟨2026, 6, 30⟩
    let inmiddels := Datum.nr ⟨2026, 9, 1⟩
    art2_394_openbaarGemaakt b v (some v) true true true .engels false false = false ∧
    art2_394_openbaarGemaakt b v (some v) false true true .engels false false = true ∧
    art2_394_nietVastgesteld v inmiddels false true false false false = false ∧
    art2_394_nietVastgesteld v inmiddels false true true false false = true ∧
    art2_394_bevelenTijdig v (some v) false = false ∧ art2_394_bevelenTijdig v (some v) true = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
