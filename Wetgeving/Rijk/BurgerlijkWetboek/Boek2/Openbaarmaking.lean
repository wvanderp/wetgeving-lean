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

/-- De laatste dag van een termijn van enkele maanden "na afloop van" een boekjaar of andere termijn, met de verlenging van art. 1 van de
Algemene termijnenwet als die dag een zaterdag, zondag of feestdag is. Een termijn van meer dan drie maanden wordt niet verlengd (art. 4 ATW). -/
def uiterlijkNaAfloop (laatsteDag : Dag) (maanden : Nat) : Dag :=
  let nominaal := maandenNaAfloop laatsteDag maanden
  if AlgemeneTermijnenwet.art4_uitgesloten (.maanden maanden) .overig then nominaal
  else AlgemeneTermijnenwet.art1_2_einddag AlgemeneTermijnenwet.teltMee (nominaal - laatsteDag) (laatsteDag + 1) nominaal

/-- Art. 2:394 lid 1: de laatste dag van de termijn van "acht dagen na de vaststelling", los van de grens van lid 3. -/
@[artikel "2:394" 1]
def art2_394_lid1_uiterlijk (vastgesteld : Dag) : Dag :=
  (AlgemeneTermijnenwet.einddag vastgesteld (.dagen 8)).getD (vastgesteld + 8)

/-- Art. 2:394 lid 1 en 3: de jaarrekening wordt binnen acht dagen na vaststelling
openbaar gemaakt, en "Uiterlijk twaalf maanden na afloop van het boekjaar". -/
@[artikel "2:394" 1, artikel "2:394" 3]
def art2_394_uiterlijk (eindeBoekjaar : Dag) (vastgesteld : Option Dag) : Dag :=
  let jaargrens := maandenNaAfloop eindeBoekjaar 12
  vastgesteld.elim jaargrens fun d => min jaargrens (art2_394_lid1_uiterlijk d)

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
  decide (vandaag ≤ uiterlijkNaAfloop opmaaktermijnEindigde 2) || geldigVastgesteld ||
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
    art2_394_uiterlijk d none = maandenNaAfloop d 12 ∧
    art2_394_registerplicht true false true true = (false, some 7, true) ∧
    art2_394_nevenstukken (some .accountantsverklaring) false true true false false = false ∧
    art2_394_nevenstukken (some .winstbestemming) false true true false false = true ∧
    art2_395a_verkorteBalans false [⟨1, 1, 1⟩] [.balans, .winstEnVerliesrekening] = [.balans] := by
  simp [art2_394_uiterlijk, art2_394_registerplicht, art2_10_bewaarjaren]
  decide

/-- **De termijnen van art. 2:394 lopen door tot het maandeinde.** Eindigt het boekjaar op 28 februari 2027, dan is 29 februari 2028 de
laatste dag. Moest de jaarrekening op 30 juni 2026 klaar zijn, dan mag zij tot en met maandag 31 augustus 2026 onvastgesteld blijven. -/
theorem art2_394_maandeinde :
    art2_394_uiterlijk (Datum.nr ⟨2027, 2, 28⟩) none = Datum.nr ⟨2028, 2, 29⟩ ∧
    art2_394_nietVastgesteld (Datum.nr ⟨2026, 6, 30⟩) (Datum.nr ⟨2026, 8, 31⟩) false false false false false = true ∧
    art2_394_nietVastgesteld (Datum.nr ⟨2026, 6, 30⟩) (Datum.nr ⟨2026, 9, 1⟩) false false false false false = false := by decide +kernel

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

/-- **Openbaar maken kan tot en met de achtste dag, maar niet voor de vaststelling.** Een mededeling aan de AFM helpt alleen een vennootschap op een
gereglementeerde markt, en zo'n vennootschap heeft er zonder die mededeling niets aan. -/
theorem art2_394_dagen : let e := Datum.nr ⟨2025, 12, 31⟩; let v := Datum.nr ⟨2026, 6, 1⟩
    let u (op : Option Dag) := art2_394_openbaarGemaakt e v op true true true .nederlands false false
    u (some v) = true ∧ u (some (v + 8)) = true ∧ u (some (v + 9)) = false ∧ u (some (v - 1)) = false ∧ u none = false ∧
    art2_394_openbaarGemaakt e v (some v) true false true .nederlands true false = false ∧
    art2_394_openbaarGemaakt e v (some v) true false true .nederlands false true = false ∧
    art2_394_openbaarGemaakt e v (some v) true false true .nederlands true true = true := by decide +kernel

/-- **Alleen een belanghebbende kan nakoming vorderen, en alleen als er iets niet is nagekomen** (art. 2:394 lid 7). -/
theorem art2_394_lid7_wie : (art2_394_registerplicht false false false true).2.2 = true ∧ (art2_394_registerplicht false false false false).2.2 = false ∧
    (art2_394_registerplicht false false true true).2.2 = false := by decide

end Wetgeving.BurgerlijkWetboek
