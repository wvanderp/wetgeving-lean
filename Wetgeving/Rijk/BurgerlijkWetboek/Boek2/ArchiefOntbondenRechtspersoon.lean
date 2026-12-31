import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingKamer

/-!
# Burgerlijk Wetboek Boek 2: administratie na ontbinding

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:24 lid 1 en 3 met art. 2:19: bewaar gedurende zeven jaar nadat de
rechtspersoon heeft opgehouden te bestaan. De registeropgave volgt binnen acht
dagen na aanvang van de bewaarplicht van de bewaarder. -/
@[artikel "2:24" 1, artikel "2:24" 3]
def art2_24_termijnen (ontbonden : Option Dag) (hadBaten : Bool)
    (vereffeningGeëindigd : Option Dag) (aanvangBewaarplicht : Dag) : Option Dag × Option Dag :=
  let einde := art2_19_eindeRechtspersoon ontbonden hadBaten vereffeningGeëindigd
  (einde.map (fun d => Kalender.jarenLater d 7), AlgemeneTermijnenwet.einddag aanvangBewaarplicht (.dagen 8))

/-- Art. 2:24 lid 1, tweede zin: de aangewezen bewaarder: "bij of krachtens de statuten, dan wel door de algemene vergadering of, als de
rechtspersoon een stichting was, door het bestuur". `besluit`: wie een bewaarder aanwees, en wie dat is. -/
@[artikel "2:24" 1]
def art2_24_aangewezen (vorm : Rechtsvorm) (volgensStatuten : Option Nat) (besluit : Option (Ontbindingsorgaan × Nat)) : Option Nat :=
  let bevoegd := if vorm == .stichting then Ontbindingsorgaan.bestuur else .algemeneVergadering
  volgensStatuten.or ((besluit.filter (·.1 == bevoegd)).map (·.2))

/-- Art. 2:24 lid 1 en 2: bij gebreke van een aangewezen bewaarder (`art2_24_aangewezen`)
kan de laatste vereffenaar bewaren. Is hij "niet bereid", dan benoemt op verzoek
van een belanghebbende de kantonrechter van de woonplaats een bewaarder. -/
@[artikel "2:24" 1, artikel "2:24" 2]
def art2_24_bewaarder (aangewezen laatsteVereffenaarBereid : Option Nat)
    (verzoekBelanghebbende bevoegdeKantonrechter : Bool) (doorRechterAangewezen : Option Nat) : Option Nat :=
  aangewezen.or (laatsteVereffenaarBereid.or
    (if verzoekBelanghebbende && bevoegdeKantonrechter then doorRechterAangewezen else none))

/-- Art. 2:24 lid 2: de keuze van de kantonrechter past bij de wet: hij neemt "zo mogelijk" iemand "uit de kring dergenen die bij de
rechtspersoon waren betrokken". `beschikbareBetrokkenen`: wie van hen bewaarder kan worden. -/
@[artikel "2:24" 2]
def art2_24_lid2_keuze (benoemd : Nat) (beschikbareBetrokkenen : List Nat) : Bool :=
  beschikbareBetrokkenen.isEmpty || beschikbareBetrokkenen.contains benoemd

/-- **Het bestuur van een bv kan geen bewaarder aanwijzen, dat van een stichting wel.** De rechter kiest pas een buitenstaander als niemand
uit de kring kan, en tegen zijn benoeming staat geen rechtsmiddel open. -/
theorem art2_24_aanwijzing : art2_24_aangewezen .beslotenVennootschap none (some (.bestuur, 7)) = none ∧
    art2_24_aangewezen .beslotenVennootschap none (some (.algemeneVergadering, 7)) = some 7 ∧
    art2_24_aangewezen .stichting none (some (.bestuur, 7)) = some 7 ∧
    art2_24_aangewezen .stichting none (some (.algemeneVergadering, 7)) = none ∧
    art2_24_aangewezen .beslotenVennootschap (some 4) none = some 4 ∧
    art2_24_lid2_keuze 9 [] = true ∧ art2_24_lid2_keuze 9 [4, 5] = false ∧ art2_24_lid2_keuze 5 [4, 5] = true ∧
    BeslissingRondVereffening.benoemingBewaarder.zonderRechtsmiddel = true := by decide

/-- Art. 2:24 lid 4: de bevoegde kantonrechter kan op verzoek inzage machtigen
aan belanghebbenden bij een stichting, aan schuldeisers bij verzuim onder art.
2:19b lid 1 en aan voormalige gerechtigden of hun opvolgers met een redelijk belang. -/
@[artikel "2:24" 4]
def art2_24_inzageMogelijk (bevoegdeKantonrechter verzocht : Bool) (vorm : Rechtsvorm)
    (belanghebbende schuldeiser deponeringVolgensArt19b voormaligGerechtigdeOfRechtsopvolger redelijkBelang : Bool) : Bool :=
  bevoegdeKantonrechter && verzocht &&
    ((vorm == .stichting && belanghebbende) || (schuldeiser && !deponeringVolgensArt19b) ||
      (voormaligGerechtigdeOfRechtsopvolger && redelijkBelang))

/-- Na het einde van een vereffening lopen de zeven bewaarjaren. De opgave heeft een afzonderlijke termijn van acht dagen. Een benoeming
door de kantonrechter komt pas aan bod als er geen aangewezen bewaarder en geen
bereide laatste vereffenaar is. -/
theorem art2_24_bewaartNaVereffening :
    let ontbonden := Datum.nr ⟨2025, 6, 30⟩
    let einde := Datum.nr ⟨2026, 6, 30⟩
    art2_24_termijnen (some ontbonden) true (some einde) einde =
      (some (Datum.nr ⟨2033, 6, 30⟩), some (Datum.nr ⟨2026, 7, 8⟩)) ∧
    art2_24_bewaarder (some 1) (some 2) true true (some 3) = some 1 ∧
    art2_24_bewaarder none (some 2) true true (some 3) = some 2 ∧
    art2_24_bewaarder none none true false (some 3) = none ∧
    art2_24_bewaarder none none true true (some 3) = some 3 := by decide +kernel

/-- Bij beëindiging zonder baten krijgt een schuldeiser toegang tot de rechter
voor inzage als het bestuur de in art. 2:19b vereiste redenen voor het onbetaald
blijven niet heeft gedeponeerd. -/
theorem art2_24_inzageBijGebrekkigeDeponering :
    let d := Datum.nr ⟨2026, 12, 16⟩
    let besluit := OntbindingsgrondRechtspersoon.besluit .algemeneVergadering none {}
    let stukken := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten]
    let deponering extra := (art2_19b_nageleefd .beslotenVennootschap {} besluit d
      false true false true [] (stukken ++ extra) (some d) true).1
    art2_24_inzageMogelijk true true .beslotenVennootschap true true (deponering []) false false = true ∧
    art2_24_inzageMogelijk true true .beslotenVennootschap true true
      (deponering [.redenenOnbetaaldeSchuldeisers]) false false = false := by decide +kernel

/-- **Een oud-aandeelhouder krijgt inzage als hij een redelijk belang aantoont, en anders niet.** Bij een stichting is belanghebbende zijn genoeg. -/
theorem art2_24_inzageOudAandeelhouder :
    art2_24_inzageMogelijk true true .beslotenVennootschap false false true true true = true ∧
    art2_24_inzageMogelijk true true .beslotenVennootschap false false true true false = false ∧
    art2_24_inzageMogelijk true true .beslotenVennootschap true false true false true = false ∧
    art2_24_inzageMogelijk true true .stichting true false true false false = true := by decide

end Wetgeving.BurgerlijkWetboek
