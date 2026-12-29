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

/-- Art. 2:24 lid 1 en 2: bij gebreke van aanwijzing krachtens statuten of door
het bevoegde orgaan kan de laatste vereffenaar bewaren. Anders kan op verzoek
van een belanghebbende de kantonrechter van de woonplaats een bewaarder aanwijzen,
zo mogelijk iemand die bij de rechtspersoon betrokken was. -/
@[artikel "2:24" 1, artikel "2:24" 2]
def art2_24_bewaarder (aangewezen laatsteVereffenaarBereid : Option Nat)
    (verzoekBelanghebbende bevoegdeKantonrechter : Bool) (doorRechterAangewezen : Option Nat) : Option Nat :=
  aangewezen.or (laatsteVereffenaarBereid.or
    (if verzoekBelanghebbende && bevoegdeKantonrechter then doorRechterAangewezen else none))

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
    let besluit := OntbindingsgrondRechtspersoon.besluit true {}
    let stukken := [StukNaOntbinding.balansEnStaatBatenLasten, .redenenGeenBaten]
    let deponering extra := (art2_19b_nageleefd .beslotenVennootschap besluit d
      false true false true [] (stukken ++ extra) (some d) true).1
    art2_24_inzageMogelijk true true .beslotenVennootschap true true (deponering []) false false = true ∧
    art2_24_inzageMogelijk true true .beslotenVennootschap true true
      (deponering [.redenenOnbetaaldeSchuldeisers]) false false = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
