import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm

/-!
# Burgerlijk Wetboek Boek 1, titel 3: woonplaats (art. 1:10–1:15)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een gemeente of plaats. -/
abbrev Plaats := String

/-- De eigen woonplaats van iemand, los van wie hem vertegenwoordigt. -/
@[artikel "1:10" 1]
structure Woonsituatie where
  woonstede : Option Plaats
  werkelijkVerblijf : Option Plaats := none
  deriving DecidableEq, Repr

/-- Art. 1:10 lid 1: de woonstede, en bij gebreke daarvan het werkelijke verblijf. -/
@[artikel "1:10" 1]
def Woonsituatie.woonplaats (w : Woonsituatie) : Option Plaats := w.woonstede <|> w.werkelijkVerblijf

/-- Art. 1:10 lid 2: een rechtspersoon woont waar zijn zetel is, volgens de wet of volgens zijn statuten of reglementen. -/
@[artikel "1:10" 2]
def art1_10_lid2_woonplaats (zetelVolgensWet zetelVolgensStatuten : Option Plaats) : Option Plaats := zetelVolgensWet <|> zetelVolgensStatuten

/-- **De wet gaat voor de statuten**: een andere zetel in de statuten verandert een wettelijke zetel niet. -/
theorem art1_10_lid2_wetVoor (p : Plaats) (s : Option Plaats) : art1_10_lid2_woonplaats (some p) s = some p ∧ art1_10_lid2_woonplaats none s = s := by
  simp [art1_10_lid2_woonplaats]

/-- Art. 1:11: iemand raakt zijn woonstede kwijt door daden waaruit blijkt dat hij haar opgeeft. Een adreswijziging bij de gemeente geeft een
vermoeden, dat met tegenbewijs valt. -/
@[artikel "1:11" 1, artikel "1:11" 2]
def art1_11_verplaatst (dadenVanPrijsgeven adreswijzigingDoorgegeven tegenbewijs : Bool) : Bool :=
  dadenVanPrijsgeven || (adreswijzigingDoorgegeven && !tegenbewijs)

/-- Van wie iemand de woonplaats volgt. -/
@[artikel "1:12" 1]
inductive Woonafhankelijkheid where
  | zelfstandig
  /-- Een minderjarige onder gezag van één ouder of voogd. -/
  | eenGezag (plaats : Option Plaats)
  /-- Een minderjarige onder gezag van beide ouders; `bijEerste`: hij verblijft feitelijk, of verbleef het laatst, bij de eerste. -/
  | beideOuders (eerste tweede : Option Plaats) (bijEerste : Bool)
  | curatele (curator : Option Plaats)
  deriving DecidableEq, Repr

/-- Waarvoor de woonplaats nodig is. -/
@[artikel "1:12" 2, artikel "1:12" 3, artikel "1:12" 4]
inductive Aangelegenheid where
  | overig
  | uitoefeningBewind
  | uitoefeningMentorschap
  /-- Lid 4: de vraag welke rechter bevoegd is tijdens een curatele, een bewind van titel 19 of een mentorschap. -/
  | bevoegdeRechterBescherming
  deriving DecidableEq, Repr

/-- Een persoon en zijn vertegenwoordigers. -/
structure Woonpersoon where
  eigen : Woonsituatie
  afhankelijk : Woonafhankelijkheid := .zelfstandig
  bewindvoerder : Option Plaats := none
  mentor : Option Plaats := none
  deriving DecidableEq, Repr

/-- Art. 1:12 lid 1–4: de woonplaats voor een bepaalde aangelegenheid. -/
@[artikel "1:12" 1, artikel "1:12" 2, artikel "1:12" 3, artikel "1:12" 4]
def Woonpersoon.woonplaats (p : Woonpersoon) (voor : Aangelegenheid := .overig) : Option Plaats :=
  let gewoon := match p.afhankelijk with
    | .zelfstandig => p.eigen.woonplaats
    | .eenGezag g => g
    | .beideOuders e t b => if e == t then e else if b then e else t
    | .curatele c => c
  match voor with
  | .overig => gewoon
  | .uitoefeningBewind => p.bewindvoerder <|> gewoon
  | .uitoefeningMentorschap => p.mentor <|> gewoon
  | .bevoegdeRechterBescherming => match p.afhankelijk with
    | .curatele _ => p.eigen.woonplaats
    | _ => gewoon

/-- Wonen beide ouders op dezelfde plaats, dan doet het er niet toe bij wie het kind is. -/
theorem art1_12_zelfdePlaats (e : Woonsituatie) (x : Option Plaats) (b c : Bool) :
    ({ eigen := e, afhankelijk := .beideOuders x x b } : Woonpersoon).woonplaats = ({ eigen := e, afhankelijk := .beideOuders x x c } : Woonpersoon).woonplaats := by
  simp [Woonpersoon.woonplaats]

/-- **De rechter volgt de betrokkene, niet de curator** (lid 4): verhuist de curator, dan verandert de bevoegde rechter niet. -/
theorem art1_12_lid4_eigenRechter (e : Woonsituatie) (c d : Option Plaats) :
    ({ eigen := e, afhankelijk := .curatele c } : Woonpersoon).woonplaats .bevoegdeRechterBescherming =
      ({ eigen := e, afhankelijk := .curatele d } : Woonpersoon).woonplaats .bevoegdeRechterBescherming := rfl

/-- Lid 4, tweede zin: ook niet als naast een maatregel van Boek 1 een testamentair bewind (Boek 4, titel 5, afdeling 7) of een schenkingsbewind
(art. 7:182) loopt en de ene kantonrechter de andere als enige heeft aangewezen. Voor het testamentaire bewind: `art1_12_testamentairBewind`; voor het schenkingsbewind: `art1_12_schenkingsbewind`. -/
@[artikel "1:12" 4]
def art1_12_lid4_eenRechter (maatregelBoek1 testamentairOfSchenkingsbewind aangewezen : Bool) : Bool :=
  maatregelBoek1 && testamentairOfSchenkingsbewind && aangewezen

/-- Art. 1:12 lid 5: overlijdt de ander of verliest hij zijn gezag, dan duurt de afgeleide woonplaats voort tot er een nieuwe is. -/
@[artikel "1:12" 5]
def art1_12_lid5_voortduur (afgeleid nieuw : Option Plaats) : Option Plaats := nieuw <|> afgeleid

/-- Art. 1:13: het sterfhuis is de laatste woonplaats, niet de plaats van overlijden. -/
@[artikel "1:13"]
def art1_13_sterfhuis (p : Woonpersoon) (_overledenTe : Plaats) : Option Plaats := p.woonplaats

/-- **Wie in een ziekenhuis in een andere stad overlijdt, heeft zijn sterfhuis gewoon thuis.** -/
theorem art1_13_ziekenhuis (p : Woonpersoon) (thuis ziekenhuis : Plaats) : art1_13_sterfhuis p ziekenhuis = art1_13_sterfhuis p thuis := rfl

/-- Art. 1:14: wie een kantoor of filiaal houdt, woont voor de zaken daarvan mede daar. -/
@[artikel "1:14"]
def art1_14_woonplaatsen (woonplaats : Plaats) (kantoor : Plaats) (betreftKantoor : Bool) : List Plaats :=
  woonplaats :: if betreftKantoor then [kantoor] else []

/-- Art. 1:15: een andere woonplaats kiezen kan alleen als de wet dat eist, of bij een schriftelijke of elektronische overeenkomst voor bepaalde
handelingen en met een redelijk belang. Voor een elektronische overeenkomst geldt art. 6:227a lid 1. -/
@[artikel "1:15"]
def art1_15_keuzeGeldig (wetVerplicht schriftelijk : Bool) (elektronisch : Option ElektronischeVorm) (bepaaldeHandelingen redelijkBelang : Bool) : Bool :=
  wetVerplicht || ((schriftelijk || elektronisch.any (·.alsSchriftelijk)) && bepaaldeHandelingen && redelijkBelang)

/-- **Een woonplaats kiezen in een appje kan alleen als vaststaat wie het stuurde** (art. 6:227a lid 1 onder d), en voor alle zaken tegelijk kan het nooit bij overeenkomst. -/
theorem art1_15_appje (s : Bool) (e : Option ElektronischeVorm) (r : Bool) : art1_15_keuzeGeldig false false (some ⟨true, true, true, false⟩) true true = false ∧
    art1_15_keuzeGeldig false false (some ⟨true, true, true, true⟩) true true = true ∧ art1_15_keuzeGeldig false s e false r = false := by
  simp [art1_15_keuzeGeldig, ElektronischeVorm.alsSchriftelijk]

end Wetgeving.BurgerlijkWetboek
