import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Burger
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

/-- Art. 1:10 lid 2: een rechtspersoon woont waar hij "volgens wettelijk voorschrift of volgens zijn statuten of reglementen" zijn zetel heeft. Gekozen lezing: wijzen
die naar verschillende plaatsen, dan gaat de wet voor, want statuten kunnen niet van een wettelijk voorschrift afwijken. Het lid zelf geeft geen voorrang; andere lezing: de woonplaats is op
beide plaatsen. -/
@[artikel "1:10" 2]
def art1_10_lid2_woonplaats (zetelVolgensWet zetelVolgensStatuten : Option Plaats) : Option Plaats := zetelVolgensWet <|> zetelVolgensStatuten

/-- **In de gekozen lezing gaat de wet voor de statuten**: een andere zetel in de statuten verandert een wettelijke zetel niet. -/
theorem art1_10_lid2_wetVoor (p : Plaats) (s : Option Plaats) : art1_10_lid2_woonplaats (some p) s = some p ∧ art1_10_lid2_woonplaats none s = s := by
  simp [art1_10_lid2_woonplaats]

/-- Art. 1:11 lid 1: door "daden, waaruit zijn wil blijkt om haar prijs te geven" verliest iemand zijn woonstede. Een nieuwe krijgt hij daardoor niet. -/
@[artikel "1:11" 1]
def Woonsituatie.naPrijsgeven (w : Woonsituatie) (dadenVanPrijsgeven : Bool) : Woonsituatie :=
  if dadenVanPrijsgeven then { w with woonstede := none } else w

/-- **Wie zijn huis opgeeft en gaat zwerven, woont waar hij is**: na lid 1 geldt zijn werkelijk verblijf (art. 1:10 lid 1). -/
theorem art1_11_lid1_zwerver (w : Woonsituatie) :
    (w.naPrijsgeven true).woonplaats = w.werkelijkVerblijf ∧ (w.naPrijsgeven false).woonplaats = w.woonplaats := by
  simp [Woonsituatie.naPrijsgeven, Woonsituatie.woonplaats]

/-- Een kennisgeving van verhuizing (art. 1:11 lid 2). -/
@[artikel "1:11" 2]
structure Verhuisbericht where
  /-- De gemeente van het nieuwe adres. -/
  nieuw : Plaats
  /-- De gemeente bij het college waarvan hij kennis gaf. -/
  bij : Plaats
  deriving DecidableEq, Repr

/-- Art. 1:11 lid 2: is de verhuizing "op de wettelijk voorgeschreven wijze aan de betrokken colleges" gemeld, dan wordt vermoed dat de woonstede is verplaatst, tot het tegendeel blijkt
(`tegenbewijs`). Voor een verhuizing binnen Nederland is het betrokken college dat van de nieuwe gemeente (art. 2.39 lid 1 Wet BRP). Gekozen lezing: of de aangifte binnen de termijn van art. 2.39
lid 2 kwam, telt voor het vermoeden niet; die zegt wanneer, niet op welke wijze. -/
@[artikel "1:11" 2]
def Woonsituatie.naKennisgeving (w : Woonsituatie) (v : Verhuisbericht) (tegenbewijs : Bool) : Woonsituatie :=
  if v.bij == WetBasisregistratiePersonen.art2_39_gemeente w.woonstede (some v.nieuw) && !tegenbewijs then { w with woonstede := some v.nieuw } else w

/-- **Wie zich in de nieuwe gemeente laat inschrijven, woont daar, tenzij blijkt dat hij niet echt is verhuisd.** Een briefje aan de oude gemeente geeft geen vermoeden. -/
theorem art1_11_lid2_vermoeden (w : Woonsituatie) (nieuw oud : Plaats) (h : oud ≠ nieuw) :
    (w.naKennisgeving ⟨nieuw, nieuw⟩ false).woonplaats = some nieuw ∧ w.naKennisgeving ⟨nieuw, nieuw⟩ true = w ∧ w.naKennisgeving ⟨nieuw, oud⟩ false = w := by
  simp [Woonsituatie.naKennisgeving, Woonsituatie.woonplaats, WetBasisregistratiePersonen.art2_39_gemeente, h]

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
  /-- Lid 4, tweede zin: de vraag welke rechter bevoegd is voor een testamentair bewind (Boek 4, titel 5, afdeling 7) of een schenkingsbewind (art. 7:182). `maatregelBoek1`: er is ook een
  curatele, een bewind van titel 19 of een mentorschap; `bewind`: het andere bewind is van kracht; `aangewezen`: de bevoegde kantonrechter wees de andere als uitsluitend bevoegde aan. -/
  | bevoegdeRechterAnderBewind (maatregelBoek1 bewind aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Een persoon en zijn vertegenwoordigers. -/
structure Woonpersoon where
  eigen : Woonsituatie
  afhankelijk : Woonafhankelijkheid := .zelfstandig
  /-- De woonplaats van de bewindvoerder van het bewind waar de vraag over gaat. -/
  bewindvoerder : Option Plaats := none
  mentor : Option Plaats := none
  deriving DecidableEq, Repr

/-- Lid 4, tweede zin: naast een maatregel van Boek 1 loopt een testamentair bewind of een schenkingsbewind, en de ene kantonrechter heeft de andere "als uitsluitend bevoegde" aangewezen. -/
@[artikel "1:12" 4]
def art1_12_lid4_eenRechter (maatregelBoek1 testamentairOfSchenkingsbewind aangewezen : Bool) : Bool :=
  maatregelBoek1 && testamentairOfSchenkingsbewind && aangewezen

/-- Art. 1:12 lid 1–4: de woonplaats voor een bepaalde aangelegenheid. Lid 4 zet lid 1, 2 en 3 opzij voor de vraag welke rechter bevoegd is: dan telt de eigen woonplaats, ook die van een
minderjarige. -/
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
  | .bevoegdeRechterBescherming => p.eigen.woonplaats
  | .bevoegdeRechterAnderBewind m b a => if art1_12_lid4_eenRechter m b a then p.eigen.woonplaats else p.bewindvoerder <|> gewoon

/-- Wonen beide ouders op dezelfde plaats, dan doet het er niet toe bij wie het kind is. -/
theorem art1_12_zelfdePlaats (e : Woonsituatie) (x : Option Plaats) (b c : Bool) :
    ({ eigen := e, afhankelijk := .beideOuders x x b } : Woonpersoon).woonplaats = ({ eigen := e, afhankelijk := .beideOuders x x c } : Woonpersoon).woonplaats := by
  simp [Woonpersoon.woonplaats]

/-- **De rechter volgt de betrokkene, niet zijn curator, ouder, bewindvoerder of mentor** (lid 4): wie hem ook vertegenwoordigt en waar die ook woont. -/
theorem art1_12_lid4_eigenRechter (p : Woonpersoon) : p.woonplaats .bevoegdeRechterBescherming = p.eigen.woonplaats := rfl

/-- **Voor een zeventienjarige in Zwolle met een mentorschap beslist de rechter in Zwolle, ook als zijn moeder in Utrecht woont.** Voor al het andere volgt hij haar woonplaats. -/
theorem art1_12_lid4_minderjarige :
    let p : Woonpersoon := { eigen := ⟨some "Zwolle", none⟩, afhankelijk := .eenGezag (some "Utrecht") }
    p.woonplaats .bevoegdeRechterBescherming = some "Zwolle" ∧ p.woonplaats = some "Utrecht" := by decide

/-- **Zonder aanwijzing volgt de rechter over het andere bewind de bewindvoerder, na aanwijzing de betrokkene** (lid 4, tweede zin). Voor het testamentaire bewind: `art1_12_testamentairBewind`;
voor het schenkingsbewind: `art1_12_schenkingsbewind`. -/
theorem art1_12_lid4_aanwijzing (p : Woonpersoon) (b : Plaats) (h : p.bewindvoerder = some b) :
    p.woonplaats (.bevoegdeRechterAnderBewind true true true) = p.eigen.woonplaats ∧ p.woonplaats (.bevoegdeRechterAnderBewind true true false) = some b ∧
      p.woonplaats (.bevoegdeRechterAnderBewind false true true) = some b ∧ p.woonplaats (.bevoegdeRechterAnderBewind true false true) = some b := by
  simp [Woonpersoon.woonplaats, art1_12_lid4_eenRechter, h]

/-- Art. 1:12 lid 5: overlijdt de ander of verliest hij zijn gezag, dan duurt de afgeleide woonplaats voort tot er een nieuwe is. -/
@[artikel "1:12" 5]
def art1_12_lid5_voortduur (afgeleid nieuw : Option Plaats) : Option Plaats := nieuw <|> afgeleid

/-- **Overlijdt de curator, dan houdt de betrokkene diens woonplaats, tot hij een nieuwe krijgt**, bijvoorbeeld die van de volgende curator. -/
theorem art1_12_lid5_curatorOverleden (e : Woonsituatie) (oud nieuw : Plaats) :
    let bij (c : Plaats) := ({ eigen := e, afhankelijk := .curatele (some c) } : Woonpersoon).woonplaats
    art1_12_lid5_voortduur (bij oud) none = some oud ∧ art1_12_lid5_voortduur (bij oud) (bij nieuw) = some nieuw := ⟨rfl, rfl⟩

/-- Art. 1:13: het sterfhuis is de laatste woonplaats; waar hij overleed, telt niet. `p`: de overledene zoals hij vlak voor zijn dood woonde. -/
@[artikel "1:13"]
def art1_13_sterfhuis (p : Woonpersoon) : Option Plaats := p.woonplaats

/-- **Wie in een ziekenhuis in een andere stad overlijdt, heeft zijn sterfhuis gewoon thuis.** Alleen wie geen woonstede had, heeft het daar waar hij werkelijk verbleef. -/
theorem art1_13_ziekenhuis (thuis ziekenhuis : Plaats) :
    art1_13_sterfhuis { eigen := ⟨some thuis, some ziekenhuis⟩ } = some thuis ∧ art1_13_sterfhuis { eigen := ⟨none, some ziekenhuis⟩ } = some ziekenhuis := by
  simp [art1_13_sterfhuis, Woonpersoon.woonplaats, Woonsituatie.woonplaats]

/-- Art. 1:14: wie een kantoor of filiaal houdt, woont voor de zaken daarvan mede daar. -/
@[artikel "1:14"]
def art1_14_woonplaatsen (woonplaats : Plaats) (kantoor : Plaats) (betreftKantoor : Bool) : List Plaats :=
  woonplaats :: if betreftKantoor then [kantoor] else []

/-- **Een filiaal geeft er een woonplaats bij, alleen voor de zaken van dat filiaal**; de gewone woonplaats blijft altijd gelden. -/
theorem art1_14_mede (w k : Plaats) (b : Bool) : w ∈ art1_14_woonplaatsen w k b ∧ art1_14_woonplaatsen w k false = [w] ∧ k ∈ art1_14_woonplaatsen w k true := by
  simp [art1_14_woonplaatsen]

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
