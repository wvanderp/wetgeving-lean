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

/-- Welke aangifte de Wet BRP voor de verhuizing voorschrijft. -/
@[artikel "1:11" 2]
inductive Verhuizing where
  /-- Een ingezetene wijzigt zijn adres (art. 2.39 Wet BRP). -/
  | binnenNederland
  /-- Iemand vestigt zich vanuit het buitenland (art. 2.38 Wet BRP). -/
  | naarNederland
  /-- Een ingezetene vertrekt (art. 2.43 Wet BRP). `gezin`: de gezinsleden met hetzelfde woonadres (lid 3). -/
  | uitNederland (bijhoudingsgemeente : Plaats) (gezin : List WetBasisregistratiePersonen.Art2_43_Huisgenoot)
  deriving DecidableEq, Repr

/-- Het betrokken college: dat van de nieuwe gemeente (art. 2.38 lid 1 en 2.39 lid 1 Wet BRP), maar bij vertrek uit Nederland dat van de bijhoudingsgemeente (art. 2.43 lid 1). -/
@[artikel "1:11" 2]
def Verhuizing.college (oud : Option Plaats) (nieuw : Plaats) : Verhuizing → Option Plaats
  | .binnenNederland => WetBasisregistratiePersonen.art2_39_gemeente oud (some nieuw)
  | .naarNederland => some (WetBasisregistratiePersonen.art2_38_gemeente (some nieuw) nieuw)
  | .uitNederland b _ => some b

/-- Moet hij in persoon verschijnen? Bij vestiging altijd (art. 2.38 lid 1 Wet BRP), bij vertrek als niet het hele gezin meegaat (art. 2.43 lid 3). -/
@[artikel "1:11" 2]
def Verhuizing.inPersoon : Verhuizing → Bool
  | .binnenNederland => false
  | .naarNederland => true
  | .uitNederland _ gezin => WetBasisregistratiePersonen.art2_43_lid3_inPersoon gezin

/-- Een kennisgeving van verhuizing (art. 1:11 lid 2). -/
@[artikel "1:11" 2]
structure Verhuisbericht where
  verhuizing : Verhuizing := .binnenNederland
  /-- De gemeente van het nieuwe adres; bij vertrek uit Nederland de plaats daar. -/
  nieuw : Plaats
  /-- De gemeente bij het college waarvan hij kennis gaf. -/
  bij : Plaats
  schriftelijk : Bool
  /-- Hij is daarbij in persoon verschenen, of iemand die dat volgens art. 2.48 of 2.49 Wet BRP voor hem mag. -/
  verschenen : Bool := false
  /-- De gemelde datum van de verhuizing. -/
  per : Dag
  /-- De dag waarop hij kennis gaf. -/
  gedaan : Dag
  deriving DecidableEq, Repr

/-- Art. 1:11 lid 2: is de kennisgeving gedaan "op de wettelijk voorgeschreven wijze aan de betrokken colleges"? De Wet BRP vraagt een schriftelijke aangifte bij het juiste college, soms in
persoon. Gekozen lezing: of de aangifte binnen de termijn van art. 2.38, 2.39 of 2.43 kwam, telt niet; die zegt wanneer, niet op welke wijze. -/
@[artikel "1:11" 2]
def Verhuisbericht.voorgeschreven (v : Verhuisbericht) (oud : Option Plaats) : Bool :=
  v.schriftelijk && v.verhuizing.college oud v.nieuw == some v.bij && (!v.verhuizing.inPersoon || v.verschenen)

/-- Art. 1:11 lid 2: na een kennisgeving op de voorgeschreven wijze wordt vermoed dat de woonstede is verplaatst, tot het tegendeel blijkt (`tegenbewijs`). `op`: de dag waarop de vraag
speelt. Wie vooraf aangifte doet (art. 2.39 lid 2 Wet BRP: tot vier weken), heeft zijn woonstede nog niet verplaatst. Gekozen lezing: een aangifte achteraf werkt niet terug, want het vermoeden
geldt "wanneer hij daarvan [...] heeft kennis gegeven". Andere lezing: na de aangifte wordt vermoed dat hij er al vanaf de gemelde dag woonde. -/
@[artikel "1:11" 2]
def Woonsituatie.naKennisgeving (w : Woonsituatie) (v : Verhuisbericht) (op : Dag) (tegenbewijs : Bool) : Woonsituatie :=
  if v.voorgeschreven w.woonstede && decide (v.per ≤ op) && decide (v.gedaan ≤ op) && !tegenbewijs then { w with woonstede := some v.nieuw } else w

/-- **Wie zijn verhuizing schriftelijk bij de nieuwe gemeente aangeeft, woont daar vanaf de gemelde dag, of vanaf zijn aangifte als die later was, tenzij blijkt dat hij niet echt is verhuisd.** Een mededeling aan de balie of een brief
aan de oude gemeente geeft geen vermoeden, en vóór de gemelde dag of de aangifte is er ook geen
(gekozen lezing, `art1_11_lid2_achteraf`). -/
theorem art1_11_lid2_vermoeden (w : Woonsituatie) (nieuw oud : Plaats) (per gedaan op : Dag) (h : oud ≠ nieuw) (d : per ≤ op) (g : gedaan ≤ op) :
    let v : Verhuisbericht := { nieuw := nieuw, bij := nieuw, schriftelijk := true, per := per, gedaan := gedaan }
    (w.naKennisgeving v op false).woonplaats = some nieuw ∧ w.naKennisgeving v op true = w ∧ w.naKennisgeving { v with bij := oud } op false = w ∧
      w.naKennisgeving { v with schriftelijk := false } op false = w ∧ w.naKennisgeving { v with per := op + 1 } op false = w := by
  simp [Woonsituatie.naKennisgeving, Verhuisbericht.voorgeschreven, Verhuizing.college, Verhuizing.inPersoon, Woonsituatie.woonplaats,
    WetBasisregistratiePersonen.art2_39_gemeente, Ne.symm h, d, g, Nat.not_succ_le_self]

/-- **Wie pas in juni meldt dat hij op 1 maart naar Zwolle is verhuisd, wordt pas vanaf de aangifte vermoed daar te wonen**, en niet al in maart. -/
theorem art1_11_lid2_achteraf :
    let v : Verhuisbericht := { nieuw := "Zwolle", bij := "Zwolle", schriftelijk := true, per := Datum.nr ⟨2026, 3, 1⟩, gedaan := Datum.nr ⟨2026, 6, 1⟩ }
    let woont (op : Datum) := ((⟨some "Utrecht", none⟩ : Woonsituatie).naKennisgeving v op.nr false).woonplaats
    woont ⟨2026, 3, 15⟩ = some "Utrecht" ∧ woont ⟨2026, 5, 31⟩ = some "Utrecht" ∧ woont ⟨2026, 6, 1⟩ = some "Zwolle" := by decide +kernel

/-- **Wie naar Berlijn vertrekt, meldt dat bij de gemeente die hij verlaat**, en niet in Berlijn. Blijft er een gezinslid achter, dan moet hij zelf verschijnen. Wie uit Berlijn komt, meldt zich in
persoon bij zijn nieuwe gemeente. -/
theorem art1_11_lid2_buitenland :
    let utrecht : Woonsituatie := ⟨some "Utrecht", none⟩
    let weg (gezin : List WetBasisregistratiePersonen.Art2_43_Huisgenoot) (bij : Plaats) (verschenen : Bool) :=
      (utrecht.naKennisgeving { verhuizing := .uitNederland "Utrecht" gezin, nieuw := "Berlijn", bij, schriftelijk := true, verschenen, per := 10, gedaan := 10 } 10 false).woonplaats
    let terug (verschenen : Bool) := ((⟨some "Berlijn", none⟩ : Woonsituatie).naKennisgeving
      { verhuizing := .naarNederland, nieuw := "Zwolle", bij := "Zwolle", schriftelijk := true, verschenen, per := 10, gedaan := 10 } 10 false).woonplaats
    weg [] "Utrecht" false = some "Berlijn" ∧ weg [] "Berlijn" true = some "Utrecht" ∧ weg [⟨false⟩] "Utrecht" false = some "Utrecht" ∧
      weg [⟨false⟩] "Utrecht" true = some "Berlijn" ∧ terug true = some "Zwolle" ∧ terug false = some "Berlijn" := by decide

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

/-- **Oefenen gescheiden ouders samen het gezag uit, dan woont het kind waar de ouder woont bij wie het verblijft** (lid 1, tweede zin). -/
theorem art1_12_lid1_verblijf (e : Woonsituatie) (x y : Option Plaats) :
    ({ eigen := e, afhankelijk := .beideOuders x y true } : Woonpersoon).woonplaats = x ∧
      ({ eigen := e, afhankelijk := .beideOuders x y false } : Woonpersoon).woonplaats = y := by
  by_cases h : x = y <;> simp [Woonpersoon.woonplaats, h]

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

/-- **Een woonplaats kiezen in een appje kan alleen als vaststaat wie het stuurde** (art. 6:227a lid 1 onder d), en voor alle zaken tegelijk kan het nooit bij overeenkomst.
Een mondelinge afspraak is nooit genoeg. -/
theorem art1_15_appje (s : Bool) (e : Option ElektronischeVorm) (r : Bool) : art1_15_keuzeGeldig false false (some ⟨true, true, true, false⟩) true true = false ∧
    art1_15_keuzeGeldig false false (some ⟨true, true, true, true⟩) true true = true ∧ art1_15_keuzeGeldig false s e false r = false ∧
    art1_15_keuzeGeldig false false none true true = false := by
  simp [art1_15_keuzeGeldig, ElektronischeVorm.alsSchriftelijk]

end Wetgeving.BurgerlijkWetboek
