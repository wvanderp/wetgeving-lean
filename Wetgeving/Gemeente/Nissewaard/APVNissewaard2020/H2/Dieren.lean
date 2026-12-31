import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Beperkingengebied
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.HondenlosloopgebiedenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.VoerverbodStationNissewaard.H01.Voerverbod
import Wetgeving.Rijk.WetMilieubeheer.H01.Inrichting

/-!
# Hoofdstuk 2, afdeling 11 — Honden en andere dieren (2:57–2:60, 2:62–2:64)

Brontekst: `bron/tekst/H2.md`. Art. 2:61 is vervallen.

Per artikel staan de feiten in een structuur en beslist een functie `…_overtreding`. Wat een ander
besluit of een andere regeling bepaalt, rekent die regeling zelf uit: de losloopgebieden en
uitlaatstroken (Aanwijzingsbesluit van 2016), de inrichting (Wet milieubeheer), de rechthebbende
(1:1 met het BW) en de regels bij een weg (Omgevingswet, provincie, waterschap).

"Eigenaar of houder" (2:57–2:59) blijft een feit. Houder is wie de hond feitelijk onder zich heeft;
de APV omschrijft dat niet, en wie eigenaar is maar de hond niet bij zich heeft, laat hem ook niet
lopen.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving
open H5 (Aanwijzingsbesluit Locatie aangewezenOp)

/-! ## 2:57 Loslopende honden -/

/-- APV 2:57 lid 3 en 2:58 lid 2: de band van de eigenaar of houder met een geleidehond of sociale
hulphond. -/
inductive Hulphond where
  /-- Hij laat zich vanwege zijn handicap door de hond begeleiden. -/
  | begeleidt
  /-- Hij leidt de hond aantoonbaar gekwalificeerd op. -/
  | inOpleiding
  deriving DecidableEq, Repr

/-- Een hond op een plaats, op een dag, met zijn eigenaar of houder. -/
structure Hondsituatie where
  plaats : H1.Plaats
  /-- De plaats zoals een aanwijzingsbesluit haar aanduidt. -/
  locatie : Locatie
  /-- De plaats op de themakaart van het Aanwijzingsbesluit hondenlosloopgebieden en
  -uitlaatstroken; `none`: niet op een van de kaarten. -/
  kaart : Option HondenlosloopgebiedenNissewaard.Kaartplaats
  dag : Dag
  /-- De eigenaar of houder laat de hond hier verblijven of lopen. -/
  eigenaarOfHouder : Bool := true
  /-- Lid 1 onder a: een voor het publiek toegankelijke en kennelijk als zodanig ingerichte
  kinderspeelplaats, zandbak of speelweide op een schoolplein (een feit van inrichting). -/
  speelplek : Bool := false
  aangelijnd : Bool := false
  /-- Lid 1 onder c: een halsband of ander kenmerk dat de eigenaar of houder duidelijk doet
  kennen. -/
  identificatie : Bool := false
  hulphond : Option Hulphond := none
  deriving DecidableEq, Repr

/-- De kaartplaats, als zij past bij de plaats: wie binnen een komgrens is, kan alleen op de
themakaart van diezelfde kern staan. Buiten elke komgrens is er niets te vergelijken; een themakaart
kan ook het gebied rond de kern tonen. -/
def Hondsituatie.passendeKaart (s : Hondsituatie) :
    Option HondenlosloopgebiedenNissewaard.Kaartplaats :=
  s.kaart.filter fun k => s.plaats.ligging.binnenKomgrens.all (· == .kern k.kern)

/-- APV 2:57 lid 1 onder a. Naast de speelplekken gelden de "andere door het college aangewezen"
plaatsen. Daarvoor is geen besluit gevonden; de besluiten zijn invoer. -/
@[artikel "2:57" 1]
def art2_57_lid1a_verboden (besluiten : List Aanwijzingsbesluit) (s : Hondsituatie) : Bool :=
  s.speelplek || aangewezenOp besluiten s.locatie s.dag

/-- APV 2:57 lid 2 met art. 1 van het Aanwijzingsbesluit: een losloopgebied. Lid 2 spreekt van
aangewezen openbare plaatsen. -/
@[artikel "2:57" 2]
def art2_57_lid2_losloopgebied (s : Hondsituatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) &&
    s.passendeKaart.any
      (HondenlosloopgebiedenNissewaard.art1_losloopgebied · (Kalender.datumVan s.dag))

/-- APV 2:57 lid 1 onder b en lid 2: los op de weg binnen de bebouwde kom. -/
@[artikel "2:57" 1]
def art2_57_lid1b_verboden (s : Hondsituatie) : Bool :=
  decide (H1.art1_1_bebouwdeKom s.plaats) && decide (H1.art1_1_weg s.plaats) && !s.aangelijnd &&
    !art2_57_lid2_losloopgebied s

/-- APV 2:57 lid 1 onder c. -/
@[artikel "2:57" 1]
def art2_57_lid1c_verboden (s : Hondsituatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && !s.identificatie

/-- APV 2:57: overtreding. Lid 3 (hulphonden, ook in opleiding) zet alleen a en b opzij. -/
@[artikel "2:57"]
def art2_57_overtreding (besluiten : List Aanwijzingsbesluit) (s : Hondsituatie) : Bool :=
  s.eigenaarOfHouder &&
    (((art2_57_lid1a_verboden besluiten s || art2_57_lid1b_verboden s) && s.hulphond.isNone) ||
      art2_57_lid1c_verboden s)

/-- Ook een hulphond moet op een openbare plaats een halsband of kenmerk dragen. -/
theorem art2_57_hulphond_identificatie (b : List Aanwijzingsbesluit) (s : Hondsituatie)
    (he : s.eigenaarOfHouder = true) (hh : s.hulphond.isSome = true) :
    art2_57_overtreding b s = art2_57_lid1c_verboden s := by
  cases h : s.hulphond <;> simp_all [art2_57_overtreding]

/-- Een hond met halsband, los op straat in Heenvliet, op 9 februari 2024. -/
def voorbeeldHond : Hondsituatie :=
  { plaats :=
      { openVoorPubliek := true, ligging := ⟨some (.kern .heenvliet)⟩
        wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }
    locatie := "straat", kaart := none, dag := voorbeelddag.nr, identificatie := true }

/-- Los op straat is verboden, aan de lijn niet, en los in het gele gebied van Heenvliet ook niet.
Voor het besluit gold (3 maart 2016) hielp het gele gebied niet. -/
example :
    let geel := { voorbeeldHond with kaart := some ⟨.heenvliet, some .geel⟩ }
    art2_57_overtreding [] voorbeeldHond = true ∧
    art2_57_overtreding [] { voorbeeldHond with aangelijnd := true } = false ∧
    art2_57_overtreding [] geel = false ∧
    art2_57_overtreding [] { geel with dag := (⟨2016, 3, 3⟩ : Datum).nr } = true := by
  decide +kernel

/-- In Spijkenisse is geen losloopgebied, wat er ook als kaartplaats is ingevuld. -/
theorem art2_57_spijkenisse_geenLosloopgebied (s : Hondsituatie)
    (h : s.plaats.ligging.binnenKomgrens = some (.kern .spijkenisse)) :
    art2_57_lid2_losloopgebied s = false := by
  rcases hk : s.kaart with _ | ⟨k, c⟩
  · simp [art2_57_lid2_losloopgebied, Hondsituatie.passendeKaart, hk]
  · cases k <;> simp [art2_57_lid2_losloopgebied, Hondsituatie.passendeKaart, hk, h,
      Option.filter, HondenlosloopgebiedenNissewaard.art1_losloopgebied]

/-- Op een speelplek helpt een lijn niet, en op een door het college aangewezen plaats evenmin. -/
example :
    let s := { voorbeeldHond with aangelijnd := true, locatie := "schoolplein" }
    let b : Aanwijzingsbesluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["schoolplein"] }
    art2_57_overtreding [] s = false ∧
    art2_57_overtreding [] { s with speelplek := true } = true ∧
    art2_57_overtreding [b] s = true ∧
    art2_57_overtreding [b] { s with hulphond := some .inOpleiding } = false := by decide +kernel

/-! ## 2:58 Verontreiniging door honden -/

/-- APV 2:58 lid 3 met art. 2 van het Aanwijzingsbesluit: een uitlaatstrook. -/
@[artikel "2:58" 3]
def art2_58_lid3_uitlaatstrook (s : Hondsituatie) : Bool :=
  s.passendeKaart.any
    (HondenlosloopgebiedenNissewaard.art2_uitlaatstrook · (Kalender.datumVan s.dag))

/-- APV 2:58: wie zich met een hond op een openbare plaats begeeft, moet de uitwerpselen
onmiddellijk verwijderen. Lid 1 richt zich tot iedereen met een hond, ook wie geen eigenaar of
houder is; de uitzondering van lid 2 geldt alleen voor de eigenaar of houder. -/
@[artikel "2:58"]
def art2_58_verwijderplicht (s : Hondsituatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) &&
    !(s.eigenaarOfHouder && s.hulphond == some .begeleidt) && !art2_58_lid3_uitlaatstrook s

/-- APV 2:58: overtreding. -/
@[artikel "2:58"]
def art2_58_overtreding (s : Hondsituatie) (onmiddellijkVerwijderd : Bool) : Bool :=
  art2_58_verwijderplicht s && !onmiddellijkVerwijderd

/-- Wie een hulphond opleidt, mag hem los laten lopen maar moet wel opruimen (toelichting 2:58). -/
example :
    let s := { voorbeeldHond with hulphond := some .inOpleiding }
    art2_57_overtreding [] s = false ∧ art2_58_overtreding s false = true ∧
    art2_58_overtreding { s with hulphond := some .begeleidt } false = false := by decide +kernel

/-- Op een groene uitlaatstrook hoeft opruimen niet; in een geel losloopgebied wel. -/
example :
    art2_58_verwijderplicht { voorbeeldHond with kaart := some ⟨.heenvliet, some .groen⟩ } = false ∧
    art2_58_verwijderplicht { voorbeeldHond with kaart := some ⟨.heenvliet, some .geel⟩ } = true :=
  by decide +kernel

/-- **Bevinding.** Een uitlaatstrook heft het aanlijngebod niet op: daar mag een hond binnen de kom
op de weg niet los. -/
theorem art2_58_uitlaatstrook_welAanlijnen (s : Hondsituatie)
    (h : art2_58_lid3_uitlaatstrook s = true) : art2_57_lid2_losloopgebied s = false := by
  cases hk : s.passendeKaart with
  | none => simp [art2_57_lid2_losloopgebied, hk]
  | some k =>
    have := HondenlosloopgebiedenNissewaard.art1_art2_sluitenElkaarUit k (Kalender.datumVan s.dag)
    simp_all [art2_57_lid2_losloopgebied, art2_58_lid3_uitlaatstrook]

/-! ## 2:59 Gevaarlijke honden -/

/-- APV 2:59 lid 1: een beschikking over een hond. -/
structure Hondengebod where
  orgaan : Bestuursorgaan := .burgemeester
  /-- Het oordeel van het orgaan (open norm): de hond is gezien zijn gedrag gevaarlijk of
  hinderlijk. -/
  gevaarlijkOfHinderlijk : Bool := true
  aanlijngebod : Bool := false
  muilkorfgebod : Bool := false
  looptijd : Looptijd
  deriving DecidableEq, Repr

/-- APV 2:59 lid 1: de burgemeester kan dit gebod opleggen. -/
@[artikel "2:59" 1]
def art2_59_lid1_kanOpleggen (g : Hondengebod) : Bool :=
  g.orgaan == .burgemeester && g.gevaarlijkOfHinderlijk && (g.aanlijngebod || g.muilkorfgebod)

/-- APV 2:59 lid 3: de muilkorf. De eisen gaan over de korf zelf en zijn dus feiten. -/
structure Muilkorf where
  /-- Onder a: van stevige kunststof, stevig leer of beide. -/
  stevigMateriaal : Bool
  /-- Onder b: een stevige leren riem, zo om de hals dat de korf er niet zonder mens af gaat. -/
  leerenRiemVast : Bool
  /-- Onder c: de hond kan niet bijten, de bek kan iets open en er zijn geen scherpe delen. -/
  veiligIngericht : Bool
  deriving DecidableEq, Repr

/-- APV 2:59 lid 3 onder a–c. -/
@[artikel "2:59" 3]
def art2_59_lid3_muilkorf (m : Muilkorf) : Bool :=
  m.stevigMateriaal && m.leerenRiemVast && m.veiligIngericht

/-- De feiten bij 2:59. -/
@[artikel "2:59"]
structure Art2_59_Situatie where
  gebod : Hondengebod
  plaats : H1.Plaats
  dag : Dag
  /-- Het terrein, en het recht dat de eigenaar of houder van de hond erop heeft. -/
  terrein : BurgerlijkWetboek.Object := BurgerlijkWetboek.voorbeeldPerceel
  rechtOpTerrein : Option BurgerlijkWetboek.Recht := none
  /-- Lengte van hand tot halsband; `none`: niet aangelijnd. -/
  lijnlengte : Option Cm := none
  muilkorf : Option Muilkorf := none
  /-- Lid 4: een met een chipreader afleesbare microchip met het unieke nummer dat de minister op
  aanvraag verstrekte. Het artikel stelt deze eis zelf; of de hond zo'n chip heeft, is een feit. -/
  chip : Bool := false
  deriving DecidableEq, Repr

/-- Een bevoegd opgelegd gebod dat op deze dag loopt, los van de plaats. -/
@[artikel "2:59"]
def art2_59_gebodLoopt (s : Art2_59_Situatie) : Bool :=
  art2_59_lid1_kanOpleggen s.gebod && s.gebod.looptijd.geldtOp (Kalender.datumVan s.dag)

/-- APV 2:59 lid 1: het gebod geldt hier en nu: "voor zover die hond verblijft of loopt op een
openbare plaats of op het terrein van een ander". **Interpretatie:** het terrein is van een ander
als de eigenaar of houder er geen rechthebbende (1:1) van is; de huurder van een tuin laat de hond dus op
eigen terrein lopen. -/
@[artikel "2:59" 1]
def art2_59_lid1_gebodGeldt (s : Art2_59_Situatie) : Bool :=
  art2_59_gebodLoopt s &&
    (decide (H1.art1_1_openbarePlaats s.plaats) || !rechthebbendeOp s.rechtOpTerrein s.terrein)

/-- APV 2:59 lid 2: "ten hoogste 1,50 meter". -/
@[artikel "2:59" 2]
def art2_59_lid2_nageleefd (s : Art2_59_Situatie) : Bool :=
  !s.gebod.aanlijngebod || s.lijnlengte.any fun n => decide (n ≤ 150)

/-- APV 2:59 lid 3, letterlijk: een muilkorf bij een "aanlijn- en/of muilkorfgebod", dus ook bij
alleen een aanlijngebod. -/
@[artikel "2:59" 3]
def art2_59_lid3_nageleefd (s : Art2_59_Situatie) : Bool :=
  !(s.gebod.aanlijngebod || s.gebod.muilkorfgebod) || s.muilkorf.any art2_59_lid3_muilkorf

/-- APV 2:59 lid 4: de chipplicht. **Interpretatie:** zij geldt overal zolang het gebod loopt, ook
thuis. "Een hond als bedoeld in het eerste lid" wijst de hond aan, niet de plaats; het "voor zover"
van lid 1 begrenst alleen het gebod. Een chip zit bovendien blijvend in de hond. -/
@[artikel "2:59" 4]
def art2_59_lid4_overtreding (s : Art2_59_Situatie) : Bool :=
  art2_59_gebodLoopt s && !s.chip

/-- APV 2:59 leden 1–4: overtreding. -/
@[artikel "2:59"]
def art2_59_overtreding (s : Art2_59_Situatie) : Bool :=
  (art2_59_lid1_gebodGeldt s && !(art2_59_lid2_nageleefd s && art2_59_lid3_nageleefd s)) ||
    art2_59_lid4_overtreding s

/-- Een hond met een aanlijngebod, kort aangelijnd en gechipt, maar zonder muilkorf. -/
def voorbeeldAanlijngebod : Art2_59_Situatie :=
  { gebod := { aanlijngebod := true, looptijd := ⟨⟨2024, 1, 1⟩, none⟩ }
    plaats := voorbeeldHond.plaats, dag := voorbeelddag.nr, lijnlengte := some 150, chip := true }

/-- **Bevinding.** Bij alleen een aanlijngebod eist lid 3 toch een muilkorf. -/
theorem art2_59_aanlijngebod_eist_muilkorf :
    art2_59_overtreding voorbeeldAanlijngebod = true ∧
    art2_59_overtreding { voorbeeldAanlijngebod with muilkorf := some ⟨true, true, true⟩ } =
      false := by decide +kernel

/-- In de eigen gehuurde tuin geldt het gebod niet, maar de chipplicht wel; op andermans erf geldt
ook het gebod. Een gebod van het college bindt niet. -/
example :
    let tuin := { voorbeeldAanlijngebod with plaats := {} }
    art2_59_overtreding { tuin with rechtOpTerrein := some .huur } = false ∧
    art2_59_overtreding { tuin with rechtOpTerrein := some .huur, chip := false } = true ∧
    art2_59_overtreding tuin = true ∧
    art2_59_overtreding { voorbeeldAanlijngebod with
      gebod := { voorbeeldAanlijngebod.gebod with orgaan := .college } } = false := by
  decide +kernel

/-! ## 2:60 Houden of voeren van hinderlijke of schadelijke dieren -/

/-- APV 2:60 lid 1 onder a–d: wat het college op een plaats voor de aangeduide dieren verbiedt. -/
inductive Dierenverbod where
  | aanwezig
  /-- Onder b: aanwezig anders dan volgens deze regels van het college. -/
  | buitenRegels (regels : List String)
  /-- Onder c: meer dieren dan dit aantal. -/
  | meerDan (aantal : Nat)
  | voeren
  deriving DecidableEq, Repr

/-- Het onderdeel (a–d) waaronder een verbod valt, voor de ontheffing. -/
inductive Dierenonderdeel where
  | a | b | c | d
  deriving DecidableEq, Repr

def Dierenverbod.onderdeel : Dierenverbod → Dierenonderdeel
  | .aanwezig => .a
  | .buitenRegels _ => .b
  | .meerDan _ => .c
  | .voeren => .d

/-- APV 2:60 lid 1: een aanwijzingsbesluit met de aangeduide dieren en de verboden. Het gevonden
besluit staat in `art2_60_besluiten`. -/
structure Dierenbesluit where
  plaatsen : Aanwijzingsbesluit
  dieren : List String
  verboden : List Dierenverbod
  deriving DecidableEq, Repr

/-- De feiten bij 2:60. -/
@[artikel "2:60"]
structure Art2_60_Situatie where
  locatie : Locatie
  dag : Dag
  /-- De diersoort zoals een besluit haar aanduidt. -/
  dier : String
  /-- Het aantal aanwezige dieren. -/
  aantal : Nat := 0
  voert : Bool := false
  /-- Welke regels van het college worden nageleefd. -/
  nageleefd : List String := []
  /-- De bedrijvigheid waarbinnen dit gebeurt; `none`: geen. -/
  bedrijvigheid : Option WetMilieubeheer.Bedrijvigheid := none
  /-- Lid 2: de onderdelen waarvoor een ontheffing is verleend. -/
  ontheffing : List Dierenonderdeel := []
  deriving DecidableEq, Repr

/-- APV 2:60 lid 1 onder a–d. -/
def Dierenverbod.geschonden (s : Art2_60_Situatie) : Dierenverbod → Bool
  | .aanwezig => decide (0 < s.aantal)
  | .buitenRegels regels => decide (0 < s.aantal) && regels.any (!s.nageleefd.contains ·)
  | .meerDan n => decide (n < s.aantal)
  | .voeren => s.voert

/-- APV 2:60: overtreding, buiten een inrichting in de zin van art. 1.1 lid 4 Wet milieubeheer op
31 december 2023. De ontheffing moet het geschonden onderdeel dekken. -/
@[artikel "2:60"]
def art2_60_overtreding (besluiten : List Dierenbesluit) (s : Art2_60_Situatie) : Bool :=
  !s.bedrijvigheid.any WetMilieubeheer.art1_1_lid4_inrichting &&
    besluiten.any fun b =>
      b.plaatsen.geldtVoor s.locatie s.dag && b.dieren.contains s.dier &&
        b.verboden.any fun v => v.geschonden s && !s.ontheffing.contains v.onderdeel

/-- APV 2:60 lid 1: de besluiten van het college. Gevonden is het voerverbod op het bus- en metrostation Spijkenisse Centrum. -/
@[artikel "2:60" 1]
def art2_60_besluiten : List Dierenbesluit :=
  [{ plaatsen := { looptijd := VoerverbodStationNissewaard.art3_looptijd, locaties := [VoerverbodStationNissewaard.art2_plaats] }
     dieren := VoerverbodStationNissewaard.art2_dieren
     verboden := [.voeren] }]

/-- **Duiven voeren op het station Spijkenisse Centrum is verboden** sinds 6 november 2025; muizen voeren ook. Een hond voeren mag, en vogels
bij je hebben zonder ze te voeren ook. Buiten het station verbiedt 2:60 niets. -/
theorem art2_60_station :
    let s : Art2_60_Situatie :=
      { locatie := VoerverbodStationNissewaard.art2_plaats, dag := peildatum.nr, dier := "vogel", voert := true }
    art2_60_overtreding art2_60_besluiten s = true ∧
    art2_60_overtreding art2_60_besluiten { s with dier := "knaagdier" } = true ∧
    art2_60_overtreding art2_60_besluiten { s with dier := "hond" } = false ∧
    art2_60_overtreding art2_60_besluiten { s with voert := false, aantal := 20 } = false ∧
    art2_60_overtreding art2_60_besluiten { s with locatie := "elders" } = false ∧
    art2_60_overtreding art2_60_besluiten { s with dag := (⟨2025, 11, 5⟩ : Datum).nr } = false := by decide +kernel

/-- Zonder aanwijzingsbesluit verbiedt 2:60 niets. -/
theorem art2_60_zonder_besluit (s : Art2_60_Situatie) : art2_60_overtreding [] s = false := by
  simp [art2_60_overtreding]

/-- APV 2:60 lid 2: het college kan ontheffing geven aan de rechthebbende (1:1) op een onroerende
zaak (art. 3:3 BW) binnen een plaats die een geldend besluit aanwijst. `locatie` is de plaats waar
de zaak ligt. -/
@[artikel "2:60" 2]
def art2_60_lid2_kanOntheffen (besluiten : List Dierenbesluit) (orgaan : Bestuursorgaan)
    (recht : Option BurgerlijkWetboek.Recht) (zaak : BurgerlijkWetboek.Object) (locatie : Locatie)
    (dag : Dag) : Bool :=
  orgaan == .college && besluiten.any (·.plaatsen.geldtVoor locatie dag) &&
    BurgerlijkWetboek.art3_3_onroerend zaak && rechthebbendeOp recht zaak

/-- Een verzonnen besluit: in het centrum geen duiven voeren en hooguit tien houden. -/
def voorbeeldDierenbesluit : Dierenbesluit :=
  { plaatsen := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["centrum"] }
    dieren := ["duif"], verboden := [.voeren, .meerDan 10] }

/-- Een huurder van een woning kan ontheffing krijgen; de huurder van een losse kraam niet,
en buiten de aangewezen plaats niemand. -/
theorem art2_60_lid2_alleenRechthebbendeOpPlaats :
    let kan := art2_60_lid2_kanOntheffen [voorbeeldDierenbesluit] .college (some .huur)
    kan BurgerlijkWetboek.voorbeeldWoning "centrum" voorbeelddag.nr = true ∧
    kan BurgerlijkWetboek.voorbeeldKraam "centrum" voorbeelddag.nr = false ∧
    kan BurgerlijkWetboek.voorbeeldWoning "elders" voorbeelddag.nr = false := by decide +kernel

/-- Tien duiven mag, elf niet. Een ontheffing voor het aantal dekt het voeren niet. -/
example :
    let b := voorbeeldDierenbesluit
    let s : Art2_60_Situatie := { locatie := "centrum", dag := voorbeelddag.nr, dier := "duif" }
    art2_60_overtreding [b] { s with aantal := 10 } = false ∧
    art2_60_overtreding [b] { s with aantal := 11 } = true ∧
    art2_60_overtreding [b] { s with aantal := 11, ontheffing := [.c] } = false ∧
    art2_60_overtreding [b] { s with voert := true, ontheffing := [.c] } = true ∧
    art2_60_overtreding [b] { s with voert := true, dier := "meeuw" } = false := by decide +kernel

/-! ## 2:62 Loslopend vee -/

/-- Een dier, voor de vraag of iemand er rechthebbende op is (art. 3:2a lid 2 BW). -/
def dierObject : BurgerlijkWetboek.Object := { dier := true }

/-- APV 2:62: de genoemde dieren. -/
inductive Diersoort where
  | herkauwer | eenhoevige | varken | anders
  deriving DecidableEq, Repr

/-- De feiten bij 2:62. -/
@[artikel "2:62"]
structure Art2_62_Situatie where
  /-- Het recht op de dieren. -/
  recht : Option BurgerlijkWetboek.Recht
  dier : Diersoort
  /-- De plaats waar het weiland of terrein aan grenst. -/
  aangrenzend : H1.Plaats
  /-- Open norm: een deugdelijke veekering scheidt het weiland of terrein van de weg. -/
  deugdelijkeVeekering : Bool
  /-- Er zijn andere maatregelen waardoor het vee de weg niet kan bereiken. -/
  maatregelen : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:62: de rechthebbende (1:1) moet zorgen voor maatregelen. -/
@[artikel "2:62"]
def art2_62_maatregelplicht (s : Art2_62_Situatie) : Bool :=
  rechthebbendeOp s.recht dierObject && s.dier != .anders &&
    decide (H1.art1_1_weg s.aangrenzend) && !s.deugdelijkeVeekering

/-- APV 2:62: overtreding. -/
@[artikel "2:62"]
def art2_62_overtreding (s : Art2_62_Situatie) : Bool :=
  art2_62_maatregelplicht s && !s.maatregelen

/-- De eigenaar van koeien naast de weg zonder goede veekering overtreedt het artikel, tenzij hij
andere maatregelen neemt. Een pandhouder is geen rechthebbende; pacht kan niet op vee rusten. Naast
een plaats die geen weg is, geldt de plicht niet. -/
example :
    let s : Art2_62_Situatie :=
      { recht := some .eigendom, dier := .herkauwer, aangrenzend := voorbeeldHond.plaats
        deugdelijkeVeekering := false }
    art2_62_overtreding s = true ∧
    art2_62_overtreding { s with maatregelen := true } = false ∧
    art2_62_overtreding { s with recht := some .pand } = false ∧
    art2_62_overtreding { s with recht := some .pacht } = false ∧
    art2_62_overtreding { s with aangrenzend := {} } = false := by decide

/-! ## 2:63 Duiven -/

/-- APV 2:63: een mededeling aan de rechthebbende over zijn duiven. -/
structure Duivenmededeling where
  orgaan : Bestuursorgaan := .college
  schriftelijk : Bool := true
  /-- Het oordeel van het orgaan (open norm): uitvliegen is hinderlijk voor de omgeving, in verband
  met de plaats waar de duiven worden gehouden. -/
  hinderlijkGeacht : Bool := true
  /-- De dag waarop de rechthebbende haar kreeg. -/
  dag : Dag
  deriving DecidableEq, Repr

/-- APV 2:63: op dag `d` heeft het college dit schriftelijk meegedeeld. -/
@[artikel "2:63"]
def art2_63_meegedeeld (ms : List Duivenmededeling) (d : Dag) : Bool :=
  ms.any fun m => m.orgaan == .college && m.schriftelijk && m.hinderlijkGeacht && decide (m.dag ≤ d)

/-- **Zonder mededeling van het college geldt het duivenverbod voor niemand.** -/
theorem art2_63_zonderMededeling (d : Dag) : art2_63_meegedeeld [] d = false := rfl

/-- APV 2:63: de rechthebbende laat de duiven uitvliegen op dag `d`. -/
@[artikel "2:63"]
def art2_63_overtreding (recht : Option BurgerlijkWetboek.Recht) (ms : List Duivenmededeling)
    (laatUitvliegen : Bool) (d : Dag) : Bool :=
  rechthebbendeOp recht dierObject && laatUitvliegen && art2_63_meegedeeld ms d

/-- Het verbod begint met de schriftelijke mededeling; een mondelinge telt niet. -/
example :
    art2_63_overtreding (some .eigendom) [{ dag := 10 }] true 10 = true ∧
    art2_63_overtreding (some .eigendom) [{ dag := 10 }] true 9 = false ∧
    art2_63_overtreding (some .eigendom) [{ dag := 10, schriftelijk := false }] true 10 = false ∧
    art2_63_overtreding none [{ dag := 10 }] true 10 = false := by decide

/-! ## 2:64 Bijen -/

/-- Een gebouw in de buurt van de bijen. -/
structure Buurgebouw where
  afstand : Cm
  bouwsel : H1.Bouwsel
  woning : Bool := false
  /-- Er verblijven overdag mensen. -/
  overdagMensen : Bool := false
  /-- Lid 3: het recht van de bijenhouder op dit gebouw. -/
  object : BurgerlijkWetboek.Object := BurgerlijkWetboek.voorbeeldWoning
  recht : Option BurgerlijkWetboek.Recht := none

/-- De feiten bij 2:64: iemand houdt bijen. -/
@[artikel "2:64"]
structure Art2_64_Situatie where
  dag : Dag
  gebouwen : List Buurgebouw := []
  /-- Plaatsen in de buurt, met hun afstand. -/
  plaatsen : List (Cm × H1.Plaats) := []
  /-- Lid 2: afstand (vanaf de korven of kasten) en hoogte van de afscheiding. -/
  afscheiding : Option (Cm × Cm) := none
  /-- Lid 2 (open norm): de hoogte die nodig is om laag uit- en invliegen te voorkomen. -/
  nodigeHoogte : Cm := 0
  /-- Lid 4: de activiteit bij een weg, volgens de regelingen die daarover gaan. -/
  activiteit : Beperkingengebiedactiviteit := {}
  /-- Lid 5: de dag waarop een ontheffing van het college in werking trad, verleend of van
  rechtswege (`art2_64_lid6_ontheffingVanRechtswege`). -/
  ontheffing : Option Dag := none

/-- APV 2:64 lid 1 onder a en lid 3: binnen dertig meter van een woning of ander gebouw waar overdag
mensen verblijven, waarvan de bijenhouder geen rechthebbende (1:1) is. "Woningen of andere gebouwen"
veronderstelt dat ook de woning een gebouw is. -/
@[artikel "2:64" 1]
def art2_64_lid1a_verboden (s : Art2_64_Situatie) : Bool :=
  s.gebouwen.any fun g =>
    decide (g.afstand < meter 30) && decide (H1.art1_1_gebouw g.bouwsel) &&
      (g.woning || g.overdagMensen) && !rechthebbendeOp g.recht g.object

/-- APV 2:64 lid 4: regels voor een beperkingengebiedactiviteit "met betrekking tot een weg". Anders
dan bij 2:10–2:12 telt een waterstaatswerk hier niet mee. -/
@[artikel "2:64" 4]
def art2_64_lid4_wegregels (a : Beperkingengebiedactiviteit) : Bool :=
  { a with rijkswater := none, provincialeVaarweg := none, waterschapswater := none }.regelsGesteld

/-- APV 2:64 lid 1 onder b en lid 4: binnen dertig meter van een openbare plaats. -/
@[artikel "2:64" 1]
def art2_64_lid1b_verboden (s : Art2_64_Situatie) : Bool :=
  (s.plaatsen.any fun (afstand, p) =>
    decide (afstand < meter 30) && decide (H1.art1_1_openbarePlaats p)) &&
      !art2_64_lid4_wegregels s.activiteit

/-- APV 2:64 lid 2: een afscheiding op ten hoogste zes meter, van twee meter "of zoveel hoger als
noodzakelijk is". -/
@[artikel "2:64" 2]
def art2_64_lid2_afgescheiden (s : Art2_64_Situatie) : Bool :=
  s.afscheiding.any fun (afstand, hoogte) =>
    decide (afstand ≤ meter 6) && decide (max (meter 2) s.nodigeHoogte ≤ hoogte)

/-- APV 2:64 leden 1–5: overtreding. -/
@[artikel "2:64"]
def art2_64_overtreding (s : Art2_64_Situatie) : Bool :=
  (art2_64_lid1a_verboden s || art2_64_lid1b_verboden s) && !art2_64_lid2_afgescheiden s &&
    !s.ontheffing.any fun d => decide (d ≤ s.dag)

/-- APV 2:64 lid 6: positieve fictieve beschikking is van toepassing. -/
@[artikel "2:64" 6]
def art2_64_lid6_lexSilentioPositivo : Dienstenwet.Regeling := .welVanToepassing

/-- APV 2:64 lid 6, APV 1:2 en Awb 4:15 en 4:20b: de ontheffing van rechtswege
als er geen tijdig bekendgemaakt besluit is. -/
@[artikel "2:64" 6]
def art2_64_lid6_ontheffingVanRechtswege (ontvangen : Dag) (v : H1.Verdaging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag) (bekendgemaakt : Option Dag) :
    Option Awb.BeschikkingVanRechtswege :=
  H1.art1_2_beschikkingVanRechtswege
    { soort := .ontheffing, grondslag := ⟨2, 64, .geen⟩, ontvangen := ontvangen }
    v opschortingen { artikel := art2_64_lid6_lexSilentioPositivo } peildag bekendgemaakt

example : art2_64_lid6_ontheffingVanRechtswege 0 H1.geenVerdaging
    [.aanvulling 10 (some 14)] 59 none = none := by decide +kernel
example : (art2_64_lid6_ontheffingVanRechtswege 0 H1.geenVerdaging
    [.aanvulling 10 (some 14)] 60 none).map (·.inWerking) = some 62 := by decide +kernel

/-- Een kast op 10 meter van de schuur waar de buren overdag werken. -/
def voorbeeldBijen : Art2_64_Situatie :=
  { dag := 62
    gebouwen := [{ afstand := meter 10, bouwsel := H1.voorbeeldSchuur, overdagMensen := true }] }

/-- De ontheffing van rechtswege uit het voorbeeld hierboven werkt vanaf dag 62. -/
theorem art2_64_lid6_ontheffingWerktVanafDag62 :
    let o := (art2_64_lid6_ontheffingVanRechtswege 0 H1.geenVerdaging
      [.aanvulling 10 (some 14)] 60 none).map (·.inWerking)
    art2_64_overtreding voorbeeldBijen = true ∧
    art2_64_overtreding { voorbeeldBijen with ontheffing := o } = false ∧
    art2_64_overtreding { voorbeeldBijen with ontheffing := o, dag := 61 } = true := by
  decide +kernel

/-- Lid 3 kijkt per gebouw: het eigen huis telt niet, het huis van de buren ernaast wel. -/
example :
    let eigen : Buurgebouw :=
      { afstand := meter 5, bouwsel := H1.voorbeeldSchuur, woning := true, recht := some .huur }
    let buren := { eigen with afstand := meter 29, recht := none }
    art2_64_overtreding { dag := 0, gebouwen := [eigen] } = false ∧
    art2_64_overtreding { dag := 0, gebouwen := [eigen, buren] } = true ∧
    art2_64_overtreding { dag := 0, gebouwen := [{ buren with afstand := meter 30 }] } = false := by
  decide

/-- Lid 2: een haag van twee meter volstaat, tenzij een grotere hoogte nodig is. -/
example :
    let s := { voorbeeldBijen with afscheiding := some (meter 6, meter 2) }
    art2_64_overtreding s = false ∧
    art2_64_overtreding { s with nodigeHoogte := 250 } = true := by decide

/-- Lid 4: kasten in de berm van een waterschapsweg volgen de waterschapsverordening ("dieren
hebben"). Dezelfde kasten langs een gemeentelijke straat vallen onder 2:64. -/
example :
    let s : Art2_64_Situatie := { dag := 0, plaatsen := [(meter 1, voorbeeldHond.plaats)] }
    art2_64_overtreding s = true ∧
    art2_64_overtreding { s with
      activiteit := { waterschapsweg := some ⟨true, .stoffenVoorwerpenOfDieren, false⟩ } } =
        false := by decide

/-- Lid 4 helpt alleen tegen onder b: bij andermans woning blijft het verbod gelden. -/
theorem art2_64_lid4_nietBijGebouwen (s : Art2_64_Situatie)
    (hg : art2_64_lid1a_verboden s = true) (ha : art2_64_lid2_afgescheiden s = false)
    (ho : s.ontheffing = none) : art2_64_overtreding s = true := by
  simp [art2_64_overtreding, hg, ha, ho]

end Wetgeving.APVNissewaard2020.H2
