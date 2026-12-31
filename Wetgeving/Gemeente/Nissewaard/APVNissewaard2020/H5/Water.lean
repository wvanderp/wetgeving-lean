import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Definities
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Afbakening
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Binnenvaartpolitiereglement
import Wetgeving.Rijk.BesluitBouwwerkenLeefomgeving.H02.DrijvendeBouwwerken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan
import Wetgeving.Rijk.Scheepvaartverkeerswet.H02.Verkeerstekens
import Wetgeving.Gemeente.Nissewaard.TelecommunicatieverordeningNissewaard.H01.Werkzaamheden
import Wetgeving.Rijk.Telecommunicatiewet.H05.Kabels
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling
import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen

/-!
# Hoofdstuk 5, afdeling "5." — Openbaar water en waterstaatswerken (art. 5:24 – 5:31)

Brontekst: `bron/tekst/H5.md`. Art. 5:26 en 5:27 zijn vervallen. (De afdeling heeft hetzelfde
nummer als "Snuffelmarkten"; zie BEVINDINGEN.md #9.)

"openbaar water" is gedefinieerd in art. 1:1; "vaartuig" niet. Of iets een vaartuig is, is daarom
een feit. De regelingen waarvoor deze artikelen wijken, beslissen zelf uit de feiten of zij
voorzien. Een veld dat `none` is, betekent dat die regeling in de situatie niet speelt.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-- Het water in de termen van het Binnenvaartpolitiereglement (is het openbaar en open voor de
scheepvaart, en geldt daar een ander reglement?). -/
abbrev Vaarwater := Samenloop.Vaarwater

/-! ## APV 5:24 Voorwerpen op, in of boven openbaar water -/

/-- Feiten bij APV 5:24 lid 1 en 4. -/
@[artikel "5:24"]
structure Art5_24_Situatie where
  water : H1.Plaats
  /-- Een voorwerp op, in of boven het water plaatsen, aanbrengen of hebben. -/
  plaatsenAanbrengenOfHebben : Bool := true
  /-- Het voorwerp is een vaartuig (niet gedefinieerd in de APV). -/
  vaartuig : Bool := false
  /-- Gevaar voor bruikbaarheid of doelmatig en veilig gebruik, of belemmering voor beheer en
  onderhoud, door omvang, vormgeving, constructie of bevestiging (open norm). -/
  gevaarOfBelemmering : Bool
  /-- Lid 4: ligging en aard, voor de regels bij een waterstaatswerk. -/
  beperkingengebied : Beperkingengebiedactiviteit := {}
  /-- Lid 4: de feiten voor het Wetboek van Strafrecht. -/
  strafrecht : Wetgeving.WetboekVanStrafrecht.Situatie := {}
  /-- Lid 4: de feiten voor de Scheepvaartverkeerswet (is het een verkeersteken?). -/
  scheepvaart : Option Wetgeving.Scheepvaartverkeerswet.Voorwerp := none
  /-- Lid 4: het water en het voorwerp in de termen van het Binnenvaartpolitiereglement. -/
  binnenvaart : Option (Vaarwater × Samenloop.Voorwerpfeit) := none
  /-- Lid 4: het kabelwerk, voor de Telecommunicatiewet. -/
  kabelwerk : Option Wetgeving.Telecommunicatiewet.Kabelwerk := none

/-- APV 5:24 lid 4, tweede route: Wetboek van Strafrecht, Scheepvaartverkeerswet,
Binnenvaartpolitiereglement of Telecommunicatiewet voorziet in de situatie. -/
@[artikel "5:24" 4]
def art5_24_lid4_voorzien (s : Art5_24_Situatie) : Bool :=
  s.strafrecht.voorziet || s.scheepvaart.any Wetgeving.Scheepvaartverkeerswet.art5_voorziet ||
    s.binnenvaart.any
      (fun (w, v) => Samenloop.art7_01_voorzietVoorwerp w v) ||
    s.kabelwerk.any Wetgeving.Telecommunicatiewet.art5_4_voorziet

/-- APV 5:24 lid 4. -/
@[artikel "5:24" 4]
def art5_24_lid4_uitgezonderd (s : Art5_24_Situatie) : Bool :=
  s.beperkingengebied.regelsWaterstaatswerk || art5_24_lid4_voorzien s

/-- APV 5:24 lid 1 en 4: overtreding. Er is geen ontheffing. -/
@[artikel "5:24" 1]
def art5_24_lid1_overtreding (s : Art5_24_Situatie) : Bool :=
  s.plaatsenAanbrengenOfHebben && !s.vaartuig && decide (H1.art1_1_openbaarWater s.water) &&
    s.gevaarOfBelemmering && !art5_24_lid4_uitgezonderd s

/-- Openbaar water: bevaarbaar voor het publiek. -/
def voorbeeldOpenbaarWater : H1.Plaats := { water := true, bevaarbaarVoorPubliek := true }

/-- Een activiteit in het beperkingengebied van een rijkswater, zonder eigen regel in het Bal. -/
def voorbeeldRijkswater : Beperkingengebiedactiviteit :=
  { rijkswater := some ⟨true, true, .oppervlaktewaterGeenKanaal, .andere, false⟩ }

/-- Een voorwerp in het beperkingengebied van een waterstaatswerk van het waterschap. -/
def voorbeeldWaterschapswater : Beperkingengebiedactiviteit :=
  { waterschapswater := some ⟨true, .voorwerp, false⟩ }

/-- Een onveilige steiger in gemeentelijk openbaar water. -/
@[artikel "5:24"]
def art5_24_voorbeeldSteiger : Art5_24_Situatie :=
  { water := voorbeeldOpenbaarWater, gevaarOfBelemmering := true
    scheepvaart := some ⟨{ openVoorScheepvaart := true, beheerder := .gemeente }, false⟩
    binnenvaart := some (⟨true, true, none⟩, .vastVoorwerp) }

/-- Het verbod geldt voor de steiger. Het wijkt als hij de vaarweg zonder verlof verspert (art. 427
onder 6° Sr), als het voorwerp een verkeersteken is of drijft en de scheepvaart
belemmert, en in het beperkingengebied van het waterschap. -/
example :
    let s := art5_24_voorbeeldSteiger
    let teken : Wetgeving.Scheepvaartverkeerswet.Voorwerp :=
      ⟨{ openVoorScheepvaart := true, beheerder := .gemeente }, true⟩
    art5_24_lid1_overtreding s = true ∧
    art5_24_lid1_overtreding { s with strafrecht := { versperring := some ⟨true, true, false⟩ } } =
      false ∧
    art5_24_lid1_overtreding { s with scheepvaart := some teken } = false ∧
    art5_24_lid1_overtreding
      { s with binnenvaart := some (⟨true, true, none⟩, .drijvendVoorwerp true) } = false ∧
    art5_24_lid1_overtreding { s with beperkingengebied := voorbeeldWaterschapswater } = false := by
  decide

/-- Een telecomkabel door openbaar water valt onder de Telecommunicatiewet, een
waterleiding niet. -/
example :
    let k : Wetgeving.Telecommunicatiewet.Kabelwerk :=
      { netwerk := { openbareDiensten := true }, voorwerp := .geleidingsdraden, handeling := .aanleg
        grond := .water true, aanbieder := true }
    let s := art5_24_voorbeeldSteiger
    art5_24_lid1_overtreding { s with kabelwerk := some k } = false ∧
    art5_24_lid1_overtreding { s with kabelwerk := some { k with voorwerp := .ander } } = true := by
  decide

/-- APV 5:24 lid 4: kabelwerk waarvoor de Telecommunicatieverordening Nissewaard een meldtermijn geeft,
valt niet onder het verbod. -/
theorem art5_24_lid4_telecommunicatieverordening (s : Art5_24_Situatie)
    (w : Wetgeving.TelecommunicatieverordeningNissewaard.Werkzaamheid)
    (hs : s.kabelwerk = some w.werk)
    (h : (Wetgeving.TelecommunicatieverordeningNissewaard.art3_meldtermijn w).isSome = true) :
    art5_24_lid1_overtreding s = false := by
  rw [Wetgeving.TelecommunicatieverordeningNissewaard.art3_meldtermijn_iff] at h
  simp [art5_24_lid1_overtreding, art5_24_lid4_uitgezonderd, art5_24_lid4_voorzien, hs, h]

/-- APV 5:24 lid 3: inhoud van de melding ("in ieder geval"). -/
@[artikel "5:24" 3]
structure Art5_24_Melding where
  naam : Option String
  adres : Option String
  contactgegevens : Option String
  /-- Beschrijving van aard en omvang van het voorwerp. -/
  beschrijving : Option String
  /-- Dag waarop de melding is gedaan. -/
  dag : Dag
  ontvanger : Bestuursorgaan := .college
  deriving Repr

/-- APV 5:24 lid 3: de melding bevat de verplichte gegevens. -/
@[artikel "5:24" 3]
def art5_24_lid3_volledig (m : Art5_24_Melding) : Bool :=
  m.naam.isSome && m.adres.isSome && m.contactgegevens.isSome && m.beschrijving.isSome

/-- **Elk gegeven moet in de melding staan**: zonder naam, adres, contactgegevens of beschrijving is zij niet volledig. -/
theorem art5_24_lid3_elkGegeven (m : Art5_24_Melding) :
    art5_24_lid3_volledig { m with naam := none } = false ∧ art5_24_lid3_volledig { m with adres := none } = false ∧
    art5_24_lid3_volledig { m with contactgegevens := none } = false ∧ art5_24_lid3_volledig { m with beschrijving := none } = false := by
  simp [art5_24_lid3_volledig]

/-- APV 5:24 lid 2: een steiger, meerpaal of ander voorwerp met een permanent karakter wordt
"uiterlijk twee weken tevoren" gemeld. **Interpretatie:** `meldingsdag + 14 ≤ plaatsingsdag`. De
Algemene termijnenwet verlengt een teruggerekende termijn niet (art. 1 lid 2). -/
@[artikel "5:24" 2]
def art5_24_lid2_tijdig (m : Art5_24_Melding) (plaatsingsdag : Dag) : Bool :=
  decide (m.dag + weken 2 ≤ plaatsingsdag)

/-- Een voorgenomen plaatsing op, in of boven water. -/
@[artikel "5:24"]
structure Art5_24_Plaatsing where
  water : H1.Plaats
  /-- Een steiger, een meerpaal of een ander voorwerp met een permanent karakter (open norm). -/
  permanentKarakter : Bool
  dag : Dag

/-- APV 5:24 lid 2: deze plaatsing moet worden gemeld. Lid 4 zondert alleen "het verbod" uit; de
meldplicht geldt dus ook waar het verbod wijkt. -/
@[artikel "5:24" 2]
def art5_24_lid2_meldplichtig (p : Art5_24_Plaatsing) : Bool :=
  p.permanentKarakter && decide (H1.art1_1_openbaarWater p.water)

/-- APV 5:24 lid 2 en 3: de plaatsing is niet meldplichtig, of tijdig en volledig bij het college
gemeld. -/
@[artikel "5:24"]
def art5_24_meldplichtNageleefd (p : Art5_24_Plaatsing) (m : Option Art5_24_Melding) : Bool :=
  !art5_24_lid2_meldplichtig p || m.any fun m =>
    m.ontvanger == .college && art5_24_lid2_tijdig m p.dag && art5_24_lid3_volledig m

/-- Een melding heft het verbod van lid 1 niet op: de onveilige steiger is op tijd en volledig
gemeld, en toch verboden. Zonder melding is ook lid 2 overtreden, behalve in een vijver die geen
openbaar water is. -/
theorem art5_24_melding_heft_verbod_niet_op :
    let m : Art5_24_Melding := ⟨some "A", some "B", some "C", some "steiger", 0, .college⟩
    let p : Art5_24_Plaatsing := ⟨art5_24_voorbeeldSteiger.water, true, 14⟩
    art5_24_meldplichtNageleefd p (some m) = true ∧
      art5_24_lid1_overtreding art5_24_voorbeeldSteiger = true ∧
      art5_24_meldplichtNageleefd p none = false ∧
      art5_24_meldplichtNageleefd { p with water := { water := true } } none = true := by decide

/-- Voor een steiger op vrijdag 23 februari 2024 is een melding op 9 februari op tijd, een dag later
niet meer. -/
example :
    let m : Art5_24_Melding :=
      ⟨some "A", some "B", some "C", some "steiger", voorbeelddag.nr, .college⟩
    let d := (⟨2024, 2, 23⟩ : Datum).nr
    art5_24_lid2_tijdig m d = true ∧ art5_24_lid2_tijdig { m with dag := m.dag + 1 } d = false := by
  decide +kernel

/-! ## APV 5:25 Ligplaats vaartuigen -/

/-- Feiten bij APV 5:25. -/
@[artikel "5:25"]
structure Art5_25_Situatie where
  /-- Met een vaartuig een ligplaats innemen of hebben, of er een beschikbaar stellen. -/
  ligplaats : Bool := true
  water : H1.Plaats
  /-- De aanduiding van het gedeelte van het water in een besluit van het college of een plan. -/
  locatie : Locatie
  dag : Dag
  /-- Lid 3: ligging en aard, voor de regels bij een waterstaatswerk. -/
  beperkingengebied : Beperkingengebiedactiviteit := {}
  /-- Lid 3: de constructie van het vaartuig, voor het Besluit bouwwerken leefomgeving. -/
  object : Option Wetgeving.BesluitBouwwerkenLeefomgeving.DrijvendObject := none
  /-- Lid 3: het deel van het omgevingsplan dat per plaats verschilt (op te zoeken in het
  Omgevingsloket). Zonder standaardwaarde: `{}` betekent dat er geen lokale regels zijn. -/
  plan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie
  /-- Lid 3: een handeling met afvalstoffen, voor de Wet milieubeheer. -/
  afval : Option Wetgeving.WetMilieubeheer.Situatie := none
  /-- Lid 3: de feiten voor het Binnenvaartpolitiereglement. -/
  binnenvaart : Option Samenloop.Ligplaatsfeiten := none

/-- APV 5:25 lid 3, tweede route. Met "het overige bepaalde bij of krachtens de Omgevingswet" komt
hier alleen het omgevingsplan in beeld: een planregel die voor deze plaats iets over de ligplaats
bepaalt. De bruidsschat stelt op het water niets over ligplaatsen. -/
@[artikel "5:25" 3]
def art5_25_lid3_voorzien (s : Art5_25_Situatie) : Bool :=
  s.object.any Wetgeving.BesluitBouwwerkenLeefomgeving.vaartuig_voorziet ||
    planVoorzietOpWater s.plan s.dag s.locatie ||
    s.afval.any (Wetgeving.WetMilieubeheer.voorziet .februari2024) ||
    s.binnenvaart.any Samenloop.art7_02_voorzietLigplaats

/-- APV 5:25 lid 3. -/
@[artikel "5:25" 3]
def art5_25_lid3_uitgezonderd (s : Art5_25_Situatie) : Bool :=
  s.beperkingengebied.regelsWaterstaatswerk || art5_25_lid3_voorzien s

/-- APV 5:25 lid 1 en 3: overtreding. Er is geen ontheffing. Een aanwijzingsbesluit is niet
gevonden; de besluiten zijn invoer (`[]`: er is geen verbod). -/
@[artikel "5:25" 1]
def art5_25_lid1_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_25_Situatie) : Bool :=
  s.ligplaats && decide (H1.art1_1_openbaarWater s.water) &&
    aangewezenOp besluiten s.locatie s.dag && !art5_25_lid3_uitgezonderd s

/-- APV 5:25 lid 2: het college kan nadere regels en beperkingen stellen voor ligplaatsen op
**niet** aangewezen gedeelten. Zulke regels zijn niet gevonden. -/
@[artikel "5:25" 2]
def art5_25_lid2_nadereRegelsMogelijk (besluiten : List Aanwijzingsbesluit)
    (s : Art5_25_Situatie) : Bool :=
  s.ligplaats && decide (H1.art1_1_openbaarWater s.water) &&
    !aangewezenOp besluiten s.locatie s.dag

/-- APV 5:25 lid 2 onder a en lid 4. -/
inductive Ligplaatsbelang where
  | openbareOrde | volksgezondheid | veiligheid | milieuhygiene | uiterlijkAanzien
  deriving DecidableEq, Repr

/-- APV 5:25 lid 2 onder a–b. -/
inductive Ligplaatsregel where
  | nadereRegel (belang : Ligplaatsbelang)
  | beperkingNaarSoort | beperkingNaarAantal

/-- APV 5:25 lid 2. -/
@[artikel "5:25" 2]
def art5_25_lid2_magRegelen (orgaan : Bestuursorgaan) (besluiten : List Aanwijzingsbesluit)
    (s : Art5_25_Situatie) (_regel : Ligplaatsregel) : Bool :=
  orgaan == .college && art5_25_lid2_nadereRegelsMogelijk besluiten s

/-- APV 5:25 leden 4–5. -/
inductive Ligplaatsaanwijzing where
  | innemen | veranderen | gebruiken
  deriving DecidableEq, Repr

/-- APV 5:25 lid 4. De aanwijzing richt zich tot de rechthebbende (APV 1:1) op het vaartuig. -/
@[artikel "5:25" 4]
def art5_25_lid4_magAanwijzen {Persoon Vaartuig : Type} [DecidableEq Persoon]
    [DecidableEq Vaartuig] (orgaan : Bestuursorgaan)
    (rechten : List (H1.Zeggenschap Persoon Vaartuig)) (persoon : Persoon) (vaartuig : Vaartuig)
    (_onderwerp : Ligplaatsaanwijzing) (_belang : Ligplaatsbelang) : Bool :=
  orgaan == .college && decide (H1.art1_1_rechthebbende rechten persoon vaartuig)

/-- APV 5:25 lid 5: een rechthebbende op een vaartuig moet gegeven aanwijzingen opvolgen. De lijst
bevat per aanwijzing van het college of die is opgevolgd. -/
@[artikel "5:25" 5]
def art5_25_lid5_overtreding {Persoon Vaartuig : Type} [DecidableEq Persoon] [DecidableEq Vaartuig]
    (rechten : List (H1.Zeggenschap Persoon Vaartuig)) (persoon : Persoon) (vaartuig : Vaartuig)
    (opgevolgd : List Bool) : Bool :=
  decide (H1.art1_1_rechthebbende rechten persoon vaartuig) && !opgevolgd.all id

/-- Lid 1 (verbod) en lid 2 (nadere regels) hebben gescheiden werkingsgebieden: op een
aangewezen gedeelte geldt het verbod, elders kunnen nadere regels gelden, nooit beide. -/
theorem art5_25_lid1_lid2_disjunct (b : List Aanwijzingsbesluit) (s : Art5_25_Situatie) :
    !(art5_25_lid1_overtreding b s && art5_25_lid2_nadereRegelsMogelijk b s) = true := by
  cases h : aangewezenOp b s.locatie s.dag <;>
    simp [art5_25_lid1_overtreding, art5_25_lid2_nadereRegelsMogelijk, h]

/-- Voor een ligplaats zonder afvalstoffen voorziet de Wet milieubeheer nooit: die verwijzing in
lid 3 heeft voor het innemen van een ligplaats zelf geen betekenis. -/
theorem art5_25_wm_alleen_afval (s : Wetgeving.WetMilieubeheer.Situatie)
    (h : Wetgeving.WetMilieubeheer.art1_1_afvalstof s.voorwerp = false) :
    Wetgeving.WetMilieubeheer.voorziet .februari2024 s = false :=
  Wetgeving.WetMilieubeheer.geenAfvalstof_voorzietNiet _ _ h

/-- Een plezierjacht in een gemeentelijke haven. -/
@[artikel "5:25"]
def art5_25_voorbeeldJacht : Art5_25_Situatie :=
  { water := voorbeeldOpenbaarWater, locatie := "haven", dag := voorbeelddag.nr, plan := {}
    binnenvaart := some { water := ⟨true, true, none⟩ } }

/-- Een woonboot die niet meer vaart: een bouwwerk (zie `art5_25_varend_en_liggend_woonschip`). -/
def voorbeeldWoonboot : Wetgeving.BesluitBouwwerkenLeefomgeving.DrijvendObject :=
  { constructie :=
      { constructieVanEnigeOmvang := true, vindtSteunInOfOpGrond := true
        bedoeldOmTerPlaatseTeFunctioneren := true, schipGebruiktVoorVerblijf := true
        bestemdVoorVaart := true, gebruiktVoorVaart := false }
    woonfunctie := true, uitSchipOntstaan := true }

/-- Zonder aanwijzingsbesluit is niets verboden. Met een besluit is de ligplaats van het jacht
verboden, maar niet die van een woonboot (Bbl), niet op de Oude Maas (BPR 9.03), niet in
een rijkswater (Bal) en niet waar een bestemmingsplan ligplaatsen regelt. -/
theorem art5_25_aanwijzingEnUitzonderingen :
    let b : Aanwijzingsbesluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["haven"] }
    let s := art5_25_voorbeeldJacht
    let oudeMaas : Samenloop.Ligplaatsfeiten :=
      { water := ⟨true, true, none⟩, ligging := some ⟨true, Samenloop.NissewaardWater.oudeMaas.bijlagen⟩ }
    let plan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie :=
      { besluiten :=
          [⟨.bestemmingsplan, [⟨"verzonnen", (· == "haven"), .verbod fun _ => true⟩], 0⟩] }
    art5_25_lid1_overtreding [] s = false ∧
    art5_25_lid1_overtreding [b] s = true ∧
    art5_25_lid1_overtreding [b] { s with object := some voorbeeldWoonboot } = false ∧
    art5_25_lid1_overtreding [b] { s with binnenvaart := some oudeMaas } = false ∧
    art5_25_lid1_overtreding [b] { s with beperkingengebied := voorbeeldRijkswater } = false ∧
    art5_25_lid1_overtreding [b] { s with plan := plan } = false := by
  decide +kernel

/-- **Een aangewezen gedeelte van het Spui: het BPR laat een klein schip vrij, maar het Bal houdt de APV toch tegen.** Wijst het college een stuk van het
Spui aan, dan kan APV 5:25 daar alleen een klein schip buiten het vaarwater raken; voor een groot schip geldt art. 9.03 BPR. Binnen het beperkingengebied
van het rijkswater wijkt de APV ook voor dat kleine schip, omdat het Besluit activiteiten leefomgeving daar regels stelt. -/
theorem art5_25_kleinSchipOpSpui (b : List Aanwijzingsbesluit) (klein inBeperkingengebied : Bool)
    (h : aangewezenOp b "Spui" voorbeelddag.nr = true) :
    art5_25_lid1_overtreding b
      { water := voorbeeldOpenbaarWater, locatie := "Spui", dag := voorbeelddag.nr, plan := {}
        beperkingengebied := if inBeperkingengebied then voorbeeldRijkswater else {}
        binnenvaart := some { water := ⟨true, true, none⟩, ligging := some ⟨true, Samenloop.NissewaardWater.spui.bijlagen⟩
                              kleinSchip := klein, veiligBuitenVaarwater := true } } = (klein && !inBeperkingengebied) := by
  have hu : ∀ k r : Bool, art5_25_lid3_uitgezonderd
      { water := voorbeeldOpenbaarWater, locatie := "Spui", dag := voorbeelddag.nr, plan := {}
        beperkingengebied := if r then voorbeeldRijkswater else {}
        binnenvaart := some { water := ⟨true, true, none⟩, ligging := some ⟨true, Samenloop.NissewaardWater.spui.bijlagen⟩
                              kleinSchip := k, veiligBuitenVaarwater := true } } = !(k && !r) := by decide +kernel
  have hw : decide (H1.art1_1_openbaarWater voorbeeldOpenbaarWater) = true := by decide
  simp only [art5_25_lid1_overtreding, hu, h, hw, Bool.not_not, Bool.true_and]

/-! ## APV 5:28 Beschadigen van waterstaatswerken -/

/-- APV 5:28 lid 1. -/
inductive GemeentelijkWaterwerk where
  | openbaarWater | haven | dijk | wal | kade | trekpad | beschoeiing | oeverbegroeiing
  | brug | zet | duiker | pomp | waterleiding | gording | aanlegpaal | stootpaal | baken | sluis
  deriving DecidableEq, Repr

/-- Beschadiging in de termen van het Binnenvaartpolitiereglement. -/
@[artikel "5:28"]
structure Art5_28_Binnenvaart where
  water : Vaarwater
  /-- Door een schip, drijvend voorwerp of drijvende inrichting. -/
  doorSchip : Bool
  beschadigd : Samenloop.Beschadigd

/-- Feiten bij APV 5:28. -/
@[artikel "5:28"]
structure Art5_28_Situatie where
  werk : Option GemeentelijkWaterwerk
  /-- Schade toebrengen aan, of de toestand veranderen van, het werk. -/
  schadeOfVerandering : Bool := true
  /-- Het werk is bij de gemeente in beheer (een feit; de APV wijst geen beheerder aan). -/
  gemeentelijkBeheer : Bool := true
  /-- Lid 2: de gedraging met opzet of schuld, voor het Wetboek van Strafrecht. -/
  strafrecht : Wetgeving.WetboekVanStrafrecht.Situatie := {}
  /-- Lid 2: de feiten voor het Binnenvaartpolitiereglement. -/
  binnenvaart : Option Art5_28_Binnenvaart := none
  /-- Lid 2: de feiten voor de Zuid-Hollandse Omgevingsverordening (vaarwegen en wegen). -/
  beperkingengebied : Beperkingengebiedactiviteit := {}

/-- APV 5:28 lid 2. -/
@[artikel "5:28" 2]
def art5_28_lid2_voorzien (s : Art5_28_Situatie) : Bool :=
  s.strafrecht.voorziet ||
    s.binnenvaart.any (fun b => Samenloop.art1_13_voorzietBeschadiging
      b.water b.doorSchip b.beschadigd) ||
    s.beperkingengebied.provincialeRegels

/-- APV 5:28 lid 1 en 2. Geen ontheffing. -/
@[artikel "5:28"]
def art5_28_overtreding (s : Art5_28_Situatie) : Bool :=
  s.werk.isSome && s.schadeOfVerandering && s.gemeentelijkBeheer && !art5_28_lid2_voorzien s

/-- Schade aan een aanlegpaal van de gemeente, met de gegeven schuldvorm. -/
@[artikel "5:28"]
def art5_28_voorbeeldAanlegpaal (vorm : Wetgeving.WetboekVanStrafrecht.Schuld) :
    Art5_28_Situatie :=
  { werk := some .aanlegpaal
    strafrecht :=
      { aantasting := some ⟨.beschadigen, { werkOpenbaarVerkeer := true, vanEenAnder := true },
          vorm, true, {}⟩ } }

/-- **Wat er van 5:28 overblijft.** Opzettelijke vernieling is al strafbaar (art. 350 Sr), dus dan
wijkt de APV. Voor schade door onachtzaamheid zonder verkeersgevaar geldt zij wel. -/
theorem art5_28_opzet_en_schuld :
    art5_28_overtreding (art5_28_voorbeeldAanlegpaal .opzet) = false ∧
      art5_28_overtreding (art5_28_voorbeeldAanlegpaal .schuld) = true := by decide

/-- Een schip dat een baken raakt, valt onder het BPR; raakt het een brug, dan geldt 5:28. -/
example :
    let s (w : GemeentelijkWaterwerk) (b : Samenloop.Beschadigd) :
        Art5_28_Situatie :=
      { werk := some w, binnenvaart := some ⟨⟨true, true, none⟩, true, b⟩ }
    art5_28_overtreding (s .baken .verkeersteken) = false ∧
      art5_28_overtreding (s .brug .kunstwerk) = true := by decide

/-! ## APV 5:29 Reddingsmiddelen -/

/-- APV 5:29: verboden een reddingsmiddel voor een ander doel te gebruiken of voor dadelijk
gebruik ongeschikt te maken. -/
@[artikel "5:29"]
def art5_29_overtreding (reddingsmiddel anderDoel ongeschiktGemaakt : Bool) : Bool :=
  reddingsmiddel && (anderDoel || ongeschiktGemaakt)

/-! ## APV 5:30 Veiligheid op het water -/

/-- Feiten bij APV 5:30. -/
@[artikel "5:30"]
structure Art5_30_Situatie where
  water : H1.Plaats
  baderOfZwemmer : Bool := true
  /-- Het scheepvaartverkeer **kan** hinder of gevaar ondervinden (feitelijke hinder is niet
  nodig). -/
  kanHinderOfGevaar : Bool
  /-- Lid 2: het water en het zwemgedrag, voor art. 8.08 Binnenvaartpolitiereglement. -/
  binnenvaart : Option (Vaarwater × Wetgeving.Binnenvaartpolitiereglement.Art8_08_Feiten) := none
  /-- Lid 2: ligging, voor de Omgevingsverordening en het Bal. -/
  beperkingengebied : Beperkingengebiedactiviteit := {}
  /-- Lid 2: de plaats en het lokale deel van het omgevingsplan (krachtens de Omgevingswet). Zonder
  standaardwaarde: `{}` betekent dat er geen lokale regels zijn. -/
  locatie : Locatie
  dag : Dag
  plan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie

/-- APV 5:30 lid 2. Het omgevingsplan telt mee, anders dan bij 5:20 en 5:24: dit lid gaat over elke
"situatie" waarin krachtens de Omgevingswet is voorzien, niet alleen over beperkingengebieden. Zie
`regelsRijkOfProvincie` voor de waterschapsverordening, die dit lid niet noemt. -/
@[artikel "5:30" 2]
def art5_30_lid2_voorzien (s : Art5_30_Situatie) : Bool :=
  s.binnenvaart.any (fun (w, f) => Samenloop.art8_08_voorziet w f) ||
    s.beperkingengebied.regelsRijkOfProvincie || planVoorzietOpWater s.plan s.dag s.locatie

/-- APV 5:30 lid 1 en 2. -/
@[artikel "5:30"]
def art5_30_overtreding (s : Art5_30_Situatie) : Bool :=
  s.baderOfZwemmer && decide (H1.art1_1_openbaarWater s.water) && s.kanHinderOfGevaar &&
    !art5_30_lid2_voorzien s

/-- Is het gedrag al een overtreding van BPR 8.08 op water waar dat geldt, dan is APV 5:30 niet van
toepassing. -/
theorem art5_30_wijkt_voor_bpr8_08 (s : Art5_30_Situatie) (w : Vaarwater)
    (f : Wetgeving.Binnenvaartpolitiereglement.Art8_08_Feiten) (hs : s.binnenvaart = some (w, f))
    (h : Samenloop.art8_08_voorziet w f = true) :
    art5_30_overtreding s = false := by
  simp [art5_30_overtreding, art5_30_lid2_voorzien, hs, h]

/-- Een zwemmer in de haven valt onder het BPR; in een plas die niet voor de scheepvaart openstaat
geldt 5:30. In het beperkingengebied van een rijkswater wijkt 5:30 voor het Bal. In dat van het
waterschap niet: lid 2 noemt de waterschapsverordening niet. -/
example :
    let f : Wetgeving.Binnenvaartpolitiereglement.Art8_08_Feiten :=
      { zwemmenOfWatersport := true, plaatsen := [.haven] }
    let s (open_ : Bool) : Art5_30_Situatie :=
      { water := voorbeeldOpenbaarWater, kanHinderOfGevaar := true
        locatie := "plas", dag := voorbeelddag.nr, plan := {}
        binnenvaart := some (⟨true, open_, none⟩, f) }
    art5_30_overtreding (s true) = false ∧ art5_30_overtreding (s false) = true ∧
    art5_30_overtreding { s false with beperkingengebied := voorbeeldRijkswater } = false ∧
    art5_30_overtreding { s false with beperkingengebied := voorbeeldWaterschapswater } = true := by
  decide +kernel

/-! ## APV 5:31 Overlast van vaartuigen -/

/-- APV 5:31: wat iemand met een vaartuig doet. -/
inductive Vaartuighandeling where
  | vasthouden | erOpKlimmen | erOpOfInBegevenOfBevinden
  /-- Lid 2. -/
  | losmaken
  deriving DecidableEq, Repr

/-- Feiten bij APV 5:31. Dat het om een vaartuig gaat, is een feit: de APV omschrijft het niet. -/
@[artikel "5:31"]
structure Art5_31_Situatie where
  /-- Het water waarin of (lid 2) waaraan het vaartuig ligt. -/
  water : H1.Plaats
  /-- Het vaartuig ligt in het water, niet alleen eraan (bijvoorbeeld op de oever). -/
  inHetWater : Bool := true
  handeling : Vaartuighandeling
  /-- Open norm. -/
  redelijkDoel : Bool := false
  /-- Het recht dat hij op het vaartuig heeft. -/
  recht : Option Wetgeving.BurgerlijkWetboek.Recht := none
  /-- Lid 2: een andere bevoegdheid, zoals toestemming of een hulpdienst in nood. De APV zegt niet
  waaruit de bevoegdheid volgt. -/
  andersBevoegd : Bool := false

/-- APV 5:31 lid 1: zonder redelijk doel aan of op een vaartuig in openbaar water. -/
@[artikel "5:31" 1]
def art5_31_lid1_overtreding (s : Art5_31_Situatie) : Bool :=
  decide (H1.art1_1_openbaarWater s.water) && s.inHetWater && s.handeling != .losmaken &&
    !s.redelijkDoel

/-- APV 5:31 lid 2: bevoegd is in elk geval wie krachtens een recht zeggenschap over het vaartuig
heeft (BW, zoals bij de rechthebbende van 1:1). Een vaartuig is een roerende zaak. -/
@[artikel "5:31" 2]
def art5_31_lid2_bevoegd (s : Art5_31_Situatie) : Bool :=
  s.andersBevoegd ||
    s.recht.any fun r => (Wetgeving.BurgerlijkWetboek.rechtsgrondVanZeggenschap r {}).isSome

/-- APV 5:31 lid 2: onbevoegd losmaken van een vaartuig "in of aan een openbaar water". -/
@[artikel "5:31" 2]
def art5_31_lid2_overtreding (s : Art5_31_Situatie) : Bool :=
  decide (H1.art1_1_openbaarWater s.water) && s.handeling == .losmaken && !art5_31_lid2_bevoegd s

/-- De eigenaar of huurder die de boot losmaakt, overtreedt lid 2 niet; een pandhouder of een
vreemde wel. In een sloot die geen openbaar water is, geldt het artikel niet. -/
example :
    let s : Art5_31_Situatie := { water := voorbeeldOpenbaarWater, handeling := .losmaken }
    art5_31_lid2_overtreding s = true ∧
    art5_31_lid2_overtreding { s with recht := some .eigendom } = false ∧
    art5_31_lid2_overtreding { s with recht := some .huur } = false ∧
    art5_31_lid2_overtreding { s with recht := some .pand } = true ∧
    art5_31_lid2_overtreding { s with water := { water := true } } = false := by decide

/-- Lid 1 geldt alleen in het water; een boot op de kade beklimmen valt erbuiten. -/
example :
    let s : Art5_31_Situatie := { water := voorbeeldOpenbaarWater, handeling := .erOpKlimmen }
    art5_31_lid1_overtreding s = true ∧
    art5_31_lid1_overtreding { s with redelijkDoel := true } = false ∧
    art5_31_lid1_overtreding { s with inHetWater := false } = false := by decide

end Wetgeving.APVNissewaard2020.H5
