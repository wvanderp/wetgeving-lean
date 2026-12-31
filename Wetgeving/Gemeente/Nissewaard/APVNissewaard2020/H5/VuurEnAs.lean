import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen
import Wetgeving.Rijk.WetMilieubeheer.H01.Inrichting
import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen
import Wetgeving.Rijk.WetOpDeLijkbezorging.H04.As
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Grondwaterbescherming

/-!
# Vuur stoken en incidentele asverstrooiing (5:34–5:37)

Wat afval, een inrichting of as is, en of het Wetboek van Strafrecht of de provinciale verordening
in het vuur voorziet, volgt uit de feiten via die regelingen zelf.
-/

namespace Wetgeving.APVNissewaard2020.H5

/-- APV 5:34 lid 2. -/
inductive Vuurgebruik where
  | verlichting | sfeervuur | kokenBakkenBraden | overig
  deriving DecidableEq, Repr

/-- APV 5:34 leden 1–3 en 5. -/
@[artikel "5:34"]
structure Art5_34_Situatie where
  openlucht : Bool := true
  /-- Wat er brandt, voor het begrip afvalstof van de Wet milieubeheer. -/
  brandstof : Wetgeving.WetMilieubeheer.Voorwerp := {}
  /-- De bedrijvigheid waarbinnen het vuur brandt, voor het begrip inrichting; `none`: geen. -/
  bedrijvigheid : Option Wetgeving.WetMilieubeheer.Bedrijvigheid := none
  /-- Vuur aanleggen, stoken of hebben, anders dan door afvalstoffen te verbranden. -/
  anderszinsVuurAanleggenStokenOfHebben : Bool := false
  gebruik : Vuurgebruik := .overig
  /-- Lid 2: gevaar, overlast of hinder voor de omgeving (open norm). -/
  gevaarOverlastOfHinder : Bool := false
  /-- Lid 3: ontheffing van het college. -/
  ontheffing : Bool := false
  /-- Lid 5: de feiten voor art. 429 onder 1° Sr (vuur bij gebouwen of goederen). -/
  strafrecht429Onder1 : Wetgeving.WetboekVanStrafrecht.Art429_Onder1 := ⟨none, false⟩
  /-- Lid 5: de feiten voor art. 429 onder 3° Sr (gevaar voor natuurbrand). -/
  strafrecht429Onder3 : Wetgeving.WetboekVanStrafrecht.Art429_Onder3 := ⟨false, false⟩
  /-- Lid 5: het grondwaterbeschermingsgebied waarin het vuur brandt, volgens de provinciale
  kaart. -/
  grondwatergebied : Option Wetgeving.ZuidHollandseOmgevingsverordening.Grondwatergebied := none

/-- Er worden afvalstoffen verbrand (Wet milieubeheer art. 1.1). -/
def Art5_34_Situatie.afvalVerbranden (s : Art5_34_Situatie) : Bool :=
  Wetgeving.WetMilieubeheer.art1_1_afvalstof s.brandstof

/-- APV 5:34 lid 1: binnen een inrichting in de zin van de Wet milieubeheer zoals die luidde op
31 december 2023. **Interpretatie:** een aangewezen inrichting (art. 1.1 lid 4), het begrip waarmee
die wet zelf werkt. -/
def Art5_34_Situatie.binnenInrichting (s : Art5_34_Situatie) : Bool :=
  s.bedrijvigheid.any Wetgeving.WetMilieubeheer.art1_1_lid4_inrichting

/-- APV 5:34 lid 2. De tekst noemt de afvalvoorwaarde uitdrukkelijk bij sfeervuren. -/
@[artikel "5:34" 2]
def art5_34_lid2_uitgezonderd (s : Art5_34_Situatie) : Bool :=
  !s.gevaarOverlastOfHinder &&
    (s.gebruik == .verlichting || (s.gebruik == .sfeervuur && !s.afvalVerbranden) ||
      s.gebruik == .kokenBakkenBraden)

/-- APV 5:34 lid 3. -/
@[artikel "5:34" 3]
def art5_34_lid3_ontheffingsorgaan : Bestuursorgaan := .college

/-- APV 5:34 lid 4. De bescherming van flora en fauna is een aanvullende,
discretionaire weigeringsgrond. -/
@[artikel "5:34" 4]
def art5_34_lid4_magWeigeren (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (beschermingFloraEnFauna : Bool) : Prop :=
  beschermingFloraEnFauna = true ∨ H1.Art1_8_Grond a o

/-- APV 5:34 lid 5: art. 429 onder 1° of 3° Sr is vervuld, of de Omgevingsverordening regelt het
verbranden van afval in dit gebied (art. 3.50). Over ander vuur stelt die verordening niets. -/
@[artikel "5:34" 5]
def art5_34_lid5_voorzien (s : Art5_34_Situatie) : Bool :=
  Wetgeving.WetboekVanStrafrecht.art429_onder1_vervuld s.strafrecht429Onder1 ||
    Wetgeving.WetboekVanStrafrecht.art429_onder3_vervuld s.strafrecht429Onder3 ||
    (s.afvalVerbranden && Wetgeving.ZuidHollandseOmgevingsverordening.art3_37_art3_50_aangewezen
      s.grondwatergebied .afvalVerbranden)

/-- APV 5:34 leden 1–3 en 5. -/
@[artikel "5:34"]
def art5_34_overtreding (s : Art5_34_Situatie) : Bool :=
  s.openlucht &&
    ((s.afvalVerbranden && !s.binnenInrichting) || s.anderszinsVuurAanleggenStokenOfHebben) &&
    !art5_34_lid2_uitgezonderd s && !s.ontheffing && !art5_34_lid5_voorzien s

/-- APV 5:34 lid 5: wie door gebrek aan omzichtigheid gevaar voor bos-, heide- of grasbrand
doet ontstaan, valt onder art. 429 onder 3° Sr; dan geldt het APV-verbod niet. -/
theorem art5_34_wijkt_voor_429_onder3 (s : Art5_34_Situatie)
    (h : s.strafrecht429Onder3 = ⟨true, true⟩) : art5_34_overtreding s = false := by
  simp [art5_34_overtreding, art5_34_lid5_voorzien, h,
    Wetgeving.WetboekVanStrafrecht.art429_onder3_vervuld]

/-- Huisvuil verbranden in de tuin: verboden, behalve in een waterwingebied, waar de provinciale
verordening het zelf verbiedt. Binnen een (aangewezen) inrichting valt afval verbranden buiten het
eerste deel van lid 1. Een schoon houtvuur in een vuurkorf is geen overtreding, met afval
erin wel. -/
example :
    let afval : Wetgeving.WetMilieubeheer.Voorwerp := { ontdoet := true, uitHuishouden := true }
    let cafe : Wetgeving.WetMilieubeheer.Bedrijvigheid :=
      { bedrijfsmatig := true, binnenBegrenzingPlegen := true
        kenmerken := { activiteiten := [.horeca none 0] } }
    let korf : Art5_34_Situatie :=
      { anderszinsVuurAanleggenStokenOfHebben := true, gebruik := .sfeervuur }
    art5_34_overtreding { brandstof := afval } = true ∧
    art5_34_overtreding { brandstof := afval, grondwatergebied := some .waterwingebied } = false ∧
    art5_34_overtreding { brandstof := afval, bedrijvigheid := some cafe } = false ∧
    art5_34_overtreding korf = false ∧
    art5_34_overtreding { korf with brandstof := afval } = true := by decide

/-- APV 5:35. De as en het terrein in de termen van de Wet op de lijkbezorging. -/
@[artikel "5:35"]
structure Art5_35_Verstrooiing where
  as : Wetgeving.WetOpDeLijkbezorging.As := { menselijkLijk := true, berging := .asbus }
  /-- De overledene of de nabestaanden hebben de plek gewenst (een feit). -/
  plekGewenstDoorOverledeneOfNabestaanden : Bool := true
  terrein : Wetgeving.WetOpDeLijkbezorging.Terrein :=
    { bestemdPermanent := false, vergunning := false }

/-- APV 5:35: as als bedoeld in de wet, op een gewenste plek buiten een permanent daartoe bestemd
terrein (art. 66b van die wet, dus met vergunning). -/
@[artikel "5:35"]
def art5_35_incidenteel (s : Art5_35_Verstrooiing) : Bool :=
  Wetgeving.WetOpDeLijkbezorging.asVolgensWet s.as && s.plekGewenstDoorOverledeneOfNabestaanden &&
    !Wetgeving.WetOpDeLijkbezorging.art66b_permanentTerrein s.terrein

/-- As van een huisdier valt buiten de definitie. Een strooiveld zonder vergunning van art. 66b is
geen permanent terrein. -/
example : art5_35_incidenteel {} = true ∧
    art5_35_incidenteel { as := { menselijkLijk := false, berging := .andersGeborgen } } = false ∧
    art5_35_incidenteel { terrein := { bestemdPermanent := true, vergunning := true } } = false ∧
    art5_35_incidenteel { terrein := { bestemdPermanent := true, vergunning := false } } =
      true := by decide

/-- APV 5:36 lid 1. Verharding, begraafplaats, crematoriumterrein en speelplek zijn feiten over de
strooiplek; de APV omschrijft ze niet. -/
@[artikel "5:36" 1]
structure Art5_36_Plaats where
  plaats : H1.Plaats
  verhard : Bool
  gemeentelijkeBegraafplaats : Bool
  crematoriumterrein : Bool
  speelplek : Bool

/-- APV 5:36 lid 1 onder a–c. -/
@[artikel "5:36" 1]
def art5_36_lid1_verbodenPlaats (p : Art5_36_Plaats) : Bool :=
  (p.verhard && decide (H1.art1_1_openbarePlaats p.plaats)) ||
    p.gemeentelijkeBegraafplaats || p.crematoriumterrein || p.speelplek

/-- **Elke genoemde plek is op zichzelf verboden**: een begraafplaats, een crematoriumterrein, een speelplek of een verhard deel van een
openbare plaats. Verharding op eigen terrein niet. -/
theorem art5_36_lid1_elkePlek (p : H1.Plaats) :
    art5_36_lid1_verbodenPlaats ⟨p, false, true, false, false⟩ = true ∧ art5_36_lid1_verbodenPlaats ⟨p, false, false, true, false⟩ = true ∧
    art5_36_lid1_verbodenPlaats ⟨p, false, false, false, true⟩ = true ∧ art5_36_lid1_verbodenPlaats ⟨p, false, false, false, false⟩ = false ∧
    (art5_36_lid1_verbodenPlaats ⟨p, true, false, false, false⟩ = true ↔ H1.art1_1_openbarePlaats p) := by
  simp [art5_36_lid1_verbodenPlaats]

/-- APV 5:36 lid 2: een geldig tijdelijk verbod. Het college wijst de plaats aan voor een bepaalde
termijn, dus met een einddatum. Zo'n besluit is niet gevonden; de besluiten zijn invoer. -/
@[artikel "5:36" 2]
def art5_36_lid2_tijdelijkVerbod (besluiten : List Aanwijzingsbesluit) (l : Locatie) (d : Dag) :
    Bool :=
  aangewezenOp (besluiten.filter fun b => b.looptijd.totEnMet.isSome) l d

/-- Wie de ontheffing van lid 3 vraagt, in de termen van de Wet op de lijkbezorging. -/
@[artikel "5:36"]
structure Art5_36_Verzoeker where
  nabestaande : Bool
  /-- De asbus is aan deze persoon ter beschikking gesteld, of deze liet de as uit het buitenland
  bergen (art. 59, 60 en 63). -/
  asbusTerBeschikkingOfUitBuitenland : Bool
  deriving DecidableEq, Repr

/-- APV 5:36 lid 3. Het verzoek komt van de nabestaande die voor de asbus zorgt. "Bijzondere
omstandigheden" is een open norm. -/
@[artikel "5:36" 3]
def art5_36_lid3_magOntheffen (orgaan : Bestuursorgaan) (p : Art5_36_Plaats)
    (v : Art5_36_Verzoeker) (as : Wetgeving.WetOpDeLijkbezorging.As)
    (bijzondereOmstandigheden : Bool) : Bool :=
  orgaan == .college && art5_36_lid1_verbodenPlaats p &&
    !p.gemeentelijkeBegraafplaats && !p.crematoriumterrein &&
    Wetgeving.WetOpDeLijkbezorging.zorgdragendeNabestaande v.nabestaande
      v.asbusTerBeschikkingOfUitBuitenland as && bijzondereOmstandigheden

/-- **Bevinding:** voor as die op verzoek anders is geborgen, zoals in een sieraad (art. 58 lid 3
van de wet), is geen ontheffing mogelijk: lid 3 kent alleen de nabestaande die voor de asbus
zorgt. -/
theorem art5_36_lid3_alleen_asbus (o : Bestuursorgaan) (p : Art5_36_Plaats)
    (v : Art5_36_Verzoeker) (as : Wetgeving.WetOpDeLijkbezorging.As) (b : Bool)
    (h : as.berging = .andersGeborgen) : art5_36_lid3_magOntheffen o p v as b = false := by
  simp [art5_36_lid3_magOntheffen, Wetgeving.WetOpDeLijkbezorging.zorgdragendeNabestaande, h]

/-- APV 5:36 leden 1–3. Een ontheffing kan het verbod van lid 1 opheffen, niet op begraafplaatsen en
crematoriumterreinen. -/
@[artikel "5:36"]
def art5_36_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_35_Verstrooiing)
    (p : Art5_36_Plaats) (l : Locatie) (dag : Dag) (ontheffing : Bool) : Bool :=
  art5_35_incidenteel s &&
    (if art5_36_lid1_verbodenPlaats p then
      p.gemeentelijkeBegraafplaats || p.crematoriumterrein || !ontheffing
    else art5_36_lid2_tijdelijkVerbod besluiten l dag)

/-- APV 5:36 lid 4. -/
@[artikel "5:36" 4]
def art5_36_lid4_fictie : H1.LexSilentio := { artikel := .welVanToepassing }

/-- APV 5:37. Hinder of overlast voor derden door de verstrooiing vormt een zelfstandig verbod. -/
@[artikel "5:37"]
def art5_37_overtreding (s : Art5_35_Verstrooiing) (hinderOfOverlastDerden : Bool) : Bool :=
  art5_35_incidenteel s && hinderOfOverlastDerden

/-- Op een begraafplaats blijft verstrooien verboden, ook met ontheffing. Op het strand geldt alleen
een tijdelijk verbod van het college, zolang het duurt; een besluit zonder einddatum telt niet. -/
example :
    let begraafplaats : Art5_36_Plaats := ⟨{}, false, true, false, false⟩
    let strand : Art5_36_Plaats := ⟨{}, false, false, false, false⟩
    let b (tot : Option Datum) : Aanwijzingsbesluit :=
      { looptijd := ⟨⟨2024, 2, 1⟩, tot⟩, locaties := ["strand"] }
    art5_36_overtreding [] {} begraafplaats "begraafplaats" voorbeelddag.nr true = true ∧
    art5_36_overtreding [] {} strand "strand" voorbeelddag.nr false = false ∧
    art5_36_overtreding [b (some ⟨2024, 2, 29⟩)] {} strand "strand" voorbeelddag.nr false = true ∧
    art5_36_overtreding [b (some ⟨2024, 2, 8⟩)] {} strand "strand" voorbeelddag.nr false = false ∧
    art5_36_overtreding [b none] {} strand "strand" voorbeelddag.nr false = false := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H5
