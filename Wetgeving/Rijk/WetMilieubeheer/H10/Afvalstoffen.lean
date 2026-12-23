/-!
# Wet milieubeheer, art. 1.1 en hoofdstuk 10: afvalstoffen (31 december 2023 en 9 februari 2024)

Bronnen: BWBR0003245, toestand 6 december 2023 (`BWBR0003245_2023-12-06_0.xml`, geldend op 31
december 2023) en toestand 1 januari 2024 (`BWBR0003245_2024-01-01_0.xml`, geldend op 9 februari
2024). <https://wetten.overheid.nl/BWBR0003245/2024-02-09>

Gemodelleerd: het begrip afvalstof (art. 1.1 lid 1, 6 en 8), de zorgplicht en verboden van
art. 10.1, het stort- en verbrandingsverbod van art. 10.2 en de ontheffing van art. 10.63.

De APV laat enkele verboden wijken voor "situaties waarin wordt voorzien door de Wet milieubeheer"
(2:29 lid 9, 2:73a lid 5, 2:73b lid 3, 5:5 lid 2, 5:25 lid 3). Beide teksten bevatten geen regel over
sluitings- of openingstijden, carbid, ligplaatsen innemen of voertuigwrakken als zodanig. In die
situaties voorziet de wet dus alleen via de afvalregels: `voorziet`.
-/

namespace Wetgeving.WetMilieubeheer

/-- De twee teksten die de APV nodig heeft. -/
inductive Tekst where
  | december2023
  | februari2024
  deriving DecidableEq, Repr

/-! ## Afvalstof (art. 1.1) -/

/-- Feiten over een stof, mengsel of voorwerp. -/
structure Voorwerp where
  /-- De houder "zich ontdoet, voornemens is zich te ontdoen of zich moet ontdoen". -/
  ontdoet : Bool := false
  voornemensTeOntdoen : Bool := false
  moetOntdoen : Bool := false
  /-- Lid 6: resultaat van een productieproces dat er niet in de eerste plaats voor is bedoeld, en
  aan alle voorwaarden a–d is voldaan. -/
  bijproduct : Bool := false
  /-- Lid 8: na recycling of andere nuttige toepassing is aan alle voorwaarden a–d voldaan. -/
  eindeAfvalstatus : Bool := false
  /-- Afkomstig uit een particulier huishouden. -/
  uitHuishouden : Bool := false
  /-- Eigenschap uit bijlage III bij de kaderrichtlijn afvalstoffen. -/
  gevaarlijkeEigenschap : Bool := false
  /-- Ingezameld bestanddeel dat als gevaarlijke afvalstof is aangewezen. -/
  ingezameldAlsGevaarlijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1 lid 1, "afvalstoffen", met lid 6 en 8. In beide teksten gelijk. -/
def art1_1_afvalstof (v : Voorwerp) : Bool :=
  (v.ontdoet || v.voornemensTeOntdoen || v.moetOntdoen) && !v.bijproduct && !v.eindeAfvalstatus

/-- Art. 1.1 lid 1, "huishoudelijke afvalstoffen". -/
def art1_1_huishoudelijk (v : Voorwerp) : Bool :=
  art1_1_afvalstof v && v.uitHuishouden && !v.ingezameldAlsGevaarlijk

/-- Art. 1.1 lid 1, "gevaarlijke afvalstof". -/
def art1_1_gevaarlijk (v : Voorwerp) : Bool :=
  art1_1_afvalstof v && v.gevaarlijkeEigenschap

/-- Art. 1.1 lid 1, "bedrijfsafvalstoffen": de rest. -/
def art1_1_bedrijfsafval (v : Voorwerp) : Bool :=
  art1_1_afvalstof v && !art1_1_huishoudelijk v && !art1_1_gevaarlijk v

/-! ## Handelingen met afvalstoffen (hoofdstuk 10) -/

/-- Wat er met het voorwerp gebeurt. -/
inductive Handeling where
  | storten
  | opOfInBodemBrengen
  | verbranden
  /-- Inzamelen, bewaren, vervoeren, verhandelen en ander beheer (art. 10.1 lid 4). -/
  | anderBeheer
  /-- Iets nalaten met betrekking tot het voorwerp, zoals het laten staan. -/
  | nalaten
  deriving DecidableEq, Repr

/-- De drie handelingen van art. 10.2 lid 1. -/
def Handeling.vanArt10_2 : Handeling → Bool
  | .storten | .opOfInBodemBrengen | .verbranden => true
  | _ => false

/-- Feiten over een handeling (of nalaten) met betrekking tot een voorwerp. -/
structure Situatie where
  voorwerp : Voorwerp
  handeling : Handeling
  /-- 2023: binnen een inrichting (`art1_1_lid4_inrichting`). -/
  binnenInrichting : Bool := false
  /-- 2024: art. 10.2 lid 4, afgegeven of ingezamelde huishoudelijke afvalstoffen. -/
  afgegevenOfIngezameld : Bool := false
  /-- Art. 10.1: er (kunnen) nadelige gevolgen voor het milieu ontstaan. -/
  nadeligeGevolgen : Bool := false
  /-- Art. 10.1: dat weet de betrokkene of had deze redelijkerwijs kunnen weten. -/
  wistOfKonWeten : Bool := false
  /-- Art. 10.1 lid 2: bij de betrokkene ontstaan de afvalstoffen. -/
  bijBetrokkeneOntstaan : Bool := false
  /-- Art. 10.1 lid 3: bedrijfsmatig of alsof. -/
  bedrijfsmatig : Bool := false
  /-- Art. 10.1 lid 5: uitdrukkelijk toegestaan bij of krachtens de genoemde wetten. -/
  uitdrukkelijkToegestaan : Bool := false
  /-- Art. 10.2 lid 2: vrijstelling bij AMvB. -/
  vrijstelling : Bool := false
  /-- Art. 10.63 lid 1 en 2: ontheffing voor deze handeling. -/
  ontheffing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10.1 lid 1: de zorgplicht geldt (maatregelen nemen of nalaten). -/
def art10_1_lid1_zorgplicht (s : Situatie) : Bool :=
  art1_1_afvalstof s.voorwerp && s.nadeligeGevolgen && s.wistOfKonWeten

/-- Art. 10.1 lid 2, 3 en 5: verboden handeling of nalaten. -/
def art10_1_verboden (s : Situatie) : Bool :=
  art10_1_lid1_zorgplicht s && !s.uitdrukkelijkToegestaan &&
    (s.bijBetrokkeneOntstaan || (s.bedrijfsmatig && s.handeling != .nalaten))

/-- Art. 10.2 lid 1 (2024: met lid 4): de handeling valt onder het verbod, afgezien van vrijstelling
en ontheffing.

* 2023: zich van **afvalstoffen** ontdoen door ze **buiten een inrichting** te storten, op of in de
  bodem te brengen of te verbranden;
* 2024: **huishoudelijke** afvalstoffen storten, op of in de bodem brengen of verbranden. -/
def art10_2_lid1_bereik (t : Tekst) (s : Situatie) : Bool :=
  s.handeling.vanArt10_2 &&
    match t with
    | .december2023 => art1_1_afvalstof s.voorwerp && !s.binnenInrichting
    | .februari2024 => art1_1_huishoudelijk s.voorwerp && !s.afgegevenOfIngezameld

/-- Art. 10.2 lid 1 en 2 met art. 10.63. Ontheffing kan niet voor gevaarlijke afvalstoffen. -/
def art10_2_verboden (t : Tekst) (s : Situatie) : Bool :=
  art10_2_lid1_bereik t s && !s.vrijstelling &&
    !(s.ontheffing && !art1_1_gevaarlijk s.voorwerp)

/-- Wie de ontheffing van art. 10.2 verleent. -/
inductive Ontheffingsorgaan where
  | burgemeesterEnWethouders | gedeputeerdeStaten
  deriving DecidableEq, Repr

/-- Art. 10.63 lid 1 (verbranden) en lid 2 (storten, bodem); `none` als er geen verbod is. -/
def art10_63_orgaan : Handeling → Option Ontheffingsorgaan
  | .verbranden => some .burgemeesterEnWethouders
  | .storten | .opOfInBodemBrengen => some .gedeputeerdeStaten
  | _ => none

/-- Koppelpunt: de Wet milieubeheer voorziet in de situatie als art. 10.1 of 10.2 erop ziet.

**Interpretatie:** "voorzien" vraagt een regel die de situatie bestrijkt; of die regel ook is
overtreden, doet er niet toe. Een vrijstelling of ontheffing is dus ook voorzien. -/
def voorziet (t : Tekst) (s : Situatie) : Bool :=
  art10_1_lid1_zorgplicht s || art10_2_lid1_bereik t s

/-! ## Gevolgen voor de APV -/

/-- Zonder afvalstof voorziet de wet niet. Dat geldt voor het openhouden van een horecabedrijf
(2:29), het bij zich hebben van carbid voor gebruik (2:73a/b) en het innemen van een ligplaats
(5:25). -/
theorem geenAfvalstof_voorzietNiet (t : Tekst) (s : Situatie)
    (h : art1_1_afvalstof s.voorwerp = false) : voorziet t s = false := by
  cases t <;> simp [voorziet, art10_1_lid1_zorgplicht, art10_2_lid1_bereik, art1_1_huishoudelijk, h]

/-- APV 5:5: een wrak waarvan de houder zich wil ontdoen, lekt olie. De wet voorziet erin, en het
APV-verbod wijkt. -/
example : voorziet .december2023
    { voorwerp := { voornemensTeOntdoen := true }, handeling := .nalaten,
      nadeligeGevolgen := true, wistOfKonWeten := true } = true := by decide

/-- APV 5:5: een verwaarloosde auto die de eigenaar wil houden en opknappen, is geen afvalstof. -/
example : voorziet .december2023
    { voorwerp := {}, handeling := .nalaten, nadeligeGevolgen := true, wistOfKonWeten := true } =
      false := by decide

/-- APV 5:34: tuinafval verbranden buiten een inrichting is in beide teksten verboden. -/
example (t : Tekst) : art10_2_verboden t
    { voorwerp := { ontdoet := true, uitHuishouden := true }, handeling := .verbranden } = true := by
  cases t <;> decide

/-- **Verschil tussen de teksten:** bedrijfsafval buiten een inrichting verbranden valt in 2023 onder
art. 10.2, in 2024 niet meer (het verbod betreft dan alleen huishoudelijke afvalstoffen). -/
theorem bedrijfsafval_verbranden :
    let s : Situatie := { voorwerp := { ontdoet := true }, handeling := .verbranden }
    art1_1_bedrijfsafval s.voorwerp = true ∧ art10_2_verboden .december2023 s = true ∧
      art10_2_verboden .februari2024 s = false := by decide

/-- Omgekeerd: huishoudelijk afval **binnen** een inrichting verbranden valt pas in 2024 onder
art. 10.2 lid 1. -/
theorem huishoudelijk_binnenInrichting :
    let s : Situatie := { voorwerp := { ontdoet := true, uitHuishouden := true },
                          handeling := .verbranden, binnenInrichting := true }
    art10_2_verboden .december2023 s = false ∧ art10_2_verboden .februari2024 s = true := by decide

/-- Voor gevaarlijke afvalstoffen helpt een ontheffing niet. -/
theorem ontheffing_gevaarlijk (t : Tekst) (s : Situatie) (hv : s.vrijstelling = false)
    (hg : art1_1_gevaarlijk s.voorwerp = true) :
    art10_2_verboden t s = art10_2_lid1_bereik t s := by
  simp [art10_2_verboden, hv, hg]

end Wetgeving.WetMilieubeheer
