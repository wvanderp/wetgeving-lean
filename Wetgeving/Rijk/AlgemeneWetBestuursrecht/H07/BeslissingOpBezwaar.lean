import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Behandeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Horen

/-!
# Awb, hoofdstuk 7: heroverweging, motivering, bekendmaking en adviescommissie

Bron: BWBR0005537, toestand 2026-12-17. Art. 7:11–7:14a.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- De beslissing op bezwaar (art. 7:11). -/
@[artikel "7:11"]
inductive BeslissingOpBezwaar where
  | nietOntvankelijk
  /-- Het besluit blijft in stand. -/
  | ongegrond
  /-- Lid 2: het besluit wordt (deels) herroepen. `nieuwBesluit`: er komt een ander besluit voor in de plaats. -/
  | herroepen (nieuwBesluit : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:11: alleen een ontvankelijk bezwaar leidt tot heroverweging. Geeft die aanleiding, dan herroept het
bestuursorgaan het besluit en neemt het voor zover nodig een nieuw. -/
@[artikel "7:11" 1, artikel "7:11" 2]
def art7_11_beslissing (ontvankelijk aanleidingTotHerroeping nieuwBesluitNodig : Bool) : BeslissingOpBezwaar :=
  if !ontvankelijk then .nietOntvankelijk
  else if aanleidingTotHerroeping then .herroepen nieuwBesluitNodig
  else .ongegrond

/-- De motivering en bekendmaking van de beslissing (art. 7:12 en 7:26). -/
@[artikel "7:12", artikel "7:26"]
structure Beslissingsbericht where
  /-- Lid 1: een deugdelijke motivering, vermeld bij de bekendmaking. -/
  deugdelijkGemotiveerd : Bool
  /-- Lid 1: van horen is afgezien, en is de grond vermeld? -/
  nietGehoord : Bool := false
  grondNietHorenVermeld : Bool := false
  /-- Toegezonden of uitgereikt aan degenen tot wie de beslissing is gericht. -/
  toegezonden : Bool
  /-- Het bestreden besluit was niet tot belanghebbenden gericht, zoals een algemene regel. -/
  nietGericht : Bool := false
  /-- De beslissing is op dezelfde wijze bekendgemaakt als het bestreden besluit. -/
  opZelfdeWijze : Bool := false
  /-- Het bestreden besluit blijft in stand. -/
  inStandGelaten : Bool := false
  /-- Zo spoedig mogelijk mededeling aan de anderen die daar recht op hebben. -/
  mededeling : Bool
  /-- Bij de mededeling: rechtsmiddelverwijzing (art. 6:23) en de dag van bekendmaking. -/
  verwijzing : Option Rechtsmiddelverwijzing := none
  dagBekendmakingVermeld : Bool := false
  deriving DecidableEq, Repr

/-- De motivering is in orde (art. 7:12 lid 1 en 7:26 lid 1). -/
@[artikel "7:12" 1, artikel "7:26" 1]
def Beslissingsbericht.motiveringInOrde (b : Beslissingsbericht) : Bool :=
  b.deugdelijkGemotiveerd && (!b.nietGehoord || b.grondNietHorenVermeld)

/-- De mededeling is in orde (art. 7:12 lid 3 en 4 en 7:26 lid 4 en 5). -/
@[artikel "7:12" 3, artikel "7:12" 4, artikel "7:26" 4, artikel "7:26" 5]
def Beslissingsbericht.mededelingInOrde (beroepOpen : Bool) (b : Beslissingsbericht) : Bool :=
  b.mededeling && art6_23_voldaan beroepOpen b.verwijzing && b.dagBekendmakingVermeld

/-- Art. 7:12 lid 2: in bezwaar wordt een beslissing over een niet-gericht besluit ook op dezelfde wijze bekendgemaakt,
tenzij het besluit in stand blijft. -/
@[artikel "7:12" 2]
def art7_12_lid2_bekendgemaakt (b : Beslissingsbericht) : Bool :=
  b.toegezonden && (!b.nietGericht || b.inStandGelaten || b.opZelfdeWijze)

/-- Wie een mededeling van de beslissing op bezwaar krijgt (art. 7:12 lid 3): belanghebbenden die in bezwaar of bij de
voorbereiding hun zienswijze gaven. -/
@[artikel "7:12" 3]
def art7_12_lid3_mededelingAan (gafZienswijzeInBezwaar gafZienswijzeBijVoorbereiding : Bool) : Bool :=
  gafZienswijzeInBezwaar || gafZienswijzeBijVoorbereiding

/-! ## De adviescommissie (art. 7:13) -/

/-- Een commissie die over het bezwaar adviseert (art. 7:13 lid 1). -/
@[artikel "7:13" 1]
structure Bezwaaradviescommissie where
  /-- a: een voorzitter en dit aantal andere leden. -/
  leden : Nat
  /-- b: de voorzitter hoort niet bij het bestuursorgaan en werkt niet onder zijn verantwoordelijkheid. -/
  voorzitterOnafhankelijk : Bool
  /-- c -/
  voldoetAanAndereEisen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:13 lid 1: alleen zo'n commissie geeft de langere beslistermijn van art. 7:10 lid 1. -/
@[artikel "7:13" 1]
def Bezwaaradviescommissie.voldoet (c : Bezwaaradviescommissie) : Bool :=
  decide (2 ≤ c.leden) && c.voorzitterOnafhankelijk && c.voldoetAanAndereEisen

/-- Een commissie met een ambtelijk voorzitter levert geen extra zes weken op. -/
theorem art7_13_ambtelijkVoorzitter (n : Nat) (e : Dag) :
    (beslistermijnBezwaar e (Bezwaaradviescommissie.voldoet ⟨n, false, true⟩)).weken_ = 6 := by
  simp [beslistermijnBezwaar, Bezwaaradviescommissie.voldoet]

/-- Wie namens de commissie hoort (art. 7:13 lid 3). -/
@[artikel "7:13" 3]
inductive Art7_13_Hoorder where
  | commissie
  /-- Opgedragen aan de voorzitter of een lid. `onafhankelijk`: hij hoort niet bij het bestuursorgaan. -/
  | opgedragen (onafhankelijk : Bool)
  deriving DecidableEq, Repr

@[artikel "7:13" 3]
def Art7_13_Hoorder.toegestaan : Art7_13_Hoorder → Bool
  | .commissie => true
  | .opgedragen onafhankelijk => onafhankelijk

/-- Beslissingen die bij een commissie van het bestuursorgaan overgaan (art. 7:13 lid 4). -/
@[artikel "7:13" 4]
inductive Art7_13_Beslissing where
  /-- Art. 7:4 lid 6. -/
  | geheimhouding
  /-- Art. 7:5 lid 2. -/
  | openbaarheid
  /-- Art. 7:3; een wettelijk voorschrift kan dit bij het bestuursorgaan laten. -/
  | afzienVanHoren
  deriving DecidableEq, Repr

/-- Art. 7:13 lid 4: de commissie beslist hierover. -/
@[artikel "7:13" 4]
def art7_13_lid4_commissieBeslist (afzienVanHorenAndersBepaald : Bool) : Art7_13_Beslissing → Bool
  | .geheimhouding | .openbaarheid => true
  | .afzienVanHoren => !afzienVanHorenAndersBepaald

/-- De procedure bij de commissie (art. 7:13 lid 2, 5, 6 en 7). -/
@[artikel "7:13"]
structure Art7_13_Procedure where
  /-- Lid 2: zo spoedig mogelijk meegedeeld aan de indiener. -/
  meegedeeld : Bool
  hoorder : Art7_13_Hoorder
  /-- Lid 5: een vertegenwoordiger van het bestuursorgaan is uitgenodigd om het standpunt toe te lichten. -/
  bestuursorgaanUitgenodigd : Bool
  /-- Lid 6: schriftelijk advies met een verslag van het horen. -/
  schriftelijkAdviesMetVerslag : Bool
  /-- Lid 7: de beslissing wijkt af; is de reden vermeld en het advies meegezonden? -/
  wijktAf : Bool := false
  redenVermeld : Bool := false
  adviesMeegezonden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:13 lid 7 en 7:26 lid 2: afwijken van het advies vraagt een reden en het advies als bijlage. -/
@[artikel "7:13" 7, artikel "7:26" 2]
def afwijkingAdviesInOrde (wijktAf redenVermeld adviesMeegezonden : Bool) : Bool :=
  !wijktAf || (redenVermeld && adviesMeegezonden)

@[artikel "7:13" 2, artikel "7:13" 3, artikel "7:13" 5, artikel "7:13" 6, artikel "7:13" 7]
def Art7_13_Procedure.voldoet (p : Art7_13_Procedure) : Bool :=
  p.meegedeeld && p.hoorder.toegestaan && p.bestuursorgaanUitgenodigd && p.schriftelijkAdviesMetVerslag &&
    afwijkingAdviesInOrde p.wijktAf p.redenVermeld p.adviesMeegezonden

/-! ## Uitgesloten bepalingen (art. 7:14, 7:14a, 7:27 en 7:27a) -/

/-- Bepalingen van hoofdstuk 2, 3 en 4 die art. 7:14 en 7:27 noemen. -/
@[artikel "7:14", artikel "7:27"]
inductive Art7_14_Bepaling where
  /-- Art. 2:24: een later begin van de behandeltermijn na interne doorgeleiding. -/
  | art2_24
  /-- Art. 3:6 lid 2: beslissen als een advies uitblijft. -/
  | art3_6_lid2
  | afdeling3_4
  | art3_41_tot_3_45
  /-- Art. 3:49: verwijzen naar een advies als motivering. -/
  | art3_49
  /-- De rest van afdeling 3.7. -/
  | overigAfdeling3_7
  /-- Art. 4:14 lid 1: mededeling dat de termijn niet wordt gehaald. -/
  | art4_14_lid1
  /-- Art. 4:15 lid 1 onder b, lid 2 onder b en c, lid 3 en lid 4: buitenlandse informatie, vertraging door de indiener,
  overmacht. -/
  | art4_15_lid1b_2bc_3_4
  /-- Paragraaf 4.1.3.2: dwangsom bij niet tijdig beslissen. -/
  | paragraaf4_1_3_2
  /-- De rest van titel 4.1, zoals het horen van art. 4:7 en 4:8 en de opschorting met instemming (art. 4:15 lid 2 onder
  a). -/
  | overigTitel4_1
  /-- Alles wat deze artikelen niet noemen, zoals de zorgvuldigheid van afdeling 3.2. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 7:14 en 7:27: geldt deze bepaling voor de beslissing op bezwaar of administratief beroep? -/
@[artikel "7:14", artikel "7:27"]
def art7_14_geldt : Art7_14_Bepaling → Bool
  | .art2_24 | .art3_6_lid2 | .afdeling3_4 | .art3_41_tot_3_45 | .overigAfdeling3_7 | .overigTitel4_1 => false
  | .art3_49 | .art4_14_lid1 | .art4_15_lid1b_2bc_3_4 | .paragraaf4_1_3_2 | .andere => true

/-- Art. 7:14a en 7:27a: maakt een ander dan de aanvrager bezwaar of beroep, dan kan ook de aanvrager een dwangsom
krijgen als de beslissing te laat komt. -/
@[artikel "7:14a", artikel "7:27a"]
def art7_14a_kanDwangsomKrijgen (isIndiener isAanvrager besluitOpAanvraag : Bool) : Bool :=
  isIndiener || (isAanvrager && besluitOpAanvraag)

end Wetgeving.Awb
