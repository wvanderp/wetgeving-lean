import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Verdachte

/-!
# Wetboek van Strafvordering, Boek 1, titel III: de raadsman (art. 28 lid 1 en 37–48)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Art. 5 lid 2 Wet tijdelijk huisverbod verklaart art. 28 lid 1, 37, 38 lid 1–3, 43 lid 2–3 en 44 van overeenkomstige toepassing.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 28 lid 1: het recht op bijstand door een raadsman. -/
@[artikel "28" 1]
def art28_lid1_rechtOpBijstand : Bool := true

/-- Art. 37: wie als raadsman wordt toegelaten. -/
@[artikel "37"]
inductive Art37_Hoedanigheid where
  /-- Lid 1: advocaat op het tableau van de Nederlandse orde van advocaten. -/
  | ingeschrevenAdvocaat
  /-- Lid 2: persoon van art. 16b of 16h Advocatenwet; `samenwerkend`: met een in Nederland ingeschreven
  advocaat overeenkomstig art. 16e of 16j van die wet. -/
  | buitenlandseAdvocaat (samenwerkend : Bool)
  | anders
  deriving DecidableEq, Repr

@[artikel "37"]
def art37_toegelaten : Art37_Hoedanigheid → Bool
  | .ingeschrevenAdvocaat => true
  | .buitenlandseAdvocaat samenwerkend => samenwerkend
  | .anders => false

/-- Art. 38 lid 1–3: wie de raadsman kiest. -/
@[artikel "38"]
inductive Art38_Kiezer where
  | zelf
  | wettigeVertegenwoordiger
  /-- Lid 3: echtgenoot, geregistreerde partner of meest gerede verwant tot en met de vierde graad. -/
  | partnerOfVerwant
  deriving DecidableEq, Repr

/-- Art. 38 lid 1–3: partner of verwant mag alleen kiezen als de betrokkene zijn wil niet kan uiten en
geen wettige vertegenwoordiger heeft. -/
@[artikel "38"]
def art38_magKiezen (verhinderdWilTeUiten heeftVertegenwoordiger : Bool) : Art38_Kiezer → Bool
  | .zelf => true
  | .wettigeVertegenwoordiger => heeftVertegenwoordiger
  | .partnerOfVerwant => verhinderdWilTeUiten && !heeftVertegenwoordiger

/-- Art. 43 lid 2 en 3: wat een aangewezen raadsman aan een ander kan overlaten. -/
@[artikel "43"]
inductive Art43_Overlaten where
  /-- Lid 2: waarneming van bepaalde verrichtingen. -/
  | waarneming
  /-- Lid 3: overdracht van de zaak. -/
  | overdracht
  deriving DecidableEq, Repr

/-- Art. 43 lid 3: alleen een overdracht moet worden gemeld. -/
@[artikel "43" 3]
def art43_meldingVereist : Art43_Overlaten → Bool
  | .waarneming => false
  | .overdracht => true

/-- Art. 44 lid 1 en 3: er komt een andere raadsman als de aangewezen raadsman verhinderd is zonder dat
hij in waarneming heeft voorzien, of op verzoek van hem of de betrokkene. Lid 1: "zo nodig"; lid 3:
"kan". -/
@[artikel "44"]
def art44_anderAanwijzen (verhinderd waarnemingGeregeld nodig verzoek : Bool) : Bool :=
  (verhinderd && !waarnemingGeregeld && nodig) || verzoek

/-- Art. 44 lid 1, 2 en 4: wie de vervanger regelt. Blijkt de verhindering pas op de terechtzitting, dan gelast de voorzitter de
aanwijzing; de raad voor rechtsbijstand wijst altijd aan. -/
@[artikel "44" 2, artikel "44" 4]
def art44_lastVoorzitter (verhinderd blijktOpTerechtzitting : Bool) : Bool := verhinderd && blijktOpTerechtzitting

/-! ## Art. 38 lid 4–7: de gekozen raadsman -/

/-- Art. 38 lid 4: een raadsman die door een ander is gekozen, treedt terug zodra de verdachte er zelf een kiest. -/
@[artikel "38" 4]
def art38_lid4_treedtTerug (gekozenDoor : Art38_Kiezer) (verdachteKoosZelf : Bool) : Bool :=
  gekozenDoor != .zelf && verdachteKoosZelf

/-- Aan wie het optreden van een raadsman wordt gemeld (art. 38 lid 5 en 6, 40 lid 2 en 43 lid 1). -/
inductive Kennisgevingsadres where
  | hulpofficier | officier | rechterCommissaris | raadVoorRechtsbijstand | vervangenRaadsman | raadsman | verdachte
  deriving DecidableEq, Repr

/-- Art. 38 lid 5 en 6: wie een gekozen raadsman inlicht. De rechter-commissaris alleen als hij onderzoek verricht op grond van
art. 181–183. -/
@[artikel "38" 5, artikel "38" 6]
def art38_kennisgeving (rechterCommissarisOnderzoekt vervangtEerdere : Bool) : List Kennisgevingsadres :=
  [.hulpofficier, .officier] ++ (if rechterCommissarisOnderzoekt then [.rechterCommissaris] else []) ++
    if vervangtEerdere then [.raadVoorRechtsbijstand, .vervangenRaadsman] else []

/-- Art. 38 lid 7: het werk van de vervangen raadsman eindigt door de kennisgeving aan de raad voor rechtsbijstand, niet door de
keuze zelf. -/
@[artikel "38" 7]
def art38_lid7_eindigt (kennisgegevenAanRaad : Bool) : Bool := kennisgegevenAanRaad

/-! ## Art. 39–43: de aangewezen raadsman -/

/-- Waarom de raad voor rechtsbijstand een raadsman aanwijst (art. 39–41 en 47). -/
@[artikel "39", artikel "40", artikel "41", artikel "47"]
inductive Aanwijzingsgrond where
  /-- Art. 39 lid 1: na de kennisgeving van art. 28b lid 1 of 2. -/
  | kennisgevingAanhouding
  /-- Art. 39 lid 1: in verzekering gesteld, zonder eerdere aanwijzing. -/
  | inverzekeringstelling
  /-- Art. 40 lid 1 onder a: bewaring of gevangenneming bevolen, of gevorderd terwijl hij niet in verzekering is gesteld. -/
  | bewaringOfGevangenneming
  /-- Art. 40 lid 1 onder b: hoger beroep in een zaak met een bevel tot voorlopige hechtenis. -/
  | hogerBeroepMetVoorlopigeHechtenis
  /-- Art. 41 lid 1: op verzoek, bij een andere vrijheidsbeneming terwijl de vervolging loopt. `duurSchaadtNiet`: hij wordt door
  de duur niet in zijn verdediging geschaad. -/
  | andereVrijheidsbeneming (vervolgingAangevangen duurSchaadtNiet : Bool)
  /-- Art. 41 lid 2: in vrijheid, zaak op zitting aanhangig, en de voorzitter acht bijstand nodig. -/
  | lastVoorzitter
  /-- Art. 47: het verkeer met zijn raadsman is beperkt (art. 46); de voorzitter van de rechtbank wijst aan. -/
  | verkeerBeperkt
  deriving DecidableEq, Repr

/-- Art. 40 lid 1 onder a. -/
@[artikel "40" 1]
def art40_a (bevolen gevorderd inVerzekeringGesteld : Bool) : Bool := bevolen || (gevorderd && !inVerzekeringGesteld)

/-- Art. 39–41 en 47: wordt een raadsman aangewezen? Behalve bij art. 47 alleen als de verdachte er geen heeft. De verdachte kan
een voorkeur noemen (art. 39 lid 2). -/
@[artikel "39" 1, artikel "39" 2, artikel "40" 1, artikel "40" 2, artikel "41" 1, artikel "41" 2, artikel "47" 1]
def Aanwijzingsgrond.aanwijzen (g : Aanwijzingsgrond) (heeftRaadsman verzoek : Bool) : Bool :=
  match g with
  | .verkeerBeperkt => true
  | .andereVrijheidsbeneming vervolging schaadtNiet => !heeftRaadsman && verzoek && vervolging && !schaadtNiet
  | _ => !heeftRaadsman

/-- Hoe lang een aanwijzing geldt. -/
inductive Aanwijzingsduur where
  /-- Art. 39 lid 4: tot het einde van het ophouden voor onderzoek of de (verlengde) inverzekeringstelling. -/
  | totEindePolitiefase
  /-- Art. 42 lid 1: de hele aanleg. -/
  | heleAanleg
  /-- Art. 47 lid 2: zolang het bevel van art. 46 geldt, en alleen voor zover het verkeer is beperkt. -/
  | zolangBeperkt
  deriving DecidableEq, Repr

/-- Art. 39 lid 4, 42 en 47 lid 2: de duur per grond. Het hoger beroep van de officier tegen een geweigerde bewaring valt nog
onder art. 39 (lid 3). -/
@[artikel "39" 3, artikel "39" 4, artikel "42" 1, artikel "42" 2, artikel "47" 2]
def Aanwijzingsgrond.duur : Aanwijzingsgrond → Aanwijzingsduur
  | .kennisgevingAanhouding | .inverzekeringstelling => .totEindePolitiefase
  | .verkeerBeperkt => .zolangBeperkt
  | _ => .heleAanleg

/-- **Tussen inverzekeringstelling en bewaring kan de verdachte zonder raadsman zitten.** De aanwijzing van art. 39 eindigt met de
inverzekeringstelling. Een nieuwe volgt voor wie in verzekering zat pas als de bewaring is *bevolen*; de vordering alleen is niet
genoeg (art. 40 lid 1 onder a). -/
theorem art40_vorderingNietGenoeg :
    Aanwijzingsgrond.inverzekeringstelling.duur = .totEindePolitiefase ∧ art40_a false true true = false ∧
    art40_a false true false = true := by decide

/-- Art. 43 lid 1: aan wie elke aanwijzing onverwijld wordt gemeld. -/
@[artikel "43" 1]
def art43_kennisgeving (rechterCommissarisOnderzoekt : Bool) : List Kennisgevingsadres :=
  [.hulpofficier, .officier, .raadsman, .verdachte] ++ if rechterCommissarisOnderzoekt then [.rechterCommissaris] else []

/-! ## Art. 45–48: vrij verkeer en stukken -/

/-- Een bevel dat het verkeer tussen raadsman en verdachte beperkt (art. 46). -/
@[artikel "46"]
structure Verkeersbevel where
  gegeven : Dag
  /-- Lid 1: ernstig vermoeden, uit bepaalde omstandigheden, dat het verkeer de verdachte iets bekend maakt waarvan hij tijdelijk
  onkundig moet blijven, of wordt misbruikt om de waarheidsvinding te belemmeren. -/
  ernstigVermoeden : Bool
  /-- Lid 2: omstandigheden omschreven en schriftelijk aan raadsman en verdachte meegedeeld. -/
  omschrevenEnMeegedeeld : Bool
  /-- Lid 2: de duur in dagen waarvoor het is gegeven. -/
  duur : Nat
  /-- Lid 3: onverwijld aan de rechtbank voorgelegd; `opgeheven`: de rechtbank hief het op. -/
  voorgelegd : Bool := true
  opgeheven : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 46 lid 2: ten hoogste zes dagen. De Algemene termijnenwet verlengt die niet (art. 135a lid 1, naar de strekking
gelezen; zij sluit termijnen van vrijheidsbeperking zelf niet uit). -/
@[artikel "46" 2]
def art46_maximumDagen : Nat := 6

/-- Art. 46: beperkt het bevel het verkeer op dag `op`? Het bevel eindigt in elk geval met de betekening van de dagvaarding in
eerste aanleg (lid 4). -/
@[artikel "46" 1, artikel "46" 2, artikel "46" 3, artikel "46" 4]
def Verkeersbevel.geldt (b : Verkeersbevel) (op : Dag) (dagvaardingBetekend : Option Dag) : Bool :=
  b.ernstigVermoeden && b.omschrevenEnMeegedeeld && b.voorgelegd && decide (b.gegeven ≤ op) &&
    decide (op < b.gegeven + min b.duur art46_maximumDagen) && b.opgeheven.all (fun d => decide (op < d)) &&
    dagvaardingBetekend.all fun d => decide (op < d)

/-- Eén bevel beperkt het verkeer nooit langer dan zes dagen. De officier kan wel "telkens" een nieuw bevel geven (lid 1); het
aantal begrenst de wet niet. -/
theorem Verkeersbevel.hoogstensZesDagen (b : Verkeersbevel) (op : Dag) (d : Option Dag) (h : b.geldt op d = true) :
    op < b.gegeven + 6 := by
  simp only [Verkeersbevel.geldt, Bool.and_eq_true, decide_eq_true_eq] at h
  have h' : op < b.gegeven + min b.duur 6 := h.1.1.2
  exact Nat.lt_of_lt_of_le h' (Nat.add_le_add_left (Nat.min_le_right _ _) _)

/-- Art. 45: mag de raadsman de gedetineerde verdachte alleen spreken en ongelezen brieven wisselen? Het onderzoek mag er niet
door worden opgehouden. -/
@[artikel "45"]
def art45_vrijVerkeer (beperkt onderzoekOpgehouden : Bool) : Bool := !beperkt && !onderzoekOpgehouden

/-- Art. 48: de raadsman heeft dezelfde bevoegdheid tot kennisneming en afschrift als de verdachte (art. 30–34), en krijgt
onverwijld afschrift van wat de verdachte ontvangt, tenzij art. 32 lid 2 dat beperkt. -/
@[artikel "48"]
def art48_raadsmanAfschrift (terKennisVerdachteGebracht beperkt32 : Bool) : Bool := terKennisVerdachteGebracht && !beperkt32

end Wetgeving.WetboekVanStrafvordering
