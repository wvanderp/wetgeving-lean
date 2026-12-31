import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H01.Begrippen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Omgevingswet
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan
import Wetgeving.Rijk.RegelingKabelvliegersEnKleineBallons.H01.Ballons
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Onderzoek.Hoofdstuk4
import Wetgeving.Gemeente.Nissewaard.CamperplaatsenNissewaard.H01.Camperplaatsen
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Consumentenvuurwerk
import Wetgeving.Rijk.WetMilieubeheer.H09.Vuurwerkverbod
import Wetgeving.Rijk.WetLuchtvaart.H01.Luchtvaartuig
import Wetgeving.Rijk.WetMilieubeheer.H01.Inrichting
import Wetgeving.Rijk.WetOpenbareManifestaties.H04.Voorziening
import Wetgeving.Rijk.Zondagswet.H01.Kalender
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Grondwaterbescherming
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Stiltegebieden

/-!
# Hoofdstuk 4, afdelingen 1 (rest) t/m 5 — hinder, verontreiniging, houtopstanden, ontsiering,
# kamperen (4:6 t/m 4:19)

Brontekst: `bron/tekst/H4.md`.

De meeste artikelen hier zijn verboden met een **open norm** ("geluidhinder", "gevaar voor de
veiligheid", "ernstige hinder"). Die oordelen zijn velden van een situatie (`Bool`): het
bestuursorgaan of de rechter stelt ze vast; de formalisering legt alleen de structuur vast
(README, conventie 3). Daardoor zijn alle verboden beslisbaar en toetsbaar met `decide`.

Of een andere regeling in de situatie voorziet, rekent die regeling zelf uit. Hier
staan alleen de feiten die zij daarvoor nodig heeft. Aanwijzingen van het college (4:7, 4:10 lid 3,
4:13 en 4:19) zijn besluiten als invoer: op de voorbeelddag is er geen gevonden
(`Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk4`). Voor 4:19 is er sinds 19 december 2025 een besluit
(`art4_19_besluit`).

Interpretatiekeuzes en bronverwijzingen staan in `BEVINDINGEN_H4.md`.
-/

namespace Wetgeving.APVNissewaard2020.H4

open Wetgeving.APVNissewaard2020
open Wetgeving.APVNissewaard2020.H5 (Aanwijzingsbesluit Locatie aangewezenOp)
open Wetgeving.WetMilieubeheer (Bedrijvigheid)
open Wetgeving.InvoeringsbesluitOmgevingswet (Activiteitfeiten)
open Wetgeving.APVNissewaard2020.Samenloop (kapstokTelt)

/-! ## Gedeelde begrippen voor dit bestand -/

/-- Mate van hinder. 4:6 eist dat hinder "wordt veroorzaakt"; 4:6a–4:6c laten ook genoeg zijn
dat hinder "kan worden veroorzaakt" / "kan ontstaan". -/
inductive Hinder where
  | geen
  /-- Hinder kan ontstaan (dreigend), maar is er (nog) niet. -/
  | mogelijk
  /-- Hinder wordt feitelijk veroorzaakt. -/
  | feitelijk
  deriving DecidableEq, Repr

/-- Hinder die feitelijk optreedt. -/
def Hinder.feitelijkBool : Hinder → Bool
  | .feitelijk => true
  | _ => false

/-- Hinder die optreedt of kan optreden. -/
def Hinder.minstensMogelijk : Hinder → Bool
  | .geen => false
  | _ => true

/-- "Buiten een inrichting" (4:6, 4:6a en 4:13): art. 1.1 lid 4 Wet milieubeheer op 31 december 2023,
net als `art4_1_inrichting`. `b` is de bedrijvigheid waarbinnen de handeling plaatsvindt; `none`: er
is er geen. -/
def buitenInrichting (b : Option Bedrijvigheid) : Bool :=
  !b.any Wetgeving.WetMilieubeheer.art1_1_lid4_inrichting

/-- Een café is een inrichting, een bed and breakfast voor zes personen niet. -/
def voorbeeldCafebedrijf : Bedrijvigheid :=
  { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
    kenmerken := { activiteiten := [.horeca none 0] } }
example : buitenInrichting (some voorbeeldCafebedrijf) = false ∧
    buitenInrichting (some { voorbeeldCafebedrijf with
      kenmerken := { activiteiten := [.horeca (some 6) 0] } }) = true ∧
    buitenInrichting none = true := by decide

/-- APV 4:6 lid 2, 4:6c lid 2 en 4:18 lid 3 wijzen het college aan voor ontheffingen. -/
@[artikel "4:6" 2]
def art4_6_lid2_ontheffingsorgaan : Bestuursorgaan := .college
@[artikel "4:6c" 2]
def art4_6c_lid2_ontheffingsorgaan : Bestuursorgaan := .college
@[artikel "4:18" 3]
def art4_18_lid3_ontheffingsorgaan : Bestuursorgaan := .college

/-! ## 4:6 Overige geluidhinder -/

/-- Vuurwerk dat wordt afgestoken; het moment is dat van de situatie. -/
structure Vuurwerkfeiten where
  artikel : Wetgeving.Vuurwerkbesluit.PyrotechnischArtikel
  gebruiker : Wetgeving.Vuurwerkbesluit.Gebruiker := {}
  uitzondering : Option Wetgeving.Vuurwerkbesluit.Art1_1_3_Uitzondering := none
  deriving DecidableEq, Repr

/-- Situatie bij 4:6. -/
@[artikel "4:6"]
structure Art4_6_Situatie where
  moment : Moment
  plaats : H1.Plaats := { openVoorPubliek := true }
  /-- De bedrijvigheid waarbinnen de handeling plaatsvindt, voor "buiten een inrichting". -/
  bedrijvigheid : Option Bedrijvigheid := none
  /-- Toestellen of geluidsapparaten in werking, of handelingen verricht. -/
  toestelOfHandeling : Bool := true
  /-- Open norm: geluidhinder voor een omwonende of de omgeving. -/
  hinder : Hinder
  /-- Lid 2: ontheffing van het college. -/
  ontheffing : Bool := false
  /-- Lid 3, Omgevingswet: de activiteit en waar zij plaatsvindt. -/
  activiteit : Activiteitfeiten := { plaats := .openbareBuitenruimte }
  /-- Lid 3, Zondagswet art. 3: de grootste afstand in meters waarop het geluid hoorbaar is. -/
  hoorbaarTotMeter : Nat := 0
  /-- Zondagswet art. 4: een vermakelijkheid (open begrip in die wet), met de kenmerken waarop de
  AMvB van art. 4 lid 4 let. -/
  vermakelijkheid : Option Wetgeving.BesluitArt4Lid4Zondagswet.Bijeenkomst := none
  /-- Zondagswet art. 4 lid 2: de looptijd van elke verordening waarin de raad deze vermakelijkheid
  ook na 13 uur verbiedt. Voor Nissewaard is er geen gevonden; de APV bevat zo'n verbod niet. -/
  verordeningenNa13 : List Wetgeving.Looptijd
  /-- Lid 3, Wet openbare manifestaties. -/
  manifestatie : Option Wetgeving.WetOpenbareManifestaties.Manifestatie := none
  publiekToegankelijk : Bool := false
  klokgeluiBijPlechtigheid : Bool := false
  oproepTotBelijden : Bool := false
  /-- Lid 3, Vuurwerkbesluit. -/
  vuurwerk : Option Vuurwerkfeiten := none
  /-- Lid 3, Zuid-Hollandse Omgevingsverordening: ligging op de kaart, soort activiteit en de open
  norm van art. 3.14. -/
  inStiltegebied : Bool := false
  stilteactiviteit : Wetgeving.ZuidHollandseOmgevingsverordening.Stilteactiviteit := .andere
  verstoortStilteSignificant : Bool := false

/-- De Omgevingswet voorziet: het Bal of het omgevingsplan regelt dit geluid. -/
def Art4_6_Situatie.omgevingswet (s : Art4_6_Situatie) : Bool :=
  Samenloop.apv4_6_voorziet kapstokTelt s.activiteit

/-- De Zondagswet voorziet: het is zondag (art. 1 lid 1) en het geluid is op meer dan 200 meter
hoorbaar (art. 3), of het hoort bij een openbare vermakelijkheid die art. 4 regelt. -/
def Art4_6_Situatie.zondagswet (s : Art4_6_Situatie) : Bool :=
  let t := Wetgeving.Zondagswet.Tijdstip.op s.moment.dag s.moment.minuut
  Wetgeving.Zondagswet.art3_voorziet { tijdstip := t, hoorbaarTotMeter := s.hoorbaarTotMeter } ||
    Wetgeving.Zondagswet.art4_voorziet
      { tijdstip := t
        openbareVermakelijkheid :=
          Wetgeving.Zondagswet.art4_lid4_openbareVermakelijkheid s.vermakelijkheid
        verbodNa13BijVerordening :=
          s.verordeningenNa13.any (·.geldtOp (Wetgeving.Kalender.datumVan s.moment.dag)) }

/-- De Wet openbare manifestaties voorziet; de openbare plaats volgt uit APV 1:1. -/
def Art4_6_Situatie.wom (s : Art4_6_Situatie) : Bool :=
  Wetgeving.WetOpenbareManifestaties.Situatie.voorziet
    { openbarePlaats := decide (H1.art1_1_openbarePlaats s.plaats)
      manifestatie := s.manifestatie
      publiekToegankelijk := s.publiekToegankelijk
      klokgeluiBijPlechtigheid := s.klokgeluiBijPlechtigheid
      oproepTotBelijden := s.oproepTotBelijden }

/-- Een APV-moment in de termen van het Vuurwerkbesluit. -/
def vuurwerkMoment (t : Moment) : Wetgeving.Vuurwerkbesluit.Moment :=
  { maand := t.datum.maand, dag := t.datum.dag, minuut := t.minuut }

/-- Het Vuurwerkbesluit voorziet: art. 1.2.2, 2.3.2a of 3B.1 regelt dit afsteken. -/
def Art4_6_Situatie.vuurwerkbesluit (s : Art4_6_Situatie) : Bool :=
  s.vuurwerk.any fun v => Wetgeving.Vuurwerkbesluit.afsteken_voorziet
    { artikel := v.artikel, gebruiker := v.gebruiker, moment := vuurwerkMoment s.moment
      uitzondering := v.uitzondering }

/-- De Zuid-Hollandse Omgevingsverordening voorziet: het geluid valt onder de regels voor
stiltegebieden. -/
def Art4_6_Situatie.omgevingsverordening (s : Art4_6_Situatie) : Bool :=
  Wetgeving.ZuidHollandseOmgevingsverordening.art3_14_voorzietGeluid s.inStiltegebied
    s.stilteactiviteit s.verstoortStilteSignificant

/-- APV 4:6 lid 3: het verbod geldt niet als voorzien wordt bij of krachtens de Omgevingswet,
de Zondagswet, de Wet openbare manifestaties, het Vuurwerkbesluit of de Zuid-Hollandse
Omgevingsverordening. -/
@[artikel "4:6" 3]
def art4_6_lid3_uitgezonderd (s : Art4_6_Situatie) : Bool :=
  s.omgevingswet || s.zondagswet || s.wom || s.vuurwerkbesluit || s.omgevingsverordening

/-- APV 4:6 lid 1–3: overtreding van het verbod op overige geluidhinder. Lid 1 eist dat
geluidhinder "wordt veroorzaakt": alleen feitelijke hinder telt. -/
@[artikel "4:6"]
def art4_6_overtreding (s : Art4_6_Situatie) : Bool :=
  buitenInrichting s.bedrijvigheid && s.toestelOfHandeling && s.hinder.feitelijkBool &&
    !s.ontheffing && !art4_6_lid3_uitgezonderd s

/-- Luide muziek op straat, op vrijdag 9 februari 2024 om 14.00 uur. -/
def voorbeeldStraatmuziek : Art4_6_Situatie :=
  { moment := .inPeilweek .vrijdag 14 0, hinder := .feitelijk, verordeningenNa13 := [] }

/-- Het verbod geldt voor muziek op straat, niet voor muziek van een inrichting. -/
example : art4_6_overtreding voorbeeldStraatmuziek = true ∧
    art4_6_overtreding { voorbeeldStraatmuziek with bedrijvigheid := some voorbeeldCafebedrijf } =
      false := by decide +kernel

/-- Zondagmiddag, muziek op straat die op 150 meter nog hoorbaar is: de Zondagswet voorziet er
niet in, dus 4:6 geldt. Op 300 meter voorziet de Zondagswet wel, en is 4:6 niet van toepassing, ook
als de burgemeester ontheffing van art. 3 heeft verleend. Het gemeentelijk verbod valt dus weg
precies waar het geluid verder draagt. Op vrijdag maakt de afstand niet uit. -/
theorem art4_6_zondagswet_afstand :
    let s (w : Weekdag) (m : Nat) : Art4_6_Situatie :=
      { moment := .inPeilweek w 14 0, hinder := .feitelijk, hoorbaarTotMeter := m
        verordeningenNa13 := [] }
    art4_6_overtreding (s .zondag 150) = true ∧ art4_6_overtreding (s .zondag 300) = false ∧
      art4_6_overtreding (s .vrijdag 300) = true := by
  decide +kernel

/-- Muziek bij een betoging op straat valt onder de Wet openbare manifestaties; hetzelfde geluid bij
een straatfeest niet. -/
theorem art4_6_betoging :
    art4_6_overtreding { voorbeeldStraatmuziek with manifestatie := some .betoging } = false ∧
    art4_6_overtreding { voorbeeldStraatmuziek with vermakelijkheid := some {} } = true := by
  decide +kernel

/-- Vuurwerk van F2 dat niet voor consumenten is aangewezen, valt onder het Vuurwerkbesluit (art. 1.2.2). Vuurwerk van F1 regelt
dat besluit op dit punt niet: hinder daarvan valt onder 4:6. -/
theorem art4_6_vuurwerk :
    let v (c : Wetgeving.Vuurwerkbesluit.Categorie) : Art4_6_Situatie :=
      { voorbeeldStraatmuziek with vuurwerk := some { artikel := { categorie := c } } }
    art4_6_overtreding (v .f2) = false ∧ art4_6_overtreding (v .f1) = true := by decide +kernel

/-- **Bevinding.** Het verbod op aangewezen vuurwerk van F2 staat sinds 1 augustus 2026 in de Wet milieubeheer, en die noemt lid 3
niet. Wie zulk vuurwerk zonder ontheffing afsteekt, overtreedt dus de wet én, bij hinder, 4:6. Met een ontheffing regelt het
Vuurwerkbesluit het afsteken en geldt 4:6 niet. -/
theorem art4_6_vuurwerkverbod :
    let a : Wetgeving.Vuurwerkbesluit.PyrotechnischArtikel :=
      { categorie := .f2
        samenstelling := some ⟨.enkel (.los { soort := .fontein, categorie := .f2, gewicht := 1000000 }), {}⟩ }
    let s (ontheffing : Bool) : Art4_6_Situatie :=
      { voorbeeldStraatmuziek with vuurwerk := some { artikel := a, gebruiker := { ontheffing := ontheffing } } }
    WetMilieubeheer.art9_2_2_1a_lid1_verboden a.categorie (Vuurwerkbesluit.art2_1_1_aangewezen a) false false = true ∧
      art4_6_overtreding (s false) = true ∧ art4_6_overtreding (s true) = false := by decide +kernel

/-- In een stiltegebied voorziet de Omgevingsverordening in versterkt geluid; daarbuiten niet. -/
theorem art4_6_stiltegebied :
    let s (gebied : Bool) : Art4_6_Situatie :=
      { voorbeeldStraatmuziek with
        inStiltegebied := gebied, stilteactiviteit := .toestel .versterktGeluid true }
    art4_6_overtreding (s true) = false ∧ art4_6_overtreding (s false) = true := by decide +kernel

/-- **Bevinding.** Geluid vanuit een woning, tuin of ander bouwwerk of terrein valt nooit onder 4:6:
de zorgplichten van art. 22.18 en 22.20 van het omgevingsplan noemen geluidoverlast met name. Zo
gelezen (`kapstokTelt`) blijft 4:6 over voor de openbare ruimte en het water; harde muziek van de buren regelt nu het
omgevingsplan. -/
theorem art4_6_erf_en_bouwwerk_vrij (s : Art4_6_Situatie)
    (h : s.activiteit.plaats = .openErfOfTerrein ∨ s.activiteit.plaats = .bouwwerk) :
    art4_6_overtreding s = false := by
  have := (Samenloop.kapstokTelt_erf_en_bouwwerk s.activiteit h).1
  simp [art4_6_overtreding, art4_6_lid3_uitgezonderd, Art4_6_Situatie.omgevingswet, this]

/-! ## 4:6a, 4:6b, 4:6c (Geluid)hinder door dieren, bromfietsen, vrachtauto's -/

/-- APV 4:6a lid 1–2: wie buiten een inrichting de zorg heeft voor een dier, moet voorkomen
dat dit (geluid)hinder "veroorzaakt of kan worden veroorzaakt", voor zover de Omgevingswet er niet in
voorziet. `a`: waar het dier de hinder geeft. -/
@[artikel "4:6a"]
def art4_6a_overtreding (bedrijvigheid : Option Bedrijvigheid) (zorgVoorDier : Bool) (h : Hinder)
    (a : Activiteitfeiten) : Bool :=
  buitenInrichting bedrijvigheid && zorgVoorDier && h.minstensMogelijk &&
    !Samenloop.apv4_6a_voorziet kapstokTelt a

/-- De hond die op straat blaft, valt onder 4:6a. Blaft hij in de tuin, dan voorziet art. 22.20 van
het omgevingsplan erin, en geldt 4:6a niet. -/
theorem art4_6a_hond_straat_en_tuin :
    let a (p : Wetgeving.InvoeringsbesluitOmgevingswet.Plaats) : Activiteitfeiten :=
      { aard := .wonen, plaats := p }
    art4_6a_overtreding none true .feitelijk (a .openbareBuitenruimte) = true ∧
    art4_6a_overtreding none true .feitelijk (a .openErfOfTerrein) = false := by decide

/-- APV 4:6b lid 1–2: gedrag met een motorvoertuig of bromfiets waardoor (geluid)hinder
"ontstaat of kan ontstaan", voor zover de Omgevingswet er niet in voorziet. -/
@[artikel "4:6b"]
def art4_6b_overtreding (voertuig : H1.Vervoermiddel) (h : Hinder) (a : Activiteitfeiten) : Bool :=
  decide (H1.art1_1_motorvoertuig voertuig ∨ H1.art1_1_bromfiets voertuig) &&
    h.minstensMogelijk && !Samenloop.apv4_6b_voorziet kapstokTelt a

/-- Met een scooter hinder geven op straat is verboden; op een eigen terrein regelt het
omgevingsplan het. Een fiets valt nooit onder 4:6b. -/
theorem art4_6b_scooter :
    let scooter : H1.Vervoermiddel := { rvv := Wetgeving.RVV1990.voorbeeldScooter }
    art4_6b_overtreding scooter .feitelijk { plaats := .openbareBuitenruimte } = true ∧
    art4_6b_overtreding scooter .feitelijk { plaats := .openErfOfTerrein } = false ∧
    art4_6b_overtreding { rvv := Wetgeving.RVV1990.voorbeeldEbike } .feitelijk
      { plaats := .openbareBuitenruimte } = false := by decide

/-- APV 4:6c lid 1 verwijst naar de definitie ‘vrachtauto’ in art. 1 RVV 1990. -/
@[artikel "4:6c" 1]
def art4_6c_vrachtauto (v : H1.Vervoermiddel) : Bool := Wetgeving.RVV1990.art1_vrachtauto v.rvv

/-- APV 4:6c lid 1–2: (geluid)hinder bij laden of lossen van een vrachtauto, behoudens ontheffing. -/
@[artikel "4:6c"]
def art4_6c_overtreding (v : H1.Vervoermiddel) (ladenOfLossen : Bool) (h : Hinder)
    (ontheffing : Bool) : Bool :=
  art4_6c_vrachtauto v && ladenOfLossen && h.minstensMogelijk && !ontheffing

/-- Een vrachtauto lossen met kans op hinder is verboden, een personenauto uitladen niet. -/
example :
    art4_6c_overtreding { rvv := Wetgeving.RVV1990.voorbeeldVrachtauto } true .mogelijk false = true ∧
    art4_6c_overtreding { rvv := Wetgeving.RVV1990.voorbeeldAuto } true .mogelijk false = false := by
  decide

/-- 4:6 is strenger voor de overheid dan 4:6b: bij alleen *dreigende* hinder is 4:6
niet overtreden, 4:6b wel. Wie met een brommer hinder dreigt te veroorzaken, overtreedt 4:6b;
wie met een bladblazer hetzelfde doet, overtreedt 4:6 niet. -/
theorem art4_6_vs_art4_6b_dreigende_hinder :
    art4_6_overtreding { voorbeeldStraatmuziek with hinder := .mogelijk } = false ∧
    art4_6b_overtreding { rvv := Wetgeving.RVV1990.voorbeeldScooter } .mogelijk
      { plaats := .openbareBuitenruimte } = true := by
  decide +kernel

/-- Geen hinder, geen overtreding (voor alle vier de hinderartikelen). -/
theorem art4_6_geen_hinder_geen_overtreding (s : Art4_6_Situatie) (h : s.hinder = .geen)
    (b : Option Bedrijvigheid) (z l o : Bool) (a : Activiteitfeiten) (m : H1.Vervoermiddel) :
    art4_6_overtreding s = false ∧ art4_6a_overtreding b z .geen a = false ∧
    art4_6b_overtreding m .geen a = false ∧ art4_6c_overtreding m l .geen o = false := by
  simp [art4_6_overtreding, h, Hinder.feitelijkBool, art4_6a_overtreding, art4_6b_overtreding,
    art4_6c_overtreding, Hinder.minstensMogelijk]

/-- Een ontheffing (lid 2) sluit een overtreding van 4:6 altijd uit. -/
theorem art4_6_lid2_ontheffing (s : Art4_6_Situatie) (h : s.ontheffing = true) :
    art4_6_overtreding s = false := by
  simp [art4_6_overtreding, h]

/-! ## 4:7 Straatvegen -/

/-- Een aanwijzing van weggedeelten door het college, met de aangeduide tijdsperiode. Op
9 februari 2024 is geen aanwijzing gevonden; het besluit is daarom invoer. -/
@[artikel "4:7"]
structure Art4_7_Aanwijzing where
  besluit : Aanwijzingsbesluit
  periode : Moment → Bool

/-- APV 4:7: verboden op een aangewezen weggedeelte een voertuig te parkeren of een ander
voorwerp te laten staan gedurende de aangeduide tijdsperiode. -/
@[artikel "4:7"]
def art4_7_overtreding (aanwijzingen : List Art4_7_Aanwijzing) (plaats : H1.Plaats)
    (weggedeelte : Locatie) (stilstand : Option H1.Stilstand) (anderVoorwerpLatenStaan : Bool)
    (t : Moment) : Bool :=
  decide (H1.art1_1_weg plaats) &&
    aanwijzingen.any (fun a => a.besluit.geldtVoor weggedeelte t.dag && a.periode t) &&
    (anderVoorwerpLatenStaan || stilstand.any (fun s =>
      decide (H1.art1_1_voertuig s.vervoermiddel ∧ H1.art1_1_parkeren s)))

/-- Zonder aanwijzing verbiedt 4:7 niets. -/
theorem art4_7_zonder_aanwijzing (plaats : H1.Plaats) (weggedeelte : Locatie)
    (stilstand : Option H1.Stilstand) (anderVoorwerp : Bool) (t : Moment) :
    art4_7_overtreding [] plaats weggedeelte stilstand anderVoorwerp t = false := by
  simp [art4_7_overtreding]

/-- Buiten de aangeduide periode is parkeren op het aangewezen weggedeelte niet verboden. -/
theorem art4_7_buiten_periode (a : Art4_7_Aanwijzing) (plaats : H1.Plaats)
    (weggedeelte : Locatie) (t : Moment) (stilstand : Option H1.Stilstand) (anderVoorwerp : Bool)
    (h : a.periode t = false) :
    art4_7_overtreding [a] plaats weggedeelte stilstand anderVoorwerp t = false := by
  simp [art4_7_overtreding, h]

/-- Een verzonnen aanwijzing voor dinsdag van 08.00 tot 12.00 uur: een geparkeerde auto is om
09.00 uur in overtreding, om 13.00 uur niet. -/
example :
    let a : Art4_7_Aanwijzing :=
      { besluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["Marktstraat"] }
        periode := fun t => t.weekdag == .dinsdag && decide (tussen (hm 8 0) (hm 12 0) t.minuut) }
    let weg : H1.Plaats := { wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }
    let auto : H1.Stilstand := ⟨{ rvv := Wetgeving.RVV1990.voorbeeldAuto }, 60, 0⟩
    art4_7_overtreding [a] weg "Marktstraat" (some auto) false (.inPeilweek .dinsdag 9 0) = true ∧
    art4_7_overtreding [a] weg "Marktstraat" (some auto) false (.inPeilweek .dinsdag 13 0) =
      false := by decide +kernel

/-! ## 4:8 Natuurlijke behoefte doen -/

/-- APV 4:8: verboden op een openbare plaats zijn natuurlijke behoefte te doen buiten de
daarvoor bestemde toiletgelegenheden. -/
@[artikel "4:8"]
def art4_8_overtreding (plaats : H1.Plaats) (doetNatuurlijkeBehoefte inBestemdToilet : Bool) : Bool :=
  doetNatuurlijkeBehoefte && decide (H1.art1_1_openbarePlaats plaats) && !inBestemdToilet

/-! ## 4:9 Toestand van sloten, wateren, riolen en putten -/

/-- De objecten van 4:9. -/
@[artikel "4:9"]
inductive Art4_9_Object where
  | sloot | anderWater
  /-- Een riool; `openbaar`: een openbaar riool valt buiten het artikel. -/
  | riool (openbaar : Bool)
  | put
  deriving DecidableEq, Repr

/-- APV 4:9: "sloten en andere wateren en niet openbare riolen en putten buiten gebouwen". `in_`: het
bouwsel waarin een riool of put ligt. Of dat een gebouw is, volgt uit APV 1:1. -/
@[artikel "4:9"]
def art4_9_valtOnder (o : Art4_9_Object) (in_ : Option H1.Bouwsel) : Bool :=
  let buitenGebouw := !in_.any (fun b => decide (H1.art1_1_gebouw b))
  match o with
  | .sloot | .anderWater => true
  | .riool openbaar => !openbaar && buitenGebouw
  | .put => buitenGebouw

/-- APV 4:9: het object bevindt zich in een verboden toestand als het gevaar oplevert voor de
veiligheid, nadeel voor de gezondheid of hinder voor de gebruikers van de gebouwen of anderen.
Open normen als parameters. Het artikel noemt **geen normadressaat** (wie moet zorgen dat het
object niet in die toestand is?). -/
@[artikel "4:9"]
def art4_9_verbodenToestand (o : Art4_9_Object) (in_ : Option H1.Bouwsel)
    (gevaar nadeelGezondheid hinder : Bool) : Bool :=
  art4_9_valtOnder o in_ && (gevaar || nadeelGezondheid || hinder)

/-- Een gevaarlijke put in een schuur (een gebouw) valt buiten 4:9, in een carport zonder wanden
niet. -/
example : art4_9_verbodenToestand .put (some H1.voorbeeldSchuur) true false false = false ∧
    art4_9_verbodenToestand .put (some { H1.voorbeeldSchuur with ruimte := ⟨true, true, false⟩ })
      true false false = true := by decide

/-! ## 4:9a Bestrijding van de groei en verspreiding van planten -/

/-- De planten die 4:9a noemt. -/
inductive Plant where
  | akkerdistel           -- Cirsium arvense
  | perzischeBereklauw    -- Heracleum persicum
  | reuzenbereklauw       -- Heracleum mantegazzianum
  | jakobskruiskruid      -- Jacobaea vulgaris
  | japanseDuizendknoop   -- Fallopia japonica
  | andere
  deriving DecidableEq, Repr

/-- APV 4:9a onder a: de vier soorten die niet tot bloei mogen komen. -/
@[artikel "4:9a"]
def art4_9a_onderA_soort : Plant → Bool
  | .akkerdistel | .perzischeBereklauw | .reuzenbereklauw | .jakobskruiskruid => true
  | _ => false

/-- APV 4:9a onder a: "akker- of landbouwgronden, met inbegrip van daaraan grenzende stroken
grond van 50 m". Interpretatie: grond op ten hoogste 50 meter van akker- of
landbouwgrond (grens inbegrepen). -/
@[artikel "4:9a"]
def art4_9a_onderA_gebied (akkerOfLandbouw : Bool) (afstandTotAkkerM : Nat) : Bool :=
  akkerOfLandbouw || decide (afstandTotAkkerM ≤ 50)

/-- Situatie op een stuk grond. -/
@[artikel "4:9a"]
structure Art4_9a_Situatie where
  /-- Het recht van de betrokkene op de grond; `none`: geen recht. Of het "de grondeigenaar of
  degene die een recht op gebruik van de grond heeft" oplevert, volgt uit het Burgerlijk Wetboek. -/
  recht : Option Wetgeving.BurgerlijkWetboek.Recht := some .eigendom
  plant : Plant
  akkerOfLandbouw : Bool
  /-- Afstand tot de dichtstbijzijnde akker- of landbouwgrond, in meters. -/
  afstandTotAkkerM : Nat
  /-- De plant komt tot bloei. -/
  bloeit : Bool
  deriving DecidableEq, Repr

/-- APV 4:9a: de plicht is geschonden als (a) een van de vier soorten in het gebied tot bloei
komt, of (b) de grond niet gezuiverd is van Japanse duizendknoop (overal). -/
@[artikel "4:9a"]
def art4_9a_overtreding (s : Art4_9a_Situatie) : Bool :=
  s.recht.any (Wetgeving.BurgerlijkWetboek.grondeigenaarOfGebruiksgerechtigde · { grond := true }) &&
    ((art4_9a_onderA_soort s.plant && art4_9a_onderA_gebied s.akkerOfLandbouw s.afstandTotAkkerM
        && s.bloeit) ||
     s.plant == .japanseDuizendknoop)

/-- Japanse duizendknoop moet overal weg (onder b), ook ver van akkers en ook als hij niet
bloeit; een bloeiende reuzenbereklauw op 60 meter van een akker valt buiten onder a. -/
theorem art4_9a_voorbeelden :
    art4_9a_overtreding { plant := .japanseDuizendknoop, akkerOfLandbouw := false,
                          afstandTotAkkerM := 5000, bloeit := false } = true ∧
    art4_9a_overtreding { plant := .reuzenbereklauw, akkerOfLandbouw := false,
                          afstandTotAkkerM := 60, bloeit := true } = false ∧
    art4_9a_overtreding { plant := .reuzenbereklauw, akkerOfLandbouw := false,
                          afstandTotAkkerM := 50, bloeit := true } = true := by decide

/-- De pachter moet de Japanse duizendknoop weghalen, de hypotheekhouder en een voorbijganger niet. -/
example :
    let s (r : Option Wetgeving.BurgerlijkWetboek.Recht) : Art4_9a_Situatie :=
      { recht := r, plant := .japanseDuizendknoop, akkerOfLandbouw := false
        afstandTotAkkerM := 5000, bloeit := false }
    art4_9a_overtreding (s (some .pacht)) = true ∧
    art4_9a_overtreding (s (some .hypotheek)) = false ∧ art4_9a_overtreding (s none) = false := by
  decide

/-- Onder a gaat het om bloei: een niet-bloeiende akkerdistel op een akker schendt 4:9a niet. -/
theorem art4_9a_onderA_alleen_bloei (s : Art4_9a_Situatie) (h : s.bloeit = false)
    (hp : s.plant ≠ .japanseDuizendknoop) : art4_9a_overtreding s = false := by
  cases hpl : s.plant <;> simp_all [art4_9a_overtreding]

/-! ## 4:9b Verbod oplaten ballonnen -/

/-- APV 4:9b lid 2: wat een ballon is. -/
inductive Ballonsoort where
  | feest | geluks | papier | wens | sfeer | herdenking | reclame | lampion
  /-- "en dergelijke" -/
  | dergelijke
  deriving DecidableEq, Repr

/-- Waarmee de ballon gevuld is. -/
inductive Vulling where
  | helium
  /-- ander gas dat lichter is dan lucht (bijvoorbeeld waterstof) -/
  | anderLichtGas
  /-- verwarmde lucht (wensballon, lampion) -/
  | warmeLucht
  /-- gewone lucht -/
  | lucht
  deriving DecidableEq, Repr

/-- Situatie bij 4:9b. -/
@[artikel "4:9b"]
structure Art4_9b_Situatie where
  soort : Ballonsoort
  vulling : Vulling
  laatOp : Bool := true
  inBuitenlucht : Bool := true
  verbondenMetAardoppervlak : Bool := false
  /-- Lid 3: de feiten voor "luchtvaartuig" in art. 1.1 Wet luchtvaart. Of een ballon een "toestel"
  is, is een kwestie van uitleg; een feest- of wensballon noemen we hier standaard geen toestel. -/
  voorwerp : Wetgeving.WetLuchtvaart.Voorwerp := ⟨false, .opwaarts⟩
  deriving DecidableEq, Repr

/-- APV 4:9b lid 1: "door middel van helium of enig ander gas dat lichter dan lucht is".
Of **warme lucht** daaronder valt, zegt de tekst niet: we maken het een parameter. -/
@[artikel "4:9b" 1]
def art4_9b_lid1_lichterDanLucht (warmeLuchtTelt : Bool) : Vulling → Bool
  | .helium | .anderLichtGas => true
  | .warmeLucht => warmeLuchtTelt
  | .lucht => false

/-- APV 4:9b lid 1–3: overtreding van het verbod om ballonnen op te laten. -/
@[artikel "4:9b"]
def art4_9b_overtreding (warmeLuchtTelt : Bool) (s : Art4_9b_Situatie) : Bool :=
  s.laatOp && art4_9b_lid1_lichterDanLucht warmeLuchtTelt s.vulling && s.inBuitenlucht &&
    !s.verbondenMetAardoppervlak && !Wetgeving.WetLuchtvaart.art1_1_luchtvaartuig s.voorwerp

/-- Lid 2 noemt wensballon en lampion uitdrukkelijk als ballon, maar die stijgen
meestal op met warme lucht. Bij een strikte lezing van lid 1 ("gas lichter dan lucht") is het
oplaten van een wensballon dan **niet** verboden; alleen bij de ruime lezing wel. -/
theorem art4_9b_wensballon_hangt_af_van_lezing :
    art4_9b_overtreding false { soort := .wens, vulling := .warmeLucht } = false ∧
    art4_9b_overtreding true { soort := .wens, vulling := .warmeLucht } = true := by decide

/-- Lid 3 met de Wet luchtvaart: een bemande heliumballon (een toestel) mag opstijgen, een feestballon
niet. Alles hangt aan het woord "toestel": noemt men ook de feestballon zo, dan blijft er van lid 1
niets over. -/
theorem art4_9b_lid3_toestel (w : Bool) (so : Ballonsoort) :
    art4_9b_overtreding w { soort := so, vulling := .helium, voorwerp := ⟨true, .opwaarts⟩ } = false ∧
    art4_9b_overtreding w { soort := so, vulling := .helium } = true := by
  cases w <;> cases so <;> decide

/-- **Bevinding.** De Regeling kabelvliegers en kleine ballons behandelt een kleine vrije ballon als
luchtvaartuig. Volgt men die uitleg bij lid 3, dan is het oplaten van geen enkele ballon verboden en is
het hele artikel leeg. -/
theorem art4_9b_lid3_regelingKleineBallons (w : Bool) (s : Art4_9b_Situatie)
    (b : Wetgeving.RegelingKabelvliegersEnKleineBallons.Ballon) :
    art4_9b_overtreding w { s with
      voorwerp := Wetgeving.RegelingKabelvliegersEnKleineBallons.art1b_alsLuchtvaartuig b } = false := by
  simp [art4_9b_overtreding,
    Wetgeving.RegelingKabelvliegersEnKleineBallons.art1b_ballonIsLuchtvaartuig]

/-- Een heliumballon aan een touwtje is nooit verboden. -/
theorem art4_9b_verbonden_toegestaan (w : Bool) (s : Art4_9b_Situatie)
    (h : s.verbondenMetAardoppervlak = true) : art4_9b_overtreding w s = false := by
  simp [art4_9b_overtreding, h]

/-! ## 4:10 Definities (houtopstanden) -/

/-- Soort beplanting. -/
inductive Beplanting where
  | boom | houtwal | struik
  deriving DecidableEq, Repr

/-- Een boom, houtwal of struik. -/
structure Gewas where
  soort : Beplanting
  /-- Stamdiameter in centimeters, gemeten op 130 cm boven het maaiveld. -/
  stamdiameterCm : Nat := 0
  /-- De aanduiding waarmee een besluit van het college dit gewas kan aanwijzen (4:10 lid 3). -/
  aanduiding : Locatie := ""
  deriving DecidableEq, Repr

/-- APV 4:10 lid 1 onder a: "een boom met een stamdiameter van 70 centimeter of meer, gemeten
op 130 centimeter boven het maaiveld". -/
@[artikel "4:10" 1]
def art4_10_lid1a (g : Gewas) : Bool := g.soort == .boom && decide (70 ≤ g.stamdiameterCm)

/-- De aanwijzingen waarmee een geval wordt beoordeeld (4:10 lid 3): de besluiten van het college en
de dag. Op 9 februari 2024 is geen besluit gevonden. -/
structure Waardevolbesluiten where
  besluiten : List Aanwijzingsbesluit
  dag : Dag := voorbeelddag.nr
  deriving DecidableEq, Repr

/-- APV 4:10 lid 1 onder b (met lid 3): een als waardevol aangewezen boom, houtwal of struik. -/
@[artikel "4:10" 1]
def art4_10_lid1b (w : Waardevolbesluiten) (g : Gewas) : Bool :=
  aangewezenOp w.besluiten g.aanduiding w.dag

@[artikel "4:10" 3]
def art4_10_lid3_aanwijzingsorgaan : Bestuursorgaan := .college

/-- APV 4:10 lid 1: houtopstand. -/
@[artikel "4:10" 1]
def art4_10_lid1_houtopstand (w : Waardevolbesluiten) (g : Gewas) : Bool :=
  art4_10_lid1a g || art4_10_lid1b w g

/-- Een houtwal of struik is alleen een houtopstand als het college hem als waardevol heeft
aangewezen; de diameter speelt dan geen rol. -/
theorem art4_10_houtwal_alleen_door_aanwijzing (w : Waardevolbesluiten) (g : Gewas)
    (h : g.soort ≠ .boom) :
    art4_10_lid1_houtopstand w g = aangewezenOp w.besluiten g.aanduiding w.dag := by
  cases hs : g.soort <;> simp_all [art4_10_lid1_houtopstand, art4_10_lid1a, art4_10_lid1b]

/-- Grenswaarde: 70 cm telt mee, 69 cm niet. -/
example : art4_10_lid1_houtopstand { besluiten := [] } { soort := .boom, stamdiameterCm := 70 } = true := by decide
example : art4_10_lid1_houtopstand { besluiten := [] } { soort := .boom, stamdiameterCm := 69 } = false := by decide

/-- Zolang er geen besluit is, is alleen een boom van 70 cm of meer een houtopstand. -/
theorem art4_10_zonder_besluit (d : Dag) (g : Gewas) :
    art4_10_lid1_houtopstand { besluiten := [], dag := d } g = art4_10_lid1a g := by
  simp [art4_10_lid1_houtopstand, art4_10_lid1b]

/-- Handelingen aan een houtopstand. -/
inductive Handeling where
  | kappen | rooien | verplanten | knotten | kandelaberen
  /-- een handeling die de dood of ernstige beschadiging of ontsiering ten gevolge kan hebben -/
  | ernstigBeschadigen
  /-- gewoon onderhoudssnoei zonder zulke gevolgen -/
  | lichtSnoeien
  deriving DecidableEq, Repr

/-- APV 4:10 lid 2: "onder vellen mede verstaan: rooien, met inbegrip van verplanten, knotten,
kandelaberen, kandelaren, en het verrichten van handelingen die de dood of ernstige
beschadiging of ontsiering … ten gevolge kunnen hebben". "Kandelaberen" en "kandelaren" zijn
synoniemen. -/
@[artikel "4:10" 2]
def art4_10_lid2_vellen : Handeling → Bool
  | .lichtSnoeien => false
  | _ => true

/-! ## 4:11 Kappen houtopstand -/

/-- De waarden van 4:11 lid 2. -/
inductive Houtwaarde where
  | beeldbepalend | cultuurhistorisch | dendrologisch | ecologisch | monumentaal
  deriving DecidableEq, Repr

/-- Weigeringsgronden die in hoofdstuk 4 een rol spelen. -/
inductive Weigeringsgrond where
  /-- De algemene gronden van APV 1:8. -/
  | apv1_8 (b : H1.Belang)
  /-- 4:11 lid 2. -/
  | houtwaarde (w : Houtwaarde)
  /-- 4:18 lid 4 onder a. -/
  | natuurEnLandschap
  /-- 4:18 lid 4 onder b. -/
  | stadsgezicht
  deriving DecidableEq, Repr

/-- APV 4:11 lid 2: "In afwijking van artikel 1:8 kan de vergunning worden geweigerd op grond
van" de vijf waarden. Lezing: "in afwijking van" betekent dat **alleen** deze gronden
gelden, niet die van 1:8. -/
@[artikel "4:11" 2]
def art4_11_lid2_grond : Weigeringsgrond → Bool
  | .houtwaarde _ => true
  | _ => false

/-- APV 4:18 lid 4: "Onverminderd het bepaalde in artikel 1:8 kan de ontheffing worden
geweigerd in het belang van de bescherming van: a. natuur en landschap; of b. een
stadsgezicht." De gronden van 1:8 blijven dus gelden. -/
@[artikel "4:18" 4]
def art4_18_lid4_grond : Weigeringsgrond → Bool
  | .apv1_8 _ | .natuurEnLandschap | .stadsgezicht => true
  | .houtwaarde _ => false

/-- Door "in afwijking van" (4:11) tegenover "onverminderd" (4:18) kan een
kapvergunning niet om redenen van openbare veiligheid worden geweigerd, een
kampeerontheffing wel. -/
theorem art4_11_vs_art4_18_openbare_veiligheid :
    art4_11_lid2_grond (.apv1_8 .openbareVeiligheid) = false ∧
    art4_18_lid4_grond (.apv1_8 .openbareVeiligheid) = true := by decide

/-- Situatie bij 4:11. -/
@[artikel "4:11"]
structure Art4_11_Situatie where
  object : Gewas
  /-- De aanwijzingen van waardevolle houtopstand (4:10 lid 3) en de dag. -/
  waardevol : Waardevolbesluiten
  /-- De handeling die de betrokkene verricht of laat verrichten. -/
  handeling : Handeling
  vergunning : Bool := false
  /-- Lid 3 onder a: het vellen is noodzakelijk voor het onderhoud. -/
  noodzakelijkVoorOnderhoud : Bool := false
  /-- Lid 3 onder b: toestemming van de burgemeester (spoedeisend belang openbare orde of
  direct gevaar voor personen of goederen). -/
  toestemmingBurgemeester : Bool := false
  spoedeisendBelangOpenbareOrde : Bool := false
  directGevaarPersonenOfGoederen : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:11 lid 3: wanneer lid 1 niet van toepassing is. Onder a verwijst naar "de in
artikel 4:10, eerste lid, aanhef en onder b, bedoelde houtopstand" (de als waardevol
aangewezen houtopstand): die verwijzing bestaat en klopt. -/
@[artikel "4:11" 3]
def art4_11_lid3_uitgezonderd (s : Art4_11_Situatie) : Bool :=
  (art4_10_lid1b s.waardevol s.object && s.noodzakelijkVoorOnderhoud) ||
    (s.toestemmingBurgemeester && (s.spoedeisendBelangOpenbareOrde || s.directGevaarPersonenOfGoederen))

/-- APV 4:11 lid 1 (met 4:10 en lid 3): vellen of doen vellen zonder vergunning van het
bevoegd gezag. -/
@[artikel "4:11" 1]
def art4_11_overtreding (s : Art4_11_Situatie) : Bool :=
  art4_10_lid1_houtopstand s.waardevol s.object && art4_10_lid2_vellen s.handeling && !s.vergunning &&
    !art4_11_lid3_uitgezonderd s

/-- APV 4:11 lid 4: het bevoegd gezag kan herplant voorschrijven onder nader te stellen
voorwaarden. De bevoegdheid voor de betrokken activiteit volgt uit APV 1:1. -/
@[artikel "4:11" 4]
def art4_11_lid4_magHerplantOpleggen (aanvraag : List Wetgeving.Omgevingswet.Activiteit)
    (orgaan : Wetgeving.Omgevingswet.Gezag) : Prop :=
  H1.art1_1_bevoegdGezag aanvraag = some orgaan

/-- Een gewone boom (dunner dan 70 cm, niet aangewezen) mag zonder vergunning gekapt worden. -/
theorem art4_11_dunne_boom_vrij (s : Art4_11_Situatie) (hb : s.object.stamdiameterCm < 70)
    (ha : art4_10_lid1b s.waardevol s.object = false) : art4_11_overtreding s = false := by
  have : decide (70 ≤ s.object.stamdiameterCm) = false := by simp; omega
  simp [art4_11_overtreding, art4_10_lid1_houtopstand, art4_10_lid1a, ha, this]

/-- De onderhoudsuitzondering (lid 3 onder a) geldt alleen voor aangewezen
waardevolle houtopstand. Knotten van een dikke, niet-aangewezen boom voor onderhoud vereist
dus wél een vergunning, knotten van een aangewezen waardevolle boom niet. De zwaarder
beschermde categorie krijgt zo het lichtere regime. -/
theorem art4_11_onderhoud_paradox :
    let s : Art4_11_Situatie :=
      { object := { soort := .boom, stamdiameterCm := 80, aanduiding := "linde Dorpsplein" }
        waardevol := { besluiten := [] }, handeling := .knotten, noodzakelijkVoorOnderhoud := true }
    let besluit : Aanwijzingsbesluit :=
      { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["linde Dorpsplein"] }
    art4_11_overtreding s = true ∧
    art4_11_overtreding { s with waardevol := { besluiten := [besluit] } } = false := by
  decide +kernel

/-! ## 4:12, 4:14, 4:16 (vervallen) -/

/-- APV 4:12 "Vergunning van rechtswege": **vervallen** (geen norm). -/
def art4_12_vervallen : Bool := true

/-- APV 4:14 "Stankoverlast door gebruik van meststoffen": **vervallen** (geen norm). -/
def art4_14_vervallen : Bool := true

/-- APV 4:16 "Vergunningsplicht lichtreclame": **vervallen** (geen norm). -/
def art4_16_vervallen : Bool := true

/-! ## 4:17 Kampeermiddel -/

/-- Een onderkomen of voertuig. -/
structure Onderkomen where
  grondgebonden : Bool := false
  /-- De kenmerken als het een voertuig is; "motorvoertuig" en "bromfiets" volgen uit APV 1:1. -/
  voertuig : Option H1.Vervoermiddel := none
  /-- Bestemd of opgericht voor recreatief nachtverblijf. -/
  bestemdOfOpgericht : Bool := false
  /-- Feitelijk gebruikt voor recreatief nachtverblijf. -/
  gebruikt : Bool := false
  /-- Kan worden gebruikt voor recreatief nachtverblijf. -/
  kanWordenGebruikt : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:17: "een niet-grondgebonden onderkomen of voertuig, dat bestemd of opgericht is dan
wel gebruikt wordt of kan worden gebruikt voor recreatief nachtverblijf". -/
@[artikel "4:17"]
def art4_17_kampeermiddel (o : Onderkomen) : Bool :=
  !o.grondgebonden && (o.bestemdOfOpgericht || o.gebruikt || o.kanWordenGebruikt)

/-- "of kan worden gebruikt" maakt de definitie zeer ruim: een gewone personenauto
waarin je zou kunnen slapen is al een kampeermiddel. -/
theorem art4_17_personenauto_is_kampeermiddel :
    art4_17_kampeermiddel { voertuig := some { rvv := Wetgeving.RVV1990.voorbeeldAuto }
                            kanWordenGebruikt := true } = true := by decide

/-- Een caravan (een wagen zonder motor) en een camper (een motorvoertuig). -/
def voorbeeldCaravan : Onderkomen :=
  { voertuig := some { rvv := { wagen := true, wvw := { wielen := 2 } } }, bestemdOfOpgericht := true }
def voorbeeldCamper : Onderkomen :=
  { voertuig := some { rvv := Wetgeving.RVV1990.voorbeeldAuto }, bestemdOfOpgericht := true }

/-! ## 4:13 Opslag voertuigen, vaartuigen, mest, afvalstoffen -/

/-- Wat er wordt opgeslagen of aanwezig is. -/
@[artikel "4:13"]
structure Art4_13_Voorwerp where
  /-- Onder a: onbruikbaar of aan de oorspronkelijke bestemming onttrokken voer- of vaartuig
  (of onderdeel). -/
  onbruikbaarVoerOfVaartuig : Bool := false
  /-- Het voorwerp als onderkomen of voertuig (voor onder b en c). -/
  onderkomen : Onderkomen := {}
  /-- Losse onderdelen vallen zelfstandig onder onderdeel b respectievelijk c. -/
  onderdeelVanBromfietsOfMotorvoertuig : Bool := false
  onderdeelVanKampeermiddel : Bool := false
  /-- Onder c: voor verkoop, verhuur of een ander commercieel doel. -/
  commercieel : Bool := false
  /-- Onder d: mest, gier, vuil, kuilgras, loof, pulp, afbraakmateriaal, oude metalen. -/
  mestOfAfval : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:13 lid 1 onder a–d. Onder c verwijst naar "kampeermiddelen als bedoeld in artikel
4:17": die verwijzing bestaat; 4:17 definieert het begrip "in deze afdeling" (afd. 5), maar de
uitdrukkelijke verwijzing maakt het ook in afd. 4 bruikbaar. -/
@[artikel "4:13" 1]
def art4_13_lid1_categorie (v : Art4_13_Voorwerp) : Bool :=
  v.onbruikbaarVoerOfVaartuig ||
  (v.onderkomen.voertuig.any (fun m => decide (H1.art1_1_motorvoertuig m ∨ H1.art1_1_bromfiets m)) ||
    v.onderdeelVanBromfietsOfMotorvoertuig) ||
  ((art4_17_kampeermiddel v.onderkomen || v.onderdeelVanKampeermiddel) && v.commercieel) ||
  v.mestOfAfval

/-- Situatie bij 4:13. -/
@[artikel "4:13"]
structure Art4_13_Situatie where
  voorwerp : Art4_13_Voorwerp
  opgeslagenGeplaatstOfAanwezig : Bool := true
  dag : Dag := voorbeelddag.nr
  plek : Locatie
  /-- De aanwijzingen van het college. Op 9 februari 2024 is geen besluit gevonden. -/
  aanwijzingen : List Aanwijzingsbesluit
  /-- De bedrijvigheid waarbinnen de opslag plaatsvindt, voor "buiten een inrichting". -/
  bedrijvigheid : Option Bedrijvigheid := none
  inOpenlucht : Bool := true
  plaats : H1.Plaats := {}
  /-- Lid 3, Omgevingswet: de activiteit waar de opslag bij hoort (`mba`: de feiten waarmee het Bal
  bepaalt of zij is aangewezen en de opslag omvat), en een opslag van mest of voer. -/
  activiteit : Activiteitfeiten := { aard := .wonen, plaats := .openErfOfTerrein }
  agrarischeOpslag : Option Wetgeving.InvoeringsbesluitOmgevingswet.Agrarischeopslag := none
  /-- De overlast die de opslag geeft of kan geven (feit). -/
  overlast : List Wetgeving.InvoeringsbesluitOmgevingswet.Overlast := [.uiterlijkAanzien]
  /-- Lid 3, Zuid-Hollandse Omgevingsverordening: ligging op de kaart en soort opslag. -/
  grondwatergebied : Option Wetgeving.ZuidHollandseOmgevingsverordening.Grondwatergebied := none
  grondwateractiviteit :
    Option Wetgeving.ZuidHollandseOmgevingsverordening.Grondwateractiviteit := none

/-- APV 4:13 lid 3: de Omgevingswet of de Zuid-Hollandse Omgevingsverordening voorziet erin. -/
@[artikel "4:13" 3]
def art4_13_lid3_uitgezonderd (s : Art4_13_Situatie) : Bool :=
  Samenloop.apv4_13_voorziet kapstokTelt s.activiteit s.agrarischeOpslag
      s.overlast ||
    s.grondwateractiviteit.any
      (Wetgeving.ZuidHollandseOmgevingsverordening.art3_37_art3_50_aangewezen s.grondwatergebied)

/-- APV 4:13 lid 1 en 3: overtreding van het opslagverbod. -/
@[artikel "4:13"]
def art4_13_overtreding (s : Art4_13_Situatie) : Bool :=
  s.opgeslagenGeplaatstOfAanwezig && aangewezenOp s.aanwijzingen s.plek s.dag &&
    buitenInrichting s.bedrijvigheid &&
    (s.inOpenlucht || !decide (H1.art1_1_weg s.plaats)) &&
    art4_13_lid1_categorie s.voorwerp && !art4_13_lid3_uitgezonderd s

/-- APV 4:13 lid 1–2. De nadere regels horen bij een aanwijzing van het college voor ten
minste één genoemd belang. De concrete regels komen uit het aanwijzingsbesluit. -/
@[artikel "4:13" 2]
def art4_13_lid2_magNadereRegelsStellen (orgaan : Bestuursorgaan)
    (bijAanwijzing uiterlijkAanzien overlast openbareGezondheid : Bool) : Prop :=
  orgaan =.college ∧ bijAanwijzing = true ∧ (uiterlijkAanzien || overlast || openbareGezondheid) = true

/-- **Eén belang is genoeg voor nadere regels over opslag, maar zonder belang of zonder aanwijzing kan het niet.** -/
theorem art4_13_lid2_eenBelang (u v w : Bool) :
    (art4_13_lid2_magNadereRegelsStellen .college true u v w ↔ u = true ∨ v = true ∨ w = true) ∧
    ¬ art4_13_lid2_magNadereRegelsStellen .college false u v w ∧ ¬ art4_13_lid2_magNadereRegelsStellen .burgemeester true u v w := by
  simp [art4_13_lid2_magNadereRegelsStellen, or_assoc]

/-- Een verzonnen aanwijzing voor de voorbeelden. -/
def voorbeeldOpslagbesluit : Aanwijzingsbesluit :=
  { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["Havenweg"] }

/-- Een caravan (geen motorvoertuig) voor eigen gebruik valt niet onder 4:13: onder c eist een
commercieel doel. -/
theorem art4_13_caravan_eigen_gebruik_toegestaan :
    art4_13_overtreding
      { voorwerp := { onderkomen := voorbeeldCaravan }, plek := "Havenweg"
        aanwijzingen := [voorbeeldOpslagbesluit] } = false := by decide +kernel

/-- Een camper is een motorvoertuig. Hij valt daardoor onder b, ook als hij voor
eigen gebruik staat: de beperking "voor een commercieel doel" van onder c werkt voor campers
niet. -/
theorem art4_13_camper_altijd_onder_b :
    art4_13_overtreding
      { voorwerp := { onderkomen := voorbeeldCamper }, plek := "Havenweg"
        aanwijzingen := [voorbeeldOpslagbesluit] } = true := by decide +kernel

/-- Buiten een aangewezen plaats is opslag nooit in strijd met 4:13; zonder besluit dus nergens. -/
theorem art4_13_alleen_aangewezen (s : Art4_13_Situatie)
    (h : aangewezenOp s.aanwijzingen s.plek s.dag = false) : art4_13_overtreding s = false := by
  simp [art4_13_overtreding, h]

/-- Lid 3: oud ijzer op een erf dat alleen lelijk is, valt onder 4:13. Geeft het ook stank, dan
regelt art. 22.20 van het omgevingsplan het. Een wrak in een grondwaterbeschermingszone laten
demonteren regelt de provincie. -/
theorem art4_13_lid3_voorzien :
    let s : Art4_13_Situatie :=
      { voorwerp := { mestOfAfval := true }, plek := "Havenweg"
        aanwijzingen := [voorbeeldOpslagbesluit] }
    art4_13_overtreding s = true ∧
    art4_13_overtreding { s with overlast := [.uiterlijkAanzien, .rookOfStank] } = false ∧
    art4_13_overtreding { s with grondwatergebied := some .grondwaterbeschermingszone
                                 grondwateractiviteit := some (.afvalOpslaan false) } = false ∧
    art4_13_overtreding { s with grondwateractiviteit := some (.afvalOpslaan false) } = true := by
  decide +kernel

/-- **De mesthoop van een boer op een aangewezen plaats.** In een grondwaterbeschermingszone regelt de provincie de mest van eigen vee niet, zodat APV 4:13
daar geldt. In een waterwingebied verbiedt de provincie de opslag zelf en wijkt de APV. -/
theorem art4_13_mesthoop :
    let s (g : Wetgeving.ZuidHollandseOmgevingsverordening.Grondwatergebied) : Art4_13_Situatie :=
      { voorwerp := { mestOfAfval := true }, plek := "Havenweg", aanwijzingen := [voorbeeldOpslagbesluit]
        grondwatergebied := some g, grondwateractiviteit := some (.mestOpslaan (.dierlijk true)) }
    art4_13_overtreding (s .grondwaterbeschermingszone) = true ∧ art4_13_overtreding (s .waterwingebied) = false ∧
      Wetgeving.ZuidHollandseOmgevingsverordening.art3_45_art3_51_verboden (some .waterwingebied) (.mestOpslaan (.dierlijk true)) = true := by
  decide +kernel

/-- **Bevinding.** Het college mag plaatsen aanwijzen voor het uiterlijk aanzien, tegen overlast en
voor de openbare gezondheid. Op een erf of terrein of bij een bouwwerk blijft daarvan alleen het
uiterlijk aanzien over: iedere andere overlast regelt het omgevingsplan (`kapstokTelt`). -/
theorem art4_13_erf_alleen_uiterlijk_aanzien (s : Art4_13_Situatie)
    (hp : s.activiteit.plaats = .openErfOfTerrein ∨ s.activiteit.plaats = .bouwwerk)
    (o : Wetgeving.InvoeringsbesluitOmgevingswet.Overlast) (ho : o ∈ s.overlast)
    (hu : o ≠ .uiterlijkAanzien) : art4_13_overtreding s = false := by
  have h : s.overlast.any
      (Samenloop.overlast_voorziet kapstokTelt s.activiteit) = true := by
    refine List.any_eq_true.2 ⟨o, ho, ?_⟩
    rcases hp with hp | hp <;>
      simp [Samenloop.overlast_voorziet, kapstokTelt,
        Wetgeving.InvoeringsbesluitOmgevingswet.bruidsschat_voorziet,
        Wetgeving.InvoeringsbesluitOmgevingswet.art22_18_regelt,
        Wetgeving.InvoeringsbesluitOmgevingswet.art22_20_regelt, hp, hu]
  simp [art4_13_overtreding, art4_13_lid3_uitgezonderd, Samenloop.apv4_13_voorziet, h]

/-! ## 4:15 Hinderlijke of gevaarlijke reclame -/

/-- **Interpretatiekeuze** bij 4:15 lid 2. Het Activiteitenbesluit is op 1 januari 2024 vervallen.
4:1 zegt alleen voor afdeling 1 dat de tekst van 31 december 2023 blijft gelden; 4:15 zwijgt. -/
inductive Lezing4_15 where
  /-- Lees de verwijzing zoals in 4:1: het besluit zoals het op 31 december 2023 luidde. -/
  | oudeTekst
  /-- Een vervallen besluit "voorziet" nergens meer in: lid 2 is leeg. -/
  | vervallen
  deriving DecidableEq, Repr

/-- APV 4:15 lid 2: het Activiteitenbesluit voorziet erin. -/
@[artikel "4:15" 2]
def art4_15_lid2_voorzien (lezing : Lezing4_15)
    (licht : Option Wetgeving.ActiviteitenbesluitMilieubeheer.Lichthinder) : Bool :=
  lezing == .oudeTekst && licht.any Wetgeving.ActiviteitenbesluitMilieubeheer.reclame_voorziet

/-- APV 4:15 lid 1–2: handelsreclame op of aan een onroerende zaak waardoor het verkeer in
gevaar wordt gebracht of ernstige hinder voor de omgeving ontstaat, tenzij het
Activiteitenbesluit erin voorziet. Dat besluit noemt reclame niet en werkt alleen via de zorgplicht
tegen lichthinder; `licht`: de feiten daarvoor, `none` als de reclame geen licht van een inrichting
geeft. Of het licht van een inrichting komt en van welk type, volgt uit de feiten (`art1_2_type`). `zaak`: waar de reclame op of aan zit; "onroerend" volgt art. 3:3 BW. `lezing`: of het vervallen besluit nog telt. -/
@[artikel "4:15"]
def art4_15_overtreding (lezing : Lezing4_15) (reclame : H1.Aanprijzing) (zaak : Wetgeving.BurgerlijkWetboek.Object)
    (doorOpschriftAankondigingOfAfbeelding verkeersgevaar ernstigeHinder : Bool)
    (licht : Option Wetgeving.ActiviteitenbesluitMilieubeheer.Lichthinder) : Prop :=
  H1.art1_1_handelsreclame reclame ∧ Wetgeving.BurgerlijkWetboek.art3_3_onroerend zaak = true ∧
    doorOpschriftAankondigingOfAfbeelding = true ∧ (verkeersgevaar || ernstigeHinder) = true ∧
    art4_15_lid2_voorzien lezing licht = false

/-- Is lid 2 leeg, dan geldt het verbod voor iedere hinderlijke reclame. Het geldt dus minstens zo
ver als in de andere lezing. -/
theorem art4_15_vervallen_ruimer (r : H1.Aanprijzing) (z : Wetgeving.BurgerlijkWetboek.Object)
    (a b c : Bool) (l : Option Wetgeving.ActiviteitenbesluitMilieubeheer.Lichthinder)
    (x : Lezing4_15) (h : art4_15_overtreding x r z a b c l) :
    art4_15_overtreding .vervallen r z a b c l :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, rfl⟩

/-- Een hinderlijke lichtbak aan een café (type A of B) valt in de oude tekst onder het
Activiteitenbesluit, en is dat besluit vervallen, dan onder 4:15. Dezelfde
lichtbak aan een kleine bed and breakfast (geen aangewezen inrichting), of een hinderlijk doek, valt onder 4:15. Hinderlijke reclame
op een losse marktkraam niet: die is roerend. -/
theorem art4_15_lichtbak :
    let r : H1.Aanprijzing := ⟨true, .goederen, True⟩
    let pand := Wetgeving.BurgerlijkWetboek.voorbeeldWoning
    let licht (b : Bedrijvigheid) : Option Wetgeving.ActiviteitenbesluitMilieubeheer.Lichthinder :=
      some { inrichting := some { bedrijvigheid := b }, lichthinder := true }
    ¬ art4_15_overtreding .oudeTekst r pand true false true (licht voorbeeldCafebedrijf) ∧
    art4_15_overtreding .vervallen r pand true false true (licht voorbeeldCafebedrijf) ∧
    art4_15_overtreding .oudeTekst r pand true false true (licht { voorbeeldCafebedrijf with
      kenmerken := { activiteiten := [.horeca (some 6) 0] } }) ∧
    art4_15_overtreding .oudeTekst r pand true false true none ∧
    ¬ art4_15_overtreding .oudeTekst r Wetgeving.BurgerlijkWetboek.voorbeeldKraam true false true none := by
  refine ⟨fun h => absurd h.2.2.2.2 (by decide), ?_, ?_, ?_, fun h => absurd h.2.1 (by decide)⟩ <;>
    exact ⟨⟨rfl, by decide, trivial⟩, by decide, rfl, rfl, by decide⟩

/-! ## 4:18 en 4:19 Kamperen buiten kampeerterreinen -/

/-- Situatie bij 4:18. -/
@[artikel "4:18"]
structure Art4_18_Situatie where
  middel : Onderkomen
  /-- Geplaatst (of geplaatst gehouden) ten behoeve van recreatief nachtverblijf. -/
  voorRecreatiefNachtverblijf : Bool := true
  dag : Dag := voorbeelddag.nr
  terrein : Locatie
  /-- De bestemmingsplannen en andere besluiten voor deze plaats, op te zoeken per perceel. Zij
  vormen op 9 februari 2024 het lokale deel van het omgevingsplan. -/
  omgevingsplan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie
  /-- Lid 2: wie het kampeermiddel plaatst, wie zeggenschap over het terrein heeft, en of het voor
  eigen gebruik is. -/
  plaatser : Nat := 0
  zeggenschap : List (H1.Zeggenschap Nat Locatie) := []
  voorEigenGebruik : Bool := false
  /-- Lid 3: ontheffing van het college. -/
  ontheffing : Bool := false
  /-- 4:19 lid 1: de aanwijzingen van het college. Het besluit dat nu geldt, is `art4_19_besluit`. -/
  aanwijzingen : List Aanwijzingsbesluit

/-- APV 4:18 lid 1: op een kampeerterrein dat als zodanig in het omgevingsplan is (mede) bestemd. -/
@[artikel "4:18" 1]
def art4_18_lid1_opKampeerterrein (s : Art4_18_Situatie) : Bool :=
  Wetgeving.OmgevingsplanNissewaard.kampeerterreinBestemd s.omgevingsplan s.dag s.terrein

/-- APV 4:18 lid 2: "voor eigen gebruik door de rechthebbende op een terrein" (APV 1:1). -/
@[artikel "4:18" 2]
def art4_18_lid2_eigenGebruik (s : Art4_18_Situatie) : Bool :=
  s.voorEigenGebruik && decide (H1.art1_1_rechthebbende s.zeggenschap s.plaatser s.terrein)

/-- APV 4:19 lid 1: "Artikel 4:18, eerste lid, is niet van toepassing op door het college
aangewezen plaatsen." (Verwijzing bestaat en klopt.) -/
@[artikel "4:19" 1]
def art4_19_lid1_uitgezonderd (s : Art4_18_Situatie) : Bool :=
  aangewezenOp s.aanwijzingen s.terrein s.dag

/-- APV 4:19 lid 1: de camperplaatsen die het college heeft aangewezen, uit het Aanwijzingsbesluit camperplaatsen. -/
@[artikel "4:19" 1]
def art4_19_besluit : Aanwijzingsbesluit where
  looptijd := Wetgeving.CamperplaatsenNissewaard.art5_looptijd
  locaties := Wetgeving.CamperplaatsenNissewaard.Locatie.alle.map (·.adres)

/-- APV 4:18 lid 1–3 met 4:19 lid 1: overtreding van het kampeerverbod. -/
@[artikel "4:18"]
def art4_18_overtreding (s : Art4_18_Situatie) : Bool :=
  art4_17_kampeermiddel s.middel && s.voorRecreatiefNachtverblijf &&
    !art4_18_lid1_opKampeerterrein s && !art4_18_lid2_eigenGebruik s && !s.ontheffing &&
    !art4_19_lid1_uitgezonderd s

/-- APV 4:19 lid 2: het college kan nadere regels stellen "ter bescherming van de belangen
genoemd in artikel 4:18, vierde lid". Die verwijzing bestaat en wijst precies natuur en
landschap en stadsgezicht aan (niet de 1:8-belangen, die 4:18 lid 4 "onverminderd" laat). -/
@[artikel "4:19" 2]
def art4_19_lid2_belang : Weigeringsgrond → Bool
  | .natuurEnLandschap | .stadsgezicht => true
  | _ => false

/-- APV 4:18 lid 4 neemt ook de algemene indieningsgrond uit APV 1:8 lid 2 mee. -/
@[artikel "4:18" 4]
def art4_18_lid4_magOntheffingWeigeren (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (beschermtNatuurEnLandschap beschermtStadsgezicht : Bool) : Prop :=
  H1.Art1_8_Grond a o ∨ (beschermtNatuurEnLandschap || beschermtStadsgezicht) = true

/-- APV 4:19 lid 2: het college kan bij de aanwijzing regels stellen voor de genoemde belangen. -/
@[artikel "4:19" 2]
def art4_19_lid2_magNadereRegelsStellen (orgaan : Bestuursorgaan)
    (bijAanwijzing : Bool) (grond : Weigeringsgrond) : Prop :=
  orgaan =.college ∧ bijAanwijzing = true ∧ art4_19_lid2_belang grond = true

/-- De belangen van 4:19 lid 2 zijn deelverzameling van de weigeringsgronden van 4:18 lid 4. -/
theorem art4_19_lid2_binnen_art4_18_lid4 (g : Weigeringsgrond) :
    art4_19_lid2_belang g = true → art4_18_lid4_grond g = true := by
  cases g <;> simp [art4_19_lid2_belang, art4_18_lid4_grond]

/-- Een tent op een perceel van eigenaar 1. De voorbeelden nemen aan dat het omgevingsplan daar geen
kampeerterrein kent; dat is per perceel op te zoeken. -/
def voorbeeldTent : Art4_18_Situatie :=
  { middel := { bestemdOfOpgericht := true }, terrein := "Achterweg 1", voorEigenGebruik := true
    omgevingsplan := {}, aanwijzingen := []
    zeggenschap := [⟨1, "Achterweg 1", Wetgeving.BurgerlijkWetboek.voorbeeldPerceel,
      some .eigendom⟩] }

/-- Een tent in de eigen tuin voor eigen gebruik is toegestaan (lid 2). Een ander dan de eigenaar mag
dat daar niet, ook niet voor eigen gebruik. -/
theorem art4_18_eigen_tuin :
    art4_18_overtreding { voorbeeldTent with plaatser := 1 } = false ∧
    art4_18_overtreding { voorbeeldTent with plaatser := 2 } = true := by decide +kernel

/-- Lid 1 volgt het omgevingsplan: een (verzonnen) bestemmingsplan dat op "Achterweg 1" kamperen
toelaat, maakt daarvan een kampeerterrein; op een ander perceel werkt het niet. -/
theorem art4_18_bestemmingsplan :
    let plan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie := { besluiten := [
      { figuur := .bestemmingsplan, inwerkingtreding := 0
        regels := [{ bron := "voorbeeld", geldtOp := (· == "Achterweg 1")
                     werking := .functie fun a => a.gebruik == .kamperen }] }] }
    let s (terrein : Locatie) : Art4_18_Situatie :=
      { middel := { bestemdOfOpgericht := true }, terrein, omgevingsplan := plan
        aanwijzingen := [] }
    art4_18_overtreding (s "Achterweg 1") = false ∧
    art4_18_overtreding (s "Achterweg 3") = true := by decide +kernel

/-- **Kamperen met een camper nu.** Sinds 19 december 2025 mag het buiten een kampeerterrein op twee plaatsen: aan de Hongerlandsedijk in
Spijkenisse en de Stompaardsedijk in Simonshaven. Een dag eerder en op andere plekken is het verboden. -/
theorem art4_19_camperplaatsen (plek : Wetgeving.CamperplaatsenNissewaard.Locatie) :
    let s (terrein : Locatie) (d : Datum) : Art4_18_Situatie :=
      { middel := voorbeeldCamper, terrein, dag := d.nr, omgevingsplan := {}, aanwijzingen := [art4_19_besluit] }
    art4_18_overtreding (s plek.adres peildatum) = false ∧ art4_18_overtreding (s plek.adres ⟨2025, 12, 19⟩) = false ∧
    art4_18_overtreding (s plek.adres ⟨2025, 12, 18⟩) = true ∧ art4_18_overtreding (s "elders" peildatum) = true := by
  cases plek <;> decide +kernel

/-- Elk van de uitzonderingen (kampeerterrein, eigen gebruik, ontheffing, aanwijzing) sluit
een overtreding uit. -/
theorem art4_18_uitzonderingen (s : Art4_18_Situatie)
    (h : art4_18_lid1_opKampeerterrein s || art4_18_lid2_eigenGebruik s || s.ontheffing ||
      art4_19_lid1_uitgezonderd s) : art4_18_overtreding s = false := by
  simp only [Bool.or_eq_true] at h
  rcases h with ((ht | he) | ho) | ha <;> simp [art4_18_overtreding, *]

/-- Slapen in een geparkeerde personenauto buiten een kampeerterrein valt onder 4:18
(gevolg van de ruime definitie in 4:17). -/
theorem art4_18_slapen_in_auto :
    art4_18_overtreding
      { middel := { voertuig := some { rvv := Wetgeving.RVV1990.voorbeeldAuto }
                    kanWordenGebruikt := true, gebruikt := true }
        terrein := "parkeerplaats", omgevingsplan := {}, aanwijzingen := [] } = true := by decide +kernel

/-
Kruisverwijzingen in 4:6–4:19 (gecontroleerd):
* 4:11 lid 2 → 1:8: bestaat (H1). "In afwijking van" tegenover 4:18 lid 4 "onverminderd".
* 4:11 lid 3 onder a → "artikel 4:10, eerste lid, aanhef en onder b": bestaat, klopt.
* 4:13 lid 1 onder c → 4:17: bestaat, klopt.
* 4:19 lid 1 → 4:18 lid 1: bestaat, klopt. 4:19 lid 2 → 4:18 lid 4: bestaat, klopt.
* 4:18 lid 4 → 1:8: bestaat.
* 4:6c → art. 1 RVV 1990, trefwoord "vrachtauto"; de APV-verwijzing "onder a" is verouderd.
* 4:9b lid 3 → "vaartuigen als bedoeld in de Wet luchtvaart": de Wet luchtvaart spreekt van
  *luchtvaartuigen*.
* 4:15 lid 2 → Activiteitenbesluit milieubeheer: vervallen op 1 januari 2024, zonder dat de APV een
  datum noemt (anders dan in 4:1).
-/

end Wetgeving.APVNissewaard2020.H4
