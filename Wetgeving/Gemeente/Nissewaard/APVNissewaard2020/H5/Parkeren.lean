import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Definities
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BesluitVoertuigen.H03.Keuringsplicht
import Wetgeving.Gemeente.Nissewaard.FietsenstallingStationNissewaard.H01.Stalling
import Wetgeving.Gemeente.Nissewaard.ParkeerexcessenGroteVoertuigenNissewaard.Regeling
import Wetgeving.Rijk.RegelingVoertuigen.H01.Kampeerwagen
import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Wegen
import Wetgeving.Waterschap.HollandseDelta.WaterschapsverordeningHollandseDelta.H05.Wegen

/-!
# Hoofdstuk 5, afdeling 1 — Parkeerexcessen en stopverbod (art. 5:2 – 5:12)

Brontekst: `bron/tekst/H5.md`. Art. 5:1 is vervallen.

Opzet: per artikel een structuur met de feiten van een situatie (open normen zoals "naar het
oordeel van het college schadelijk" zijn `Bool`-velden: het bestuursorgaan stelt ze vast), en
een beslisfunctie `…_overtreding` die `true` geeft als het verbod geldt, geen uitzondering van
toepassing is en er geen ontheffing is. Alles is `Bool`, dus voorbeelden gaan met `decide`.

"Voertuig", "parkeren" en "weg" zijn de begrippen van APV 1:1 (`Standplaats`). De aanwijzingen van
het college komen uit het besluit zelf (5:8 lid 2 en 5:8a) of, waar geen besluit is gevonden, als
parameter binnen (`Aanwijzingsbesluit`).

Maten zijn in **centimeters**, afstanden in **meters** (5:2) of centimeters (5:9).
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-! ## Parkeren op de weg -/

/-- Een voertuig dat ergens stilstaat. -/
structure Stand where
  stilstand : H1.Stilstand
  plaats : H1.Plaats
  deriving DecidableEq, Repr

/-- Een APV-voertuig (1:1) staat geparkeerd (1:1, RVV art. 1). -/
def Stand.geparkeerd (s : Stand) : Bool :=
  decide (H1.art1_1_voertuig s.stilstand.vervoermiddel) && decide (H1.art1_1_parkeren s.stilstand)

/-- "Op de weg parkeren", met de weg van 1:1 (Wegenverkeerswet 1994). -/
def Stand.opDeWegGeparkeerd (s : Stand) : Bool :=
  s.geparkeerd && decide (H1.art1_1_weg s.plaats)

/-- Een voertuig dat een uur op straat staat zonder in- of uitstappen, laden of lossen. -/
def standOpStraat (v : H1.Vervoermiddel) : Stand :=
  ⟨⟨v, 60, 0⟩, { wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }⟩

def voorbeeldAutoOpStraat : Stand := standOpStraat { rvv := Wetgeving.RVV1990.voorbeeldAuto }

example : voorbeeldAutoOpStraat.opDeWegGeparkeerd = true ∧
    ({ voorbeeldAutoOpStraat with plaats := {} } : Stand).opDeWegGeparkeerd = false := by decide

/-! ## APV 5:2 Voertuigen van autobedrijf en dergelijke -/

/-- De bedrijfsactiviteiten van APV 5:2 lid 3 ("stallen, herstellen, slopen, verhuren of
verhandelen"), plus de twee vormen die volgens lid 1 als verhuren gelden. -/
@[artikel "5:2"]
inductive Art5_2_Activiteit where
  | stallen
  | herstellen
  | slopen
  | verhuren
  | verhandelen
  /-- APV 5:2 lid 1 onder a: een voertuig gebruiken voor het geven van lessen. -/
  | lesgeven
  /-- APV 5:2 lid 1 onder b: een voertuig gebruiken voor het vervoeren van personen tegen
  betaling. -/
  | betaaldPersonenvervoer
  | overig
  deriving DecidableEq, Repr

/-- APV 5:2 lid 1: "Onder verhuren … wordt mede verstaan" lesgeven (a) en betaald
personenvervoer (b). -/
@[artikel "5:2" 1]
def art5_2_lid1_geldtAlsVerhuren : Art5_2_Activiteit → Bool
  | .verhuren | .lesgeven | .betaaldPersonenvervoer => true
  | _ => false

/-- APV 5:2 lid 3, aanhef: de activiteit is er een van "stallen, herstellen, slopen, verhuren
of verhandelen" (verhuren in de ruime zin van lid 1). -/
@[artikel "5:2" 3]
def art5_2_lid3_relevanteActiviteit (a : Art5_2_Activiteit) : Bool :=
  match a with
  | .stallen | .herstellen | .slopen | .verhandelen => true
  | a => art5_2_lid1_geldtAlsVerhuren a

/-- **Een rijschool en een taxibedrijf vallen onder het verbod, een bakker niet**: alleen wie iets met voertuigen zelf doet, en lesgeven en
betaald vervoer tellen als verhuren. -/
theorem art5_2_lid1_rijschoolEnTaxi (a : Art5_2_Activiteit) :
    (art5_2_lid1_geldtAlsVerhuren a = true ↔ a = .verhuren ∨ a = .lesgeven ∨ a = .betaaldPersonenvervoer) ∧
    (art5_2_lid3_relevanteActiviteit a = false ↔ a = .overig) := by
  cases a <;> decide

/-- APV 5:2 lid 3, aanhef: de normadressaat, "degene die er zijn bedrijf, nevenbedrijf dan wel
een gewoonte van maakt voertuigen te stallen, te herstellen, te slopen, te verhuren of te
verhandelen". -/
@[artikel "5:2" 3]
structure Art5_2_Persoon where
  /-- Maakt er een bedrijf, nevenbedrijf of gewoonte van. -/
  bedrijfsmatig : Bool
  activiteiten : List Art5_2_Activiteit
  deriving Repr

/-- APV 5:2 lid 3, aanhef: valt de persoon onder het verbod? -/
@[artikel "5:2" 3]
def art5_2_lid3_normadressaat (p : Art5_2_Persoon) : Bool :=
  p.bedrijfsmatig && p.activiteiten.any art5_2_lid3_relevanteActiviteit

/-- Een voertuig in de situatie van APV 5:2. Posities in hele meters. -/
@[artikel "5:2"]
structure Art5_2_Voertuig where
  x : Int
  y : Int
  stand : Stand
  /-- "die hem toebehoren of zijn toevertrouwd" (lid 3 onder a). -/
  toebehorendOfToevertrouwd : Bool
  /-- Lid 2 onder a: `some n` als er op dit moment herstel- of onderhoudswerk aan het voertuig
  gebeurt dat in totaal `n` minuten vergt; `none` als er niet aan gewerkt wordt. -/
  herstelMinutenTotaal : Option Nat := none
  /-- Lid 2 onder b: voor persoonlijk gebruik van de persoon uit lid 3. -/
  persoonlijkGebruik : Bool := false
  deriving Repr

/-- APV 5:2 lid 2: voertuigen die "niet gerekend" worden tot de voertuigen van dit artikel:
(a) waaraan op dit moment herstel- of onderhoudswerk gebeurt van in totaal niet meer dan een
uur; (b) voor persoonlijk gebruik. -/
@[artikel "5:2" 2]
def art5_2_lid2_uitgezonderd (v : Art5_2_Voertuig) : Bool :=
  (match v.herstelMinutenTotaal with
   | some n => decide (n ≤ 60)
   | none => false) || v.persoonlijkGebruik

/-- APV 5:2 lid 3 onder a: telt het voertuig mee voor de "drie of meer voertuigen"? -/
@[artikel "5:2" 3]
def art5_2_lid3a_telt (v : Art5_2_Voertuig) : Bool :=
  v.stand.opDeWegGeparkeerd && v.toebehorendOfToevertrouwd && !art5_2_lid2_uitgezonderd v

/-- `v` ligt binnen een cirkel met straal `r` meter rond `c`. **Interpretatie:** "binnen" is
inclusief de rand (afstand ≤ r). -/
def binnenStraal (r : Nat) (c v : Art5_2_Voertuig) : Bool :=
  decide ((v.x - c.x) * (v.x - c.x) + (v.y - c.y) * (v.y - c.y) ≤ ((r * r : Nat) : Int))

/-- APV 5:2 lid 3 onder a: "drie of meer voertuigen … op de weg te parkeren binnen een cirkel
met een straal van 50 meter met als middelpunt een van deze voertuigen". Het middelpunt-voertuig
telt zelf mee (het is "een van deze voertuigen"). -/
@[artikel "5:2" 3]
def art5_2_lid3a_verboden (vs : List Art5_2_Voertuig) : Bool :=
  let ts := vs.filter art5_2_lid3a_telt
  ts.any fun c => decide (3 ≤ (ts.filter (binnenStraal 50 c)).length)

/-- APV 5:2 lid 3 en lid 4: overtreding van lid 3 onder a of b, door een normadressaat, zonder
ontheffing voor de betrokken gedraging. Lid 4 kan op beide onderdelen worden toegepast.
Het werkplaatsfeit betreft een voertuig dat niet onder lid 2 is uitgezonderd. -/
@[artikel "5:2" 3]
def art5_2_overtreding (p : Art5_2_Persoon) (vs : List Art5_2_Voertuig)
    (wegAlsWerkplaats ontheffingParkeren ontheffingWerkplaats : Bool) : Bool :=
  art5_2_lid3_normadressaat p &&
    ((art5_2_lid3a_verboden vs && !ontheffingParkeren) ||
      (wegAlsWerkplaats && !ontheffingWerkplaats))

/-- APV 5:2 lid 5: op de ontheffing is § 4.1.3.3 Awb **niet** van toepassing. -/
@[artikel "5:2" 5]
def art5_2_lid5_fictie : H1.LexSilentio := { artikel := .nietVanToepassing }

/-- Met minder dan drie meetellende voertuigen kan lid 3 onder a nooit overtreden worden. -/
theorem art5_2_lid3a_minder_dan_drie (vs : List Art5_2_Voertuig)
    (h : (vs.filter art5_2_lid3a_telt).length < 3) : art5_2_lid3a_verboden vs = false := by
  unfold art5_2_lid3a_verboden
  simp only [List.any_eq_false, decide_eq_true_eq]
  intro c _
  have := List.length_filter_le (binnenStraal 50 c) (vs.filter art5_2_lid3a_telt)
  omega

/-- Een voertuig dat lid 2 uitzondert, verandert niets aan de uitkomst van lid 3 onder a. -/
theorem art5_2_lid2_uitgezonderd_telt_niet (v : Art5_2_Voertuig) (vs : List Art5_2_Voertuig)
    (h : art5_2_lid2_uitgezonderd v = true) :
    art5_2_lid3a_verboden (v :: vs) = art5_2_lid3a_verboden vs := by
  have : art5_2_lid3a_telt v = false := by simp [art5_2_lid3a_telt, h]
  simp [art5_2_lid3a_verboden, this]

/-- Een rijschool (bedrijfsmatig lesgeven) valt via lid 1 onder het verbod; iemand die alleen
privé lesgeeft niet. -/
example : art5_2_lid3_normadressaat ⟨true, [.lesgeven]⟩ = true := by decide
example : art5_2_lid3_normadressaat ⟨false, [.lesgeven]⟩ = false := by decide

/-- Omdat het middelpunt een van de voertuigen is, mogen de buitenste twee voertuigen 100 meter
uit elkaar staan: 0 m, 50 m en 100 m is een overtreding. -/
theorem art5_2_lid3a_reikwijdte_100m :
    art5_2_lid3a_verboden
      [⟨0, 0, voorbeeldAutoOpStraat, true, none, false⟩,
        ⟨50, 0, voorbeeldAutoOpStraat, true, none, false⟩,
       ⟨100, 0, voorbeeldAutoOpStraat, true, none, false⟩] = true := by decide

/-- Drie auto's die 60 meter uit elkaar staan: geen overtreding. -/
example : art5_2_lid3a_verboden
    [⟨0, 0, voorbeeldAutoOpStraat, true, none, false⟩,
      ⟨60, 0, voorbeeldAutoOpStraat, true, none, false⟩,
     ⟨120, 0, voorbeeldAutoOpStraat, true, none, false⟩] = false := by decide

/-- Een van de drie auto's krijgt een snelle reparatie (45 minuten): geen overtreding. Duurt de
reparatie 90 minuten, dan telt de auto wel mee. -/
example : art5_2_lid3a_verboden
    [⟨0, 0, voorbeeldAutoOpStraat, true, some 45, false⟩,
      ⟨10, 0, voorbeeldAutoOpStraat, true, none, false⟩,
     ⟨20, 0, voorbeeldAutoOpStraat, true, none, false⟩] = false := by decide
example : art5_2_lid3a_verboden
    [⟨0, 0, voorbeeldAutoOpStraat, true, some 90, false⟩,
      ⟨10, 0, voorbeeldAutoOpStraat, true, none, false⟩,
     ⟨20, 0, voorbeeldAutoOpStraat, true, none, false⟩] = true := by decide

/-! ## APV 5:3 Te koop aanbieden van voertuigen -/

/-- Feiten bij APV 5:3. -/
@[artikel "5:3"]
structure Art5_3_Situatie where
  stand : Stand
  /-- De weg, zoals een aanwijzingsbesluit hem aanduidt. -/
  locatie : Locatie
  dag : Dag
  /-- "met het kennelijke doel het te koop aan te bieden of te verhandelen" (open norm). -/
  kennelijkVerkoopdoel : Bool
  /-- Ontheffing van het college (lid 2). -/
  ontheffing : Bool := false
  deriving Repr

/-- APV 5:3 lid 1 en 2: overtreding. Voor lid 1 is geen aanwijzingsbesluit gevonden; de besluiten
zijn een parameter. -/
@[artikel "5:3"]
def art5_3_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_3_Situatie) : Bool :=
  s.stand.opDeWegGeparkeerd && aangewezenOp besluiten s.locatie s.dag &&
    s.kennelijkVerkoopdoel && !s.ontheffing

/-- Zolang het college geen weg heeft aangewezen, heeft 5:3 geen werking. -/
theorem art5_3_zonder_besluit (s : Art5_3_Situatie) : art5_3_overtreding [] s = false := by
  simp [art5_3_overtreding]

/-- De auto met een bordje "te koop" op een aangewezen weg. -/
example :
    let b : Aanwijzingsbesluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["Hoofdweg"] }
    let s : Art5_3_Situatie := { stand := voorbeeldAutoOpStraat, locatie := "Hoofdweg"
                                 dag := voorbeelddag.nr, kennelijkVerkoopdoel := true }
    art5_3_overtreding [b] s = true ∧
      art5_3_overtreding [b] { s with locatie := "Dorpsstraat" } = false := by decide +kernel

/-- APV 5:3 lid 3: § 4.1.3.3 Awb **niet** van toepassing. -/
@[artikel "5:3" 3]
def art5_3_lid3_fictie : H1.LexSilentio := { artikel := .nietVanToepassing }

/-! ## APV 5:4 Defecte voertuigen -/

/-- Feiten bij APV 5:4. -/
@[artikel "5:4"]
structure Art5_4_Situatie where
  /-- Er kan of mag niet mee gereden worden door "andere dan eenvoudig te verhelpen gebreken". -/
  nietEenvoudigTeVerhelpenGebrek : Bool
  /-- Het voertuig en de plek waar het staat. -/
  stand : Stand := voorbeeldAutoOpStraat
  /-- De periode waarin het voertuig daar onafgebroken geparkeerd staat. -/
  periode : Periode

/-- APV 5:4: verboden een defect voertuig "langer dan drie achtereenvolgende dagen op de weg te
parkeren". De lezing van "dagen" is een parameter (zie `DagenLezing`). Er is geen ontheffing. -/
@[artikel "5:4"]
def art5_4_overtreding (l : DagenLezing) (s : Art5_4_Situatie) : Bool :=
  s.nietEenvoudigTeVerhelpenGebrek && s.stand.opDeWegGeparkeerd && langerDanDagen l 3 s.periode

/-- Wie volgens de etmalen-lezing 5:4 overtreedt, overtreedt het ook volgens de
kalenderdagen-lezing. -/
theorem art5_4_etmalen_dan_kalenderdagen (s : Art5_4_Situatie)
    (h : art5_4_overtreding .etmalen s = true) : art5_4_overtreding .kalenderdagen s = true := by
  simp only [art5_4_overtreding, Bool.and_eq_true] at *
  exact ⟨h.1, langerDanDagen_etmalen_kalenderdagen _ _ h.2⟩

/-- Voorbeeld: een auto met kapotte motor staat van maandag 23.00 uur tot donderdag 01.00 uur
op straat. Kalenderdagen: overtreding (vier dagen). Etmalen: geen (50 uur). -/
example : art5_4_overtreding .kalenderdagen
    { nietEenvoudigTeVerhelpenGebrek := true
      periode := ⟨hm 23 0, 3 * 1440 + hm 1 0, by unfold hm; omega⟩ } = true := by decide
example : art5_4_overtreding .etmalen
    { nietEenvoudigTeVerhelpenGebrek := true
      periode := ⟨hm 23 0, 3 * 1440 + hm 1 0, by unfold hm; omega⟩ } = false := by decide

/-- **Bevinding.** Een verlopen keuring is op zichzelf geen gebrek. Een auto kan volgens het Besluit
voertuigen niet meer op de weg mogen staan, terwijl 5:4 voor geen enkele periode is overtreden. -/
theorem art5_4_verlopenKeuring :
    let auto : Wetgeving.BesluitVoertuigen.Voertuig := { eersteToelating := (⟨2015, 5, 1⟩ : Datum).nr }
    Wetgeving.BesluitVoertuigen.art11_magOpDeWegStaan auto (some (⟨2023, 11, 30⟩ : Datum).nr)
      voorbeelddag.nr = false ∧
    ∀ (l : DagenLezing) (p : Periode),
      art5_4_overtreding l { nietEenvoudigTeVerhelpenGebrek := false, periode := p } = false :=
  ⟨by decide +kernel, fun _ _ => by simp [art5_4_overtreding]⟩

/-! ## APV 5:5 Voertuigwrakken -/

/-- Feiten bij APV 5:5. -/
@[artikel "5:5"]
structure Art5_5_Situatie where
  stand : Stand
  /-- "rijtechnisch in onvoldoende staat van onderhoud" (open norm). -/
  rijtechnischOnvoldoende : Bool
  /-- "of tevens in een verwaarloosde toestand" (open norm). -/
  verwaarloosd : Bool
  /-- Lid 2: de feiten voor de afvalregels van de Wet milieubeheer, zoals of de houder zich van het
  wrak ontdoet of wil ontdoen en of er nadelige gevolgen voor het milieu zijn. Iemand laat het wrak
  staan; daarom is de handeling standaard "nalaten". -/
  afval : Wetgeving.WetMilieubeheer.Situatie := { voorwerp := {}, handeling := .nalaten }
  deriving Repr

/-- APV 5:5 lid 2: de Wet milieubeheer "zoals die wet luidde direct voorafgaand aan de
inwerkingtreding van de Omgevingswet" (dus de tekst van december 2023) voorziet in de situatie. -/
@[artikel "5:5" 2]
def art5_5_lid2_wetMilieubeheer (s : Art5_5_Situatie) : Bool :=
  Wetgeving.WetMilieubeheer.voorziet .december2023 s.afval

/-- APV 5:5 lid 1 en 2. **Interpretatie:** "in onvoldoende staat van onderhoud of tevens in een
verwaarloosde toestand" lezen we als een gewone "of" (één van beide volstaat); "of tevens" is
taalkundig onduidelijk. -/
@[artikel "5:5"]
def art5_5_overtreding (s : Art5_5_Situatie) : Bool :=
  s.stand.opDeWegGeparkeerd && (s.rijtechnischOnvoldoende || s.verwaarloosd) &&
    !art5_5_lid2_wetMilieubeheer s

/-- Wie het wrak wil houden, heeft geen afvalstof: de Wet milieubeheer voorziet niet en de APV
geldt. -/
theorem art5_5_geen_afvalstof (s : Art5_5_Situatie)
    (h : Wetgeving.WetMilieubeheer.art1_1_afvalstof s.afval.voorwerp = false) :
    art5_5_overtreding s =
      (s.stand.opDeWegGeparkeerd && (s.rijtechnischOnvoldoende || s.verwaarloosd)) := by
  simp [art5_5_overtreding, art5_5_lid2_wetMilieubeheer,
    Wetgeving.WetMilieubeheer.geenAfvalstof_voorzietNiet _ _ h]

/-- Een verwaarloosde auto die de eigenaar wil opknappen valt onder de APV. Laat hij hem lekkend
achter om ervan af te zijn, dan voorziet de Wet milieubeheer en wijkt de APV. -/
example :
    let s : Art5_5_Situatie :=
      { stand := voorbeeldAutoOpStraat, rijtechnischOnvoldoende := true, verwaarloosd := true }
    art5_5_overtreding s = true ∧
    art5_5_overtreding { s with afval :=
      { voorwerp := { voornemensTeOntdoen := true }, handeling := .nalaten
        nadeligeGevolgen := true, wistOfKonWeten := true } } = false := by decide

/-! ## APV 5:6 Kampeermiddelen en andere vaartuigen [sic] -/

/-- Feiten bij APV 5:6. -/
@[artikel "5:6"]
structure Art5_6_Situatie where
  stand : Stand
  /-- Een voertuig "dat voor recreatie of anderszins voor andere dan verkeersdoeleinden wordt
  gebruikt" (feit over het gebruik). -/
  recreatiefGebruik : Bool
  /-- Periode dat het voertuig onafgebroken op de weg geplaatst is of gehouden wordt. -/
  periode : Periode
  /-- Lid 1 onder b: de plaats zoals een aanwijzingsbesluit haar aanduidt. -/
  locatie : Locatie
  dag : Dag
  /-- Lid 3: de ligging bij een provinciale weg en de activiteit. -/
  provincialeWeg : Wetgeving.ZuidHollandseOmgevingsverordening.Art3_170_Feiten
  /-- Lid 2: ontheffing van het verbod in lid 1 onder a. -/
  ontheffingLid1a : Bool := false

/-- APV 5:6 lid 1: het voertuig (APV 1:1) dat voor recreatie of een ander doel wordt gebruikt. -/
def Art5_6_Situatie.recreatievoertuig (s : Art5_6_Situatie) : Bool :=
  s.recreatiefGebruik && decide (H1.art1_1_voertuig s.stand.stilstand.vervoermiddel)

/-- APV 5:6 lid 1 onder a: "langer dan op drie achtereenvolgende dagen" plaatsen of hebben op de
weg. -/
@[artikel "5:6" 1]
def art5_6_lid1a_verboden (l : DagenLezing) (s : Art5_6_Situatie) : Bool :=
  s.recreatievoertuig && decide (H1.art1_1_weg s.stand.plaats) && langerDanDagen l 3 s.periode

/-- APV 5:6 lid 1 onder b: parkeren op een plaats die het college heeft aangewezen omdat het daar
naar zijn oordeel schadelijk is voor het uiterlijk aanzien. Zo'n besluit is niet gevonden. -/
@[artikel "5:6" 1]
def art5_6_lid1b_verboden (besluiten : List Aanwijzingsbesluit) (s : Art5_6_Situatie) : Bool :=
  s.recreatievoertuig && s.stand.geparkeerd && aangewezenOp besluiten s.locatie s.dag

/-- APV 5:6 lid 3: de Zuid-Hollandse Omgevingsverordening stelt regels voor deze
beperkingengebiedactiviteit bij een weg. De zorgplicht (art. 3.173) telt mee. -/
@[artikel "5:6" 3]
def art5_6_lid3_uitgezonderd (s : Art5_6_Situatie) : Bool :=
  Wetgeving.ZuidHollandseOmgevingsverordening.art3_170_regelsGesteld s.provincialeWeg

/-- APV 5:6 lid 1–3: overtreding. Lid 2 geeft alleen ontheffing van lid 1 onder a; lid 3 sluit
het hele eerste lid uit. -/
@[artikel "5:6"]
def art5_6_overtreding (l : DagenLezing) (besluiten : List Aanwijzingsbesluit)
    (s : Art5_6_Situatie) : Bool :=
  !art5_6_lid3_uitgezonderd s &&
    ((art5_6_lid1a_verboden l s && !s.ontheffingLid1a) || art5_6_lid1b_verboden besluiten s)

/-- APV 5:6 lid 4: § 4.1.3.3 Awb **wel** van toepassing. -/
@[artikel "5:6" 4]
def art5_6_lid4_fictie : H1.LexSilentio := { artikel := .welVanToepassing }

/-- Een ontheffing (lid 2) helpt niet tegen het verbod van lid 1 onder b. -/
theorem art5_6_ontheffing_niet_voor_lid1b (l : DagenLezing) (b : List Aanwijzingsbesluit)
    (s : Art5_6_Situatie) (hb : art5_6_lid1b_verboden b s = true)
    (hg : art5_6_lid3_uitgezonderd s = false) : art5_6_overtreding l b s = true := by
  simp [art5_6_overtreding, hb, hg]

/-- Langs een gemeentelijke weg of waterschapsweg wijkt 5:6 nooit voor de provincie. -/
theorem art5_6_lid3_alleen_provinciale_weg (s : Art5_6_Situatie)
    (h : s.provincialeWeg.ligging.provincialeWeg = false) : art5_6_lid3_uitgezonderd s = false :=
  Wetgeving.ZuidHollandseOmgevingsverordening.art3_170_alleen_provinciale_weg _ h

/-- Een caravan, vijf dagen op dezelfde plek. -/
@[artikel "5:6"]
def art5_6_voorbeeldCaravan (provinciaal : Bool) : Art5_6_Situatie :=
  { stand := standOpStraat { rvv := { wagen := true } }, recreatiefGebruik := true
    periode := ⟨0, 5 * 1440, by decide⟩, locatie := "Groene Kruisweg", dag := 5
    provincialeWeg := { ligging := ⟨provinciaal, none, { weg := true }⟩, activiteit := .voorwerp } }

/-- In een woonstraat is dat verboden; op een provinciale weg regelt de provincie het. -/
example (l : DagenLezing) :
    art5_6_overtreding l [] (art5_6_voorbeeldCaravan false) = true ∧
    art5_6_overtreding l [] (art5_6_voorbeeldCaravan true) = false := by cases l <;> decide

/-- **Een caravan stallen langs een waterschapsweg is dubbel verboden.** APV 5:6 lid 3 noemt de waterschapsverordening niet, dus het verbod van de gemeente
blijft gelden na drie dagen. Het waterschap verbiedt het stallen zelf vanaf het begin (art. 5.51), ook als de gemeente ontheffing geeft. -/
theorem art5_6_waterschapsweg (l : DagenLezing) :
    let caravan := art5_6_voorbeeldCaravan false
    art5_6_overtreding l [] caravan = true ∧ art5_6_overtreding l [] { caravan with ontheffingLid1a := true } = false ∧
      WaterschapsverordeningHollandseDelta.art5_51_lid1_verboden ⟨true, .stallen, false⟩ = true := by cases l <;> decide

/-! ## APV 5:7 Reclamevoertuigen -/

/-- Feiten bij APV 5:7. -/
@[artikel "5:7"]
structure Art5_7_Situatie where
  stand : Stand
  /-- De aanduiding op het voertuig: waar zij over gaat; `none` als er geen is. -/
  aanduiding : Option H1.Onderwerp
  /-- APV 1:1, handelsreclame: er wordt kennelijk een commercieel belang beoogd (open norm). -/
  kennelijkCommercieel : Bool
  /-- "met het kennelijk doel om daarmee handelsreclame te maken" (open norm). -/
  kennelijkReclamedoel : Bool
  ontheffing : Bool := false
  deriving Repr

/-- APV 5:7 lid 1: een aanduiding van handelsreclame (1:1). Een aanduiding op een voertuig op de weg
is openbaar. -/
def Art5_7_Situatie.handelsreclame (s : Art5_7_Situatie) : Bool :=
  s.aanduiding.any fun o =>
    decide (H1.art1_1_handelsreclame ⟨true, o, s.kennelijkCommercieel = true⟩)

/-- APV 5:7 lid 1 en 2: overtreding. -/
@[artikel "5:7"]
def art5_7_overtreding (s : Art5_7_Situatie) : Bool :=
  s.stand.opDeWegGeparkeerd && s.handelsreclame && s.kennelijkReclamedoel && !s.ontheffing

/-- Een aanhanger met een winkelreclame valt onder het verbod, een verkiezingsaanhanger niet. -/
example :
    let s (o : H1.Onderwerp) : Art5_7_Situatie := ⟨voorbeeldAutoOpStraat, some o, true, true, false⟩
    art5_7_overtreding (s .goederen) = true ∧ art5_7_overtreding (s .anders) = false := by decide

/-- APV 5:7 lid 3: § 4.1.3.3 Awb **wel** van toepassing. -/
@[artikel "5:7" 3]
def art5_7_lid3_fictie : H1.LexSilentio := { artikel := .welVanToepassing }

/-! ## APV 5:8 Grote voertuigen -/

/-- Afmetingen van een voertuig **met inbegrip van de lading**, in centimeters. -/
structure Afmetingen where
  lengteCm : Nat
  hoogteCm : Nat
  deriving DecidableEq, Repr

/-- APV 5:8 lid 1: "een lengte … van meer dan 6 meter of een hoogte van meer dan 2,4 meter". -/
@[artikel "5:8" 1]
def art5_8_lid1_groot (a : Afmetingen) : Bool :=
  decide (a.lengteCm > 600) || decide (a.hoogteCm > 240)

/-- APV 5:8 lid 2: "een lengte … van meer dan 6 meter" (hoogte speelt hier geen rol). -/
@[artikel "5:8" 2]
def art5_8_lid2_groot (a : Afmetingen) : Bool :=
  decide (a.lengteCm > 600)

/-- Feiten bij APV 5:8. -/
@[artikel "5:8"]
structure Art5_8_Situatie where
  stand : Stand
  afmetingen : Afmetingen
  /-- Lid 1: de plaats zoals een aanwijzingsbesluit haar aanduidt. -/
  locatie : Locatie
  /-- Lid 2: de weg volgens het Aanwijzingsbesluit parkeerexcessen grote voertuigen. -/
  weggedeelte : Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.Weggedeelte
  /-- Lid 3 onder a: gebruikt door of ten behoeve van het vervoer van invaliden. Dit blijft een
  feit: het gaat om het gebruik. Het gehandicaptenvoertuig van art. 1 RVV 1990 gaat over de
  inrichting, en is hooguit 1,10 meter breed; een grote rolstoelbus valt daar juist buiten. -/
  invalidenvervoer : Bool := false
  /-- Lid 3 onder c: de kenmerken voor "kampeerwagen" (Regeling voertuigen art. 1.1). -/
  kampeerkenmerken : Wetgeving.RegelingVoertuigen.Kampeerkenmerken := {}
  /-- Lid 3 onder c: het is een caravan. RVV, Wvw en Regeling voertuigen omschrijven dat woord
  niet; het blijft een feit. -/
  caravan : Bool := false
  /-- Periode dat het voertuig onafgebroken op de weg staat (lid 3 onder c). -/
  periode : Periode
  /-- Het moment waarop de situatie beoordeeld wordt (lid 3 onder b en de aanwijzingen). -/
  moment : Moment
  /-- Lid 4: ontheffing voor het verbod van lid 1. -/
  ontheffingLid1 : Bool := false
  /-- Lid 4: ontheffing voor het verbod van lid 2. -/
  ontheffingLid2 : Bool := false

/-- APV 5:8 lid 3 onder c: "campers, kampeerauto's, caravans en kampeerwagens".
**Interpretatie:** camper, kampeerauto en kampeerwagen zijn woorden voor hetzelfde voertuig, de
kampeerwagen van art. 1 RVV 1990 en art. 1.1 Regeling voertuigen. Een busje met alleen een matras
telt dan niet mee. -/
def Art5_8_Situatie.kampeervoertuig (s : Art5_8_Situatie) : Bool :=
  s.caravan || Wetgeving.RegelingVoertuigen.art1_1_kampeerwagen s.kampeerkenmerken

/-- APV 5:8 lid 3 onder b: "werkdagen van maandag tot en met vrijdag". **Interpretatie:** een
algemeen erkende feestdag (Algemene termijnenwet art. 3 lid 1) op een doordeweekse dag is geen
werkdag. Goede Vrijdag en de gelijkgestelde dagen (art. 3 lid 2 en 3) zijn dat hier wel: zij zijn
geen erkende feestdag, maar worden er alleen voor termijnen mee gelijkgesteld. -/
@[artikel "5:8" 3]
def art5_8_lid3b_werkdag (d : Dag) : Bool :=
  !(Wetgeving.Kalender.weekdag d).isWeekend && !Wetgeving.AlgemeneTermijnenwet.isFeestdag d

/-- APV 5:8 lid 3 onder b: het verbod van lid 2 geldt niet op werkdagen "dagelijks van 08.00 uur
tot 18.00 uur" (halfopen, zoals `Wetgeving.APVNissewaard2020.tussen`). -/
@[artikel "5:8" 3]
def art5_8_lid3b_vrijgesteld (t : Moment) : Bool :=
  art5_8_lid3b_werkdag t.dag && decide (tussen (hm 8 0) (hm 18 0) t.minuut)

/-- **Een vrachtwagen mag op een werkdag van acht tot zes op straat staan**: niet om 07.59 uur, wel om 08.00 en 17.59 uur, niet
meer om 18.00 uur, en op zaterdag helemaal niet. -/
theorem art5_8_lid3b_achtTotZes :
    art5_8_lid3b_vrijgesteld (.inPeilweek .vrijdag 7 59) = false ∧ art5_8_lid3b_vrijgesteld (.inPeilweek .vrijdag 8 0) = true ∧
    art5_8_lid3b_vrijgesteld (.inPeilweek .vrijdag 17 59) = true ∧ art5_8_lid3b_vrijgesteld (.inPeilweek .vrijdag 18 0) = false ∧
    art5_8_lid3b_vrijgesteld (.inPeilweek .zaterdag 12 0) = false := by
  decide +kernel

/-- APV 5:8 lid 3 onder c: kampeervoertuigen die "niet langer dan drie achtereenvolgende dagen
op de weg worden geplaatst of gehouden" vallen niet onder lid 2. -/
@[artikel "5:8" 3]
def art5_8_lid3c_vrijgesteld (l : DagenLezing) (s : Art5_8_Situatie) : Bool :=
  s.kampeervoertuig && !langerDanDagen l 3 s.periode

/-- APV 5:8 lid 1: de plaats is aangewezen. Voor lid 1 is geen besluit gevonden (`lid1_aanwijzing`);
de besluiten zijn een parameter. -/
@[artikel "5:8" 1]
def art5_8_lid1_verboden (besluiten : List Aanwijzingsbesluit) (s : Art5_8_Situatie) : Bool :=
  s.stand.geparkeerd && art5_8_lid1_groot s.afmetingen &&
    aangewezenOp besluiten s.locatie s.moment.dag && !s.invalidenvervoer

/-- APV 5:8 lid 2: de weg is aangewezen volgens art. 4 van het Aanwijzingsbesluit. -/
@[artikel "5:8" 2]
def art5_8_lid2_aangewezen (s : Art5_8_Situatie) : Bool :=
  Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.art4_aangewezen s.weggedeelte
    s.moment.datum

/-- APV 5:8 lid 2 en lid 3 onder b en c. -/
@[artikel "5:8" 2]
def art5_8_lid2_verboden (l : DagenLezing) (s : Art5_8_Situatie) : Bool :=
  s.stand.opDeWegGeparkeerd && art5_8_lid2_groot s.afmetingen && art5_8_lid2_aangewezen s &&
    !art5_8_lid3b_vrijgesteld s.moment && !art5_8_lid3c_vrijgesteld l s

/-- APV 5:8 lid 1–4: overtreding. -/
@[artikel "5:8"]
def art5_8_overtreding (l : DagenLezing) (besluitenLid1 : List Aanwijzingsbesluit)
    (s : Art5_8_Situatie) : Bool :=
  (art5_8_lid1_verboden besluitenLid1 s && !s.ontheffingLid1) ||
    (art5_8_lid2_verboden l s && !s.ontheffingLid2)

/-- Op het parkeerterrein Mosterweg en de parkeerstrook Meeuwenoordlaan geldt lid 2 nooit. -/
theorem art5_8_lid2_uitgezonderde_plekken (l : DagenLezing) (s : Art5_8_Situatie)
    (h : s.weggedeelte ≠ .elders) : art5_8_lid2_verboden l s = false := by
  have : art5_8_lid2_aangewezen s = false := by
    cases hw : s.weggedeelte <;>
      simp_all [art5_8_lid2_aangewezen,
        Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.art4_aangewezen]
  simp [art5_8_lid2_verboden, this]

/-- APV 5:8 lid 5: § 4.1.3.3 Awb **wel** van toepassing. -/
@[artikel "5:8" 5]
def art5_8_lid5_fictie : H1.LexSilentio := { artikel := .welVanToepassing }

/-- Wat voor lid 2 "groot" is, is dat ook voor lid 1. -/
theorem art5_8_lid2_groot_dan_lid1_groot (a : Afmetingen)
    (h : art5_8_lid2_groot a = true) : art5_8_lid1_groot a = true := by
  simp [art5_8_lid2_groot, art5_8_lid1_groot] at *; omega

/-- Precies 6 meter lang en 2,4 meter hoog is **niet** groot ("meer dan"). -/
example : art5_8_lid1_groot ⟨600, 240⟩ = false := by decide
example : art5_8_lid1_groot ⟨600, 241⟩ = true := by decide

/-- Lid 3 onder b: het verbod van lid 2 geldt op een werkdag tussen 08.00 en 18.00 uur niet, in het
weekend wel. 9 februari 2024 is een vrijdag. -/
example :
    art5_8_lid3b_vrijgesteld (.op ⟨2024, 2, 9⟩ 12 0) = true ∧
    art5_8_lid3b_vrijgesteld (.op ⟨2024, 2, 9⟩ 18 0) = false ∧
    art5_8_lid3b_vrijgesteld (.op ⟨2024, 2, 10⟩ 12 0) = false := by decide +kernel

/-- Hemelvaartsdag (donderdag 9 mei 2024) is geen werkdag, Goede Vrijdag (29 maart 2024) wel. -/
example : art5_8_lid3b_vrijgesteld (.op ⟨2024, 5, 9⟩ 12 0) = false ∧
    art5_8_lid3b_vrijgesteld (.op ⟨2024, 3, 29⟩ 12 0) = true := by decide +kernel

/-- De vrijstelling van lid 3 onder b geldt nooit in het weekend. -/
theorem art5_8_lid3b_nooit_weekend (t : Moment) (h : t.weekdag.isWeekend = true) :
    art5_8_lid3b_vrijgesteld t = false := by
  simp only [Moment.weekdag] at h
  simp [art5_8_lid3b_vrijgesteld, art5_8_lid3b_werkdag, h]

/-! ### Samenhang 5:6 en 5:8 -/

/-- Een kampeervoertuig als situatie voor 5:6, afgeleid uit een 5:8-situatie langs een weg die niet
van de provincie is. -/
@[artikel "5:8"]
def art5_8_als_art5_6 (s : Art5_8_Situatie) (ontheffing5_6 : Bool) : Art5_6_Situatie :=
  { stand := s.stand, recreatiefGebruik := s.kampeervoertuig, periode := s.periode
    locatie := s.locatie, dag := s.moment.dag
    provincialeWeg := { ligging := ⟨false, none, { weg := true }⟩, activiteit := .voorwerp }
    ontheffingLid1a := ontheffing5_6 }

/-- Consistentie 5:6 en 5:8: voor een kampeervoertuig op de weg geldt de vrijstelling van 5:8 lid 3
onder c **precies** wanneer 5:6 lid 1 onder a niet overtreden wordt (bij dezelfde lezing van
"drie achtereenvolgende dagen"). De bewoordingen verschillen ("langer dan op drie" tegenover
"niet langer dan drie") maar sluiten op elkaar aan. -/
theorem art5_8_lid3c_iff_niet_art5_6_lid1a (l : DagenLezing) (s : Art5_8_Situatie) (o : Bool)
    (hk : s.kampeervoertuig = true) (hp : s.stand.opDeWegGeparkeerd = true) :
    art5_8_lid3c_vrijgesteld l s = true ↔
      art5_6_lid1a_verboden l (art5_8_als_art5_6 s o) = false := by
  simp only [Stand.opDeWegGeparkeerd, Stand.geparkeerd, Bool.and_eq_true, decide_eq_true_eq] at hp
  simp [art5_8_lid3c_vrijgesteld, art5_6_lid1a_verboden, art5_8_als_art5_6,
    Art5_6_Situatie.recreatievoertuig, hk, hp]

/-- Een voorbeeld-camper van 7 meter, sinds vijf dagen op straat, beoordeeld op zaterdag 10 februari
2024 om 12.00 uur. -/
@[artikel "5:8"]
def art5_8_voorbeeldCamper : Art5_8_Situatie :=
  { stand := voorbeeldAutoOpStraat, afmetingen := ⟨700, 300⟩, locatie := "Hoofdweg"
    weggedeelte := .elders
    kampeerkenmerken :=
      { woongedeelte := some Wetgeving.RegelingVoertuigen.voorbeeldWoongedeelte }
    periode := ⟨0, 5 * 1440, by decide⟩, moment := .op ⟨2024, 2, 10⟩ 12 0 }

/-- Twee ontheffingen nodig: een camper die langer dan drie dagen blijft staan met een
ontheffing van 5:6 (lid 2) overtreedt 5:6 niet, maar overtreedt (zonder aparte ontheffing op
grond van 5:8 lid 4) wél 5:8 lid 2: de vrijstelling van 5:8 lid 3 onder c kijkt alleen naar de
duur, niet naar een ontheffing van 5:6. -/
theorem art5_8_ontheffing_5_6_niet_genoeg (l : DagenLezing) :
    art5_6_overtreding l [] (art5_8_als_art5_6 art5_8_voorbeeldCamper true) = false ∧
    art5_8_overtreding l [] art5_8_voorbeeldCamper = true := by
  cases l <;> decide +kernel

/-- Na twee dagen staat de camper er nog vrij; een even grote bus zonder woongedeelte niet. -/
example :
    let s := { art5_8_voorbeeldCamper with periode := ⟨0, 2 * 1440, by decide⟩ }
    art5_8_overtreding .etmalen [] s = false ∧
    art5_8_overtreding .etmalen [] { s with kampeerkenmerken := {} } = true ∧
    art5_8_overtreding .etmalen [] { s with kampeerkenmerken := {}, caravan := true } = false := by
  decide +kernel

/-- Dezelfde camper aan de Mosterweg, of voordat het Aanwijzingsbesluit gold (3 mei 2016), is geen
overtreding. -/
example (l : DagenLezing) :
    art5_8_overtreding l []
        { art5_8_voorbeeldCamper with weggedeelte := .parkeerterreinMosterweg } =
      false ∧
    art5_8_overtreding l []
      { art5_8_voorbeeldCamper with moment := .op ⟨2016, 4, 30⟩ 12 0 } = false := by
  cases l <;> decide +kernel

/-! ## APV 5:8a Verboden te slapen in grote voertuigen -/

/-- Feiten bij APV 5:8a. -/
@[artikel "5:8a"]
structure Art5_8a_Situatie where
  stand : Stand
  weggedeelte : Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.Weggedeelte
  dag : Dag
  /-- "met het kennelijke doel deze als slaapplaats te gebruiken of daarin te slapen". -/
  kennelijkSlaapdoel : Bool
  deriving Repr

/-- APV 5:8a: een vrachtauto (RVV 1990 art. 1) op een plaats die art. 5 van het Aanwijzingsbesluit
parkeerexcessen grote voertuigen aanwijst. Het artikel kent geen ontheffing en geen maatcriterium:
ondanks de titel ("grote voertuigen") gaat het om elke vrachtauto, ongeacht de afmetingen van
5:8. -/
@[artikel "5:8a"]
def art5_8a_overtreding (s : Art5_8a_Situatie) : Bool :=
  Wetgeving.RVV1990.art1_vrachtauto s.stand.stilstand.vervoermiddel.rvv && s.stand.geparkeerd &&
    Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.art5_aangewezen s.weggedeelte
      (Wetgeving.Kalender.datumVan s.dag) && s.kennelijkSlaapdoel

/-- Aan de Mosterweg mag een vrachtauto van 12 meter staan (5:8 lid 2 geldt er niet), maar de
chauffeur mag er niet in slapen. Een personenauto valt buiten 5:8a. -/
example :
    let v : Stand := standOpStraat { rvv := Wetgeving.RVV1990.voorbeeldVrachtauto }
    let s : Art5_8a_Situatie := ⟨v, .parkeerterreinMosterweg, voorbeelddag.nr, true⟩
    art5_8a_overtreding s = true ∧
    art5_8a_overtreding { s with stand := voorbeeldAutoOpStraat } = false ∧
    art5_8a_overtreding { s with dag := (⟨2016, 5, 2⟩ : Datum).nr } = false := by decide +kernel

/-! ## APV 5:9 Uitzichtbelemmerende voertuigen -/

/-- APV 5:9 lid 1: "een lengte van meer dan 6 meter of een hoogte van meer dan 2,4 meter". -/
@[artikel "5:9" 1]
def art5_9_groot (a : Afmetingen) : Bool :=
  art5_8_lid1_groot a

/-- Feiten bij APV 5:9. -/
@[artikel "5:9"]
structure Art5_9_Situatie where
  afmetingen : Afmetingen
  stand : Stand
  /-- Afstand tot een voor bewoning of ander dagelijks gebruik bestemd gebouw, in cm. -/
  afstandTotGebouwCm : Nat
  /-- Uitzicht op hinderlijke wijze belemmerd, of anderszins hinder of overlast (open norm). -/
  hinderlijk : Bool
  /-- Lid 2: aanwezig voor noodzakelijke werkzaamheden, gedurende de daarvoor nodige tijd. -/
  noodzakelijkeWerkzaamheden : Bool
  deriving Repr

/-- APV 5:9: "bij of binnen een afstand van 6 meter" lezen we als afstand ≤ 6 meter. Er is geen
ontheffing. -/
@[artikel "5:9"]
def art5_9_overtreding (s : Art5_9_Situatie) : Bool :=
  art5_9_groot s.afmetingen && s.stand.opDeWegGeparkeerd && decide (s.afstandTotGebouwCm ≤ 600) &&
    s.hinderlijk && !s.noodzakelijkeWerkzaamheden

/-- 5:9 en 5:8 lid 1 hanteren dezelfde maatgrens voor "groot". -/
theorem art5_9_groot_eq_art5_8_lid1 (a : Afmetingen) : art5_9_groot a = art5_8_lid1_groot a :=
  rfl

/-! ## APV 5:10 Parkeren of laten stilstaan anders dan op de rijbaan -/

/-- Feiten bij APV 5:10. -/
@[artikel "5:10"]
structure Art5_10_Situatie where
  /-- Het voertuig; parkeren en laten stilstaan vallen beide onder lid 1. -/
  voertuig : H1.Vervoermiddel
  staatStil : Bool := true
  weggedeelte : Wetgeving.RVV1990.Weggedeelte
  locatie : Locatie
  dag : Dag
  /-- Lid 2: werkzaamheden in opdracht van een bestuursorgaan of openbaar lichaam. -/
  overheidsopdracht : Bool := false
  deriving Repr

/-- APV 5:10 lid 1, "niet tot de rijbaan behorend weggedeelte", met de rijbaan van art. 1
RVV 1990. Een aanwijzing door het college kan alleen zo'n weggedeelte betreffen. -/
@[artikel "5:10" 1]
def art5_10_nietRijbaan (w : Wetgeving.RVV1990.Weggedeelte) : Bool :=
  !Wetgeving.RVV1990.art1_rijbaan w

/-- APV 5:10 lid 1 en 2. Geen ontheffing. Er is geen aanwijzingsbesluit gevonden; de besluiten zijn
een parameter. -/
@[artikel "5:10"]
def art5_10_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_10_Situatie) : Bool :=
  decide (H1.art1_1_voertuig s.voertuig) && s.staatStil && art5_10_nietRijbaan s.weggedeelte &&
    aangewezenOp besluiten s.locatie s.dag && !s.overheidsopdracht

/-- Een besluit dat ook de rijbaan noemt, heeft daar voor 5:10 geen gevolg. -/
theorem art5_10_rijbaan (b : List Aanwijzingsbesluit) (s : Art5_10_Situatie)
    (h : Wetgeving.RVV1990.art1_rijbaan s.weggedeelte = true) :
    art5_10_overtreding b s = false := by simp [art5_10_overtreding, art5_10_nietRijbaan, h]

/-- **Wie in opdracht van de overheid werkt, mag op een aangewezen stoep of fietspad staan**; ieder ander niet (lid 2). -/
theorem art5_10_lid2_overheidswerk (b : List Aanwijzingsbesluit) (s : Art5_10_Situatie) (hv : H1.art1_1_voertuig s.voertuig)
    (hs : s.staatStil = true) (hw : art5_10_nietRijbaan s.weggedeelte = true) (ha : aangewezenOp b s.locatie s.dag = true) :
    art5_10_overtreding b s = !s.overheidsopdracht := by
  simp [art5_10_overtreding, hv, hs, hw, ha]

/-- Een fietspad (en een trottoir, dat niet voor rijdende voertuigen bestemd is) kan het college
onder 5:10 aanwijzen; een rijbaan niet. -/
example : art5_10_nietRijbaan { bestemdVoorRijdendeVoertuigen := true,
                                fietspadOfFietsBromfietspad := true } = true ∧
    art5_10_nietRijbaan { bestemdVoorRijdendeVoertuigen := false } = true ∧
    art5_10_nietRijbaan { bestemdVoorRijdendeVoertuigen := true } = false := by decide

/-! ## APV 5:11 Aantasting groenvoorzieningen door voertuigen -/

/-- Feiten bij APV 5:11. -/
@[artikel "5:11"]
structure Art5_11_Situatie where
  /-- Rijden door, of laten staan in, een park, plantsoen, gemeentelijke beplanting of
  groenstrook. -/
  inGroen : Bool
  voertuig : H1.Vervoermiddel
  /-- Lid 2 onder a: de plek zelf, die een weg (1:1) kan zijn. -/
  plaats : H1.Plaats
  /-- Lid 2 onder b: werkzaamheden door of vanwege de overheid. -/
  overheidswerk : Bool
  /-- Lid 2 onder c: standplaats op een daarvoor bestemd terrein. -/
  standplaatsterrein : Bool
  /-- Lid 3: ontheffing. -/
  ontheffing : Bool
  deriving Repr

/-- APV 5:11 lid 1–3: overtreding. -/
@[artikel "5:11"]
def art5_11_overtreding (s : Art5_11_Situatie) : Bool :=
  s.inGroen && decide (H1.art1_1_voertuig s.voertuig) && !decide (H1.art1_1_weg s.plaats) &&
    !s.overheidswerk && !s.standplaatsterrein && !s.ontheffing

/-! ## APV 5:12 Overlast van fiets of bromfiets -/

/-- Feiten bij APV 5:12. -/
@[artikel "5:12"]
structure Art5_12_Situatie where
  /-- Het vervoermiddel. Bromfiets volgt uit 1:1, fiets uit de Wvw-kenmerken (`Voertuig.fiets`);
  wat een fiets is, omschrijven APV, Wvw en RVV niet. -/
  voertuig : H1.Vervoermiddel := {}
  locatie : Locatie
  dag : Dag
  /-- Lid 1: onbeheerd buiten de daarvoor bestemde ruimten of plaatsen. -/
  onbeheerdBuitenStalling : Bool
  /-- Periode dat de fiets of bromfiets onafgebroken staat. -/
  periode : Periode

/-- Een fiets of bromfiets. Een fiets met trapondersteuning (Wvw art. 1 lid 1 onder ea) is een
fiets. -/
def Art5_12_Situatie.fietsOfBromfiets (s : Art5_12_Situatie) : Bool :=
  s.voertuig.rvv.wvw.fiets || decide (H1.art1_1_bromfiets s.voertuig)

/-- APV 5:12 lid 1: op plaatsen die zijn aangewezen in het belang van het uiterlijk aanzien, tegen
overlast of tegen schade aan de openbare gezondheid. -/
@[artikel "5:12" 1]
def art5_12_lid1_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art5_12_Situatie) : Bool :=
  s.fietsOfBromfiets && aangewezenOp besluiten s.locatie s.dag && s.onbeheerdBuitenStalling

/-- APV 5:12 lid 2: "langer dan dertig dagen onafgebroken", op plaatsen die daarvoor zijn
aangewezen. -/
@[artikel "5:12" 2]
def art5_12_lid2_overtreding (l : DagenLezing) (besluiten : List Aanwijzingsbesluit)
    (s : Art5_12_Situatie) : Bool :=
  s.fietsOfBromfiets && aangewezenOp besluiten s.locatie s.dag && langerDanDagen l 30 s.periode

/-- APV 5:12: overtreding van lid 1 of lid 2. Er is geen ontheffing. De aanwijzingen voor lid 1 en
lid 2 staan apart, zoals `art5_12_lid1_besluit` en `art5_12_lid2_besluit`. -/
@[artikel "5:12"]
def art5_12_overtreding (l : DagenLezing) (besluitenLid1 besluitenLid2 : List Aanwijzingsbesluit)
    (s : Art5_12_Situatie) : Bool :=
  art5_12_lid1_overtreding besluitenLid1 s || art5_12_lid2_overtreding l besluitenLid2 s

/-- APV 5:12 lid 1: het verbodsgebied rond het bus- en metrostation Spijkenisse Centrum (art. 3 van het besluit). -/
@[artikel "5:12" 1]
def art5_12_lid1_besluit : Aanwijzingsbesluit where
  looptijd := FietsenstallingStationNissewaard.art4_looptijd
  locaties := [FietsenstallingStationNissewaard.art3_gebied]

/-- APV 5:12 lid 2: de twee tijdelijke fietsenstallingen bij het station (art. 2 van het besluit). -/
@[artikel "5:12" 2]
def art5_12_lid2_besluit : Aanwijzingsbesluit where
  looptijd := FietsenstallingStationNissewaard.art4_looptijd
  locaties := FietsenstallingStationNissewaard.art2_stallingen

/-- **Je fiets bij het station Spijkenisse Centrum.** Rond het station mag hij nergens onbeheerd staan buiten een rek, ook niet even. In de twee
tijdelijke stallingen mag het, maar niet langer dan dertig dagen achter elkaar. Voor 6 november 2025 gold geen van beide. -/
theorem art5_12_station (l : DagenLezing) (stalling : Locatie) (hs : stalling ∈ FietsenstallingStationNissewaard.art2_stallingen)
    (p : Periode) :
    let s (locatie : Locatie) (d : Datum) (buiten : Bool) : Art5_12_Situatie :=
      { voertuig := { rvv := { wvw := { fiets := true } } }, locatie, dag := d.nr, onbeheerdBuitenStalling := buiten, periode := p }
    let overtreding := art5_12_overtreding l [art5_12_lid1_besluit] [art5_12_lid2_besluit]
    overtreding (s FietsenstallingStationNissewaard.art3_gebied peildatum true) = true ∧
    overtreding (s stalling peildatum false) = langerDanDagen l FietsenstallingStationNissewaard.art2_maxDagen p ∧
    overtreding (s FietsenstallingStationNissewaard.art3_gebied ⟨2025, 11, 5⟩ true) = false := by
  have h1 : aangewezenOp [art5_12_lid1_besluit] FietsenstallingStationNissewaard.art3_gebied peildatum.nr = true := by decide +kernel
  have h2 : ∀ x ∈ FietsenstallingStationNissewaard.art2_stallingen,
      aangewezenOp [art5_12_lid2_besluit] x peildatum.nr = true ∧ aangewezenOp [art5_12_lid1_besluit] x peildatum.nr = false := by
    decide +kernel
  have h3 : aangewezenOp [art5_12_lid1_besluit] FietsenstallingStationNissewaard.art3_gebied (⟨2025, 11, 5⟩ : Datum).nr = false ∧
      aangewezenOp [art5_12_lid2_besluit] FietsenstallingStationNissewaard.art3_gebied (⟨2025, 11, 5⟩ : Datum).nr = false := by
    decide +kernel
  have m : FietsenstallingStationNissewaard.art2_maxDagen = 30 := rfl
  simp [art5_12_overtreding, art5_12_lid1_overtreding, art5_12_lid2_overtreding, Art5_12_Situatie.fietsOfBromfiets, h1, h2 _ hs, h3, m]

/-- Een fiets die 30 × 24 uur staat (van dag 0, 00.00 uur tot dag 30, 00.00 uur) is volgens de
etmalen-lezing niet "langer dan dertig dagen", maar raakt wel 31 kalenderdagen. -/
example :
    let b : Aanwijzingsbesluit := { looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["station"] }
    let s : Art5_12_Situatie :=
      { voertuig := { rvv := { wvw := { fiets := true } } }, locatie := "station"
        dag := voorbeelddag.nr
        onbeheerdBuitenStalling := false, periode := ⟨0, 30 * 1440, by decide⟩ }
    art5_12_lid2_overtreding .etmalen [b] s = false ∧
    art5_12_lid2_overtreding .kalenderdagen [b] s = true ∧
    art5_12_overtreding .kalenderdagen [b] [] s = false := by decide +kernel

/-! ## Afdeling 1: Awb § 4.1.3.3 -/

/-- APV 5:2 lid 4, 5:3 lid 2, 5:6 lid 2, 5:7 lid 2, 5:8 lid 4 en 5:11 lid 3. -/
def parkeerOntheffingsorgaan : Bestuursorgaan := .college

/-- In afdeling 1 is de regeling van de positieve fictieve beschikking niet uniform: 5:2 en 5:3
sluiten haar uit, 5:6, 5:7 en 5:8 verklaren haar van toepassing, zonder zichtbare reden voor
het verschil. -/
theorem art5_2_fictie_niet_uniform_afd1 :
    art5_2_lid5_fictie.geldt = false ∧ art5_3_lid3_fictie.geldt = false ∧
    art5_6_lid4_fictie.geldt = true ∧ art5_7_lid3_fictie.geldt = true ∧
    art5_8_lid5_fictie.geldt = true :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Er is een ontheffing van rechtswege als zij op 8 januari 2024 is gevraagd en er op 1 april nog
geen besluit is. -/
def voorbeeldTeLaatBeslist (f : H1.LexSilentio) : Bool :=
  (H1.art1_2_beschikkingVanRechtswege
    { soort := .ontheffing, grondslag := ⟨5, 2, .geen⟩, ontvangen := (⟨2024, 1, 8⟩ : Datum).nr } H1.geenVerdaging [] f
    (⟨2024, 4, 1⟩ : Datum).nr none).isSome

example : voorbeeldTeLaatBeslist art5_6_lid4_fictie = true ∧
    voorbeeldTeLaatBeslist art5_2_lid5_fictie = false := by decide +kernel

end Wetgeving.APVNissewaard2020.H5
