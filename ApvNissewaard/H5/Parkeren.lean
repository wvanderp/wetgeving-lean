import ApvNissewaard.H5.Gemeenschappelijk
import ApvNissewaard.H4.Milieu

/-!
# Hoofdstuk 5, afdeling 1 — Parkeerexcessen en stopverbod (art. 5:2 – 5:12)

Brontekst: `bron/tekst/H5.md`. Art. 5:1 is vervallen.

Opzet: per artikel een structuur met de feiten van een situatie (open normen zoals "naar het
oordeel van het college schadelijk" zijn `Bool`-velden: het bestuursorgaan stelt ze vast), en
een beslisfunctie `…_overtreding` die `true` geeft als het verbod geldt, geen uitzondering van
toepassing is en er geen ontheffing is. Alles is `Bool`, dus voorbeelden gaan met `decide`.

Maten zijn in **centimeters**, afstanden in **meters** (5:2) of centimeters (5:9).
-/

namespace Apv.H5

open Apv

/-! ## APV 5:2 Voertuigen van autobedrijf en dergelijke -/

/-- De bedrijfsactiviteiten van APV 5:2 lid 3 ("stallen, herstellen, slopen, verhuren of
verhandelen"), plus de twee vormen die volgens lid 1 als verhuren gelden. -/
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
def art5_2_lid1_geldtAlsVerhuren : Art5_2_Activiteit → Bool
  | .verhuren | .lesgeven | .betaaldPersonenvervoer => true
  | _ => false

/-- APV 5:2 lid 3, aanhef: de activiteit is er een van "stallen, herstellen, slopen, verhuren
of verhandelen" (verhuren in de ruime zin van lid 1). -/
def art5_2_lid3_relevanteActiviteit (a : Art5_2_Activiteit) : Bool :=
  match a with
  | .stallen | .herstellen | .slopen | .verhandelen => true
  | a => art5_2_lid1_geldtAlsVerhuren a

/-- APV 5:2 lid 3, aanhef: de normadressaat, "degene die er zijn bedrijf, nevenbedrijf dan wel
een gewoonte van maakt voertuigen te stallen, te herstellen, te slopen, te verhuren of te
verhandelen". -/
structure Art5_2_Persoon where
  /-- Maakt er een bedrijf, nevenbedrijf of gewoonte van. -/
  bedrijfsmatig : Bool
  activiteiten : List Art5_2_Activiteit
  deriving Repr

/-- APV 5:2 lid 3, aanhef: valt de persoon onder het verbod? -/
def art5_2_lid3_normadressaat (p : Art5_2_Persoon) : Bool :=
  p.bedrijfsmatig && p.activiteiten.any art5_2_lid3_relevanteActiviteit

/-- Een voertuig in de situatie van APV 5:2. Posities in hele meters. -/
structure Art5_2_Voertuig where
  x : Int
  y : Int
  geparkeerdOpDeWeg : Bool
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
def art5_2_lid2_uitgezonderd (v : Art5_2_Voertuig) : Bool :=
  (match v.herstelMinutenTotaal with
   | some n => decide (n ≤ 60)
   | none => false) || v.persoonlijkGebruik

/-- APV 5:2 lid 3 onder a: telt het voertuig mee voor de "drie of meer voertuigen"? -/
def art5_2_lid3a_telt (v : Art5_2_Voertuig) : Bool :=
  v.geparkeerdOpDeWeg && v.toebehorendOfToevertrouwd && !art5_2_lid2_uitgezonderd v

/-- `v` ligt binnen een cirkel met straal `r` meter rond `c`. **Interpretatie:** "binnen" is
inclusief de rand (afstand ≤ r). -/
def binnenStraal (r : Nat) (c v : Art5_2_Voertuig) : Bool :=
  decide ((v.x - c.x) * (v.x - c.x) + (v.y - c.y) * (v.y - c.y) ≤ ((r * r : Nat) : Int))

/-- APV 5:2 lid 3 onder a: "drie of meer voertuigen … op de weg te parkeren binnen een cirkel
met een straal van 50 meter met als middelpunt een van deze voertuigen". Het middelpunt-voertuig
telt zelf mee (het is "een van deze voertuigen"). -/
def art5_2_lid3a_verboden (vs : List Art5_2_Voertuig) : Bool :=
  let ts := vs.filter art5_2_lid3a_telt
  ts.any fun c => decide (3 ≤ (ts.filter (binnenStraal 50 c)).length)

/-- APV 5:2 lid 3 en lid 4: overtreding van lid 3 onder a of b, door een normadressaat, zonder
ontheffing voor de betrokken gedraging. Lid 4 kan op beide onderdelen worden toegepast.
Het werkplaatsfeit betreft een voertuig dat niet onder lid 2 is uitgezonderd. -/
def art5_2_overtreding (p : Art5_2_Persoon) (vs : List Art5_2_Voertuig)
    (wegAlsWerkplaats ontheffingParkeren ontheffingWerkplaats : Bool) : Bool :=
  art5_2_lid3_normadressaat p &&
    ((art5_2_lid3a_verboden vs && !ontheffingParkeren) ||
      (wegAlsWerkplaats && !ontheffingWerkplaats))

/-- APV 5:2 lid 5: op de ontheffing is § 4.1.3.3 Awb **niet** van toepassing. -/
def art5_2_lid5_fictie : FictieveBeschikking := .nietVanToepassing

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
      [⟨0, 0, true, true, none, false⟩, ⟨50, 0, true, true, none, false⟩,
       ⟨100, 0, true, true, none, false⟩] = true := by decide

/-- Drie auto's die 60 meter uit elkaar staan: geen overtreding. -/
example : art5_2_lid3a_verboden
    [⟨0, 0, true, true, none, false⟩, ⟨60, 0, true, true, none, false⟩,
     ⟨120, 0, true, true, none, false⟩] = false := by decide

/-- Een van de drie auto's krijgt een snelle reparatie (45 minuten): geen overtreding. Duurt de
reparatie 90 minuten, dan telt de auto wel mee. -/
example : art5_2_lid3a_verboden
    [⟨0, 0, true, true, some 45, false⟩, ⟨10, 0, true, true, none, false⟩,
     ⟨20, 0, true, true, none, false⟩] = false := by decide
example : art5_2_lid3a_verboden
    [⟨0, 0, true, true, some 90, false⟩, ⟨10, 0, true, true, none, false⟩,
     ⟨20, 0, true, true, none, false⟩] = true := by decide

/-! ## APV 5:3 Te koop aanbieden van voertuigen -/

/-- Feiten bij APV 5:3. -/
structure Art5_3_Situatie where
  /-- Geparkeerd op een door het college aangewezen weg. -/
  opAangewezenWeg : Bool
  /-- "met het kennelijke doel het te koop aan te bieden of te verhandelen" (open norm). -/
  kennelijkVerkoopdoel : Bool
  /-- Ontheffing van het college (lid 2). -/
  ontheffing : Bool
  deriving Repr

/-- APV 5:3 lid 1 en 2: overtreding. -/
def art5_3_overtreding (s : Art5_3_Situatie) : Bool :=
  s.opAangewezenWeg && s.kennelijkVerkoopdoel && !s.ontheffing

/-- APV 5:3 lid 3: § 4.1.3.3 Awb **niet** van toepassing. -/
def art5_3_lid3_fictie : FictieveBeschikking := .nietVanToepassing

/-! ## APV 5:4 Defecte voertuigen -/

/-- Feiten bij APV 5:4. -/
structure Art5_4_Situatie where
  /-- Er kan of mag niet mee gereden worden door "andere dan eenvoudig te verhelpen gebreken". -/
  nietEenvoudigTeVerhelpenGebrek : Bool
  /-- De periode waarin het voertuig onafgebroken op de weg geparkeerd staat. -/
  periode : Periode

/-- APV 5:4: verboden een defect voertuig "langer dan drie achtereenvolgende dagen op de weg te
parkeren". De lezing van "dagen" is een parameter (zie `DagenLezing`). Er is geen ontheffing. -/
def art5_4_overtreding (l : DagenLezing) (s : Art5_4_Situatie) : Bool :=
  s.nietEenvoudigTeVerhelpenGebrek && langerDanDagen l 3 s.periode

/-- Wie volgens de etmalen-lezing 5:4 overtreedt, overtreedt het ook volgens de
kalenderdagen-lezing. -/
theorem art5_4_etmalen_dan_kalenderdagen (s : Art5_4_Situatie)
    (h : art5_4_overtreding .etmalen s = true) : art5_4_overtreding .kalenderdagen s = true := by
  simp only [art5_4_overtreding, Bool.and_eq_true] at *
  exact ⟨h.1, langerDanDagen_etmalen_kalenderdagen _ _ h.2⟩

/-- Voorbeeld: een auto met kapotte motor staat van maandag 23.00 uur tot donderdag 01.00 uur
op straat. Kalenderdagen: overtreding (vier dagen). Etmalen: geen (50 uur). -/
example : art5_4_overtreding .kalenderdagen
    ⟨true, ⟨hm 23 0, 3 * 1440 + hm 1 0, by unfold hm; omega⟩⟩ = true := by decide
example : art5_4_overtreding .etmalen
    ⟨true, ⟨hm 23 0, 3 * 1440 + hm 1 0, by unfold hm; omega⟩⟩ = false := by decide

/-! ## APV 5:5 Voertuigwrakken -/

/-- Feiten bij APV 5:5. -/
structure Art5_5_Situatie where
  geparkeerdOpDeWeg : Bool
  /-- "rijtechnisch in onvoldoende staat van onderhoud" (open norm). -/
  rijtechnischOnvoldoende : Bool
  /-- "of tevens in een verwaarloosde toestand" (open norm). -/
  verwaarloosd : Bool
  /-- Lid 2: de situatie wordt voorzien door de Wet milieubeheer (oud). -/
  wetMilieubeheer : Bool
  deriving Repr

/-- APV 5:5 lid 1 en 2. **Interpretatie:** "in onvoldoende staat van onderhoud of tevens in een
verwaarloosde toestand" lezen we als een gewone "of" (één van beide volstaat); "of tevens" is
taalkundig onduidelijk. -/
def art5_5_overtreding (s : Art5_5_Situatie) : Bool :=
  s.geparkeerdOpDeWeg && (s.rijtechnischOnvoldoende || s.verwaarloosd) && !s.wetMilieubeheer

/-! ## APV 5:6 Kampeermiddelen en andere vaartuigen [sic] -/

/-- Feiten bij APV 5:6. -/
structure Art5_6_Situatie where
  /-- Een voertuig "dat voor recreatie of anderszins voor andere dan verkeersdoeleinden wordt
  gebruikt". -/
  recreatievoertuig : Bool
  /-- Periode dat het voertuig onafgebroken op de weg geplaatst is of gehouden wordt. -/
  periode : Periode
  /-- Lid 1 onder b: geparkeerd op een aangewezen plaats waar dit naar het oordeel van het
  college schadelijk is voor het uiterlijk aanzien. -/
  aangewezenSchadelijk : Bool
  /-- Lid 3: beperkingengebiedactiviteit (weg met regels uit de Zuid-Hollandse
  omgevingsverordening). -/
  beperkingengebied : Bool
  /-- Lid 2: ontheffing van het verbod in lid 1 onder a. -/
  ontheffingLid1a : Bool

/-- APV 5:6 lid 1 onder a: "langer dan op drie achtereenvolgende dagen" op de weg. -/
def art5_6_lid1a_verboden (l : DagenLezing) (s : Art5_6_Situatie) : Bool :=
  s.recreatievoertuig && langerDanDagen l 3 s.periode

/-- APV 5:6 lid 1 onder b. -/
def art5_6_lid1b_verboden (s : Art5_6_Situatie) : Bool :=
  s.recreatievoertuig && s.aangewezenSchadelijk

/-- APV 5:6 lid 1–3: overtreding. Lid 2 geeft alleen ontheffing van lid 1 onder a; lid 3 sluit
het hele eerste lid uit. -/
def art5_6_overtreding (l : DagenLezing) (s : Art5_6_Situatie) : Bool :=
  !s.beperkingengebied &&
    ((art5_6_lid1a_verboden l s && !s.ontheffingLid1a) || art5_6_lid1b_verboden s)

/-- APV 5:6 lid 4: § 4.1.3.3 Awb **wel** van toepassing. -/
def art5_6_lid4_fictie : FictieveBeschikking := .vanToepassing

/-- Een ontheffing (lid 2) helpt niet tegen het verbod van lid 1 onder b. -/
theorem art5_6_ontheffing_niet_voor_lid1b (l : DagenLezing) (s : Art5_6_Situatie)
    (hb : art5_6_lid1b_verboden s = true) (hg : s.beperkingengebied = false) :
    art5_6_overtreding l s = true := by
  simp [art5_6_overtreding, hb, hg]

/-! ## APV 5:7 Reclamevoertuigen -/

/-- Feiten bij APV 5:7. -/
structure Art5_7_Situatie where
  geparkeerdOpDeWeg : Bool
  /-- Voorzien van een aanduiding van handelsreclame (art. 1:1). -/
  aanduidingHandelsreclame : Bool
  /-- "met het kennelijk doel om daarmee handelsreclame te maken" (open norm). -/
  kennelijkReclamedoel : Bool
  ontheffing : Bool
  deriving Repr

/-- APV 5:7 lid 1 en 2: overtreding. -/
def art5_7_overtreding (s : Art5_7_Situatie) : Bool :=
  s.geparkeerdOpDeWeg && s.aanduidingHandelsreclame && s.kennelijkReclamedoel && !s.ontheffing

/-- APV 5:7 lid 3: § 4.1.3.3 Awb **wel** van toepassing. -/
def art5_7_lid3_fictie : FictieveBeschikking := .vanToepassing

/-! ## APV 5:8 Grote voertuigen -/

/-- Afmetingen van een voertuig **met inbegrip van de lading**, in centimeters. -/
structure Afmetingen where
  lengteCm : Nat
  hoogteCm : Nat
  deriving DecidableEq, Repr

/-- APV 5:8 lid 1: "een lengte … van meer dan 6 meter of een hoogte van meer dan 2,4 meter". -/
def art5_8_lid1_groot (a : Afmetingen) : Bool :=
  decide (a.lengteCm > 600) || decide (a.hoogteCm > 240)

/-- APV 5:8 lid 2: "een lengte … van meer dan 6 meter" (hoogte speelt hier geen rol). -/
def art5_8_lid2_groot (a : Afmetingen) : Bool :=
  decide (a.lengteCm > 600)

/-- Feiten bij APV 5:8. -/
structure Art5_8_Situatie where
  afmetingen : Afmetingen
  /-- Lid 1: op een aangewezen plaats waar dit naar het oordeel van het college schadelijk is
  voor het uiterlijk aanzien. -/
  aangewezenPlaatsLid1 : Bool
  /-- Lid 2: op een aangewezen weg waar dit naar het oordeel van het college buitensporig is
  met het oog op de verdeling van parkeerruimte. -/
  aangewezenWegLid2 : Bool
  /-- Lid 3 onder a: gebruikt door of ten behoeve van het vervoer van invaliden. -/
  invalidenvervoer : Bool
  /-- Lid 3 onder c: camper, kampeerauto, caravan of kampeerwagen. -/
  kampeervoertuig : Bool
  /-- Periode dat het voertuig onafgebroken op de weg staat (lid 3 onder c). -/
  periode : Periode
  /-- Het moment waarop de situatie beoordeeld wordt (lid 3 onder b). -/
  moment : Moment
  /-- Het moment valt op een erkende feestdag (zie `art5_8_lid3b_werkdag`). -/
  feestdag : Bool
  /-- Lid 4: ontheffing voor het verbod van lid 1. -/
  ontheffingLid1 : Bool
  /-- Lid 4: ontheffing voor het verbod van lid 2. -/
  ontheffingLid2 : Bool

/-- APV 5:8 lid 3 onder b: "werkdagen van maandag tot en met vrijdag". **Interpretatie:** een
erkende feestdag (Algemene termijnenwet) op een doordeweekse dag is geen werkdag. -/
def art5_8_lid3b_werkdag (t : Moment) (feestdag : Bool) : Bool :=
  !t.dag.isWeekend && !feestdag

/-- APV 5:8 lid 3 onder b: het verbod van lid 2 geldt niet op werkdagen "dagelijks van 08.00 uur
tot 18.00 uur" (halfopen, zoals `Apv.tussen`). -/
def art5_8_lid3b_vrijgesteld (t : Moment) (feestdag : Bool) : Bool :=
  art5_8_lid3b_werkdag t feestdag && decide (tussen (hm 8 0) (hm 18 0) t.minuut)

/-- APV 5:8 lid 3 onder c: kampeervoertuigen die "niet langer dan drie achtereenvolgende dagen
op de weg worden geplaatst of gehouden" vallen niet onder lid 2. -/
def art5_8_lid3c_vrijgesteld (l : DagenLezing) (s : Art5_8_Situatie) : Bool :=
  s.kampeervoertuig && !langerDanDagen l 3 s.periode

/-- APV 5:8 lid 1 en lid 3 onder a. -/
def art5_8_lid1_verboden (s : Art5_8_Situatie) : Bool :=
  art5_8_lid1_groot s.afmetingen && s.aangewezenPlaatsLid1 && !s.invalidenvervoer

/-- APV 5:8 lid 2 en lid 3 onder b en c. -/
def art5_8_lid2_verboden (l : DagenLezing) (s : Art5_8_Situatie) : Bool :=
  art5_8_lid2_groot s.afmetingen && s.aangewezenWegLid2 &&
    !art5_8_lid3b_vrijgesteld s.moment s.feestdag && !art5_8_lid3c_vrijgesteld l s

/-- APV 5:8 lid 1–4: overtreding. -/
def art5_8_overtreding (l : DagenLezing) (s : Art5_8_Situatie) : Bool :=
  (art5_8_lid1_verboden s && !s.ontheffingLid1) ||
    (art5_8_lid2_verboden l s && !s.ontheffingLid2)

/-- APV 5:8 lid 5: § 4.1.3.3 Awb **wel** van toepassing. -/
def art5_8_lid5_fictie : FictieveBeschikking := .vanToepassing

/-- Wat voor lid 2 "groot" is, is dat ook voor lid 1. -/
theorem art5_8_lid2_groot_dan_lid1_groot (a : Afmetingen)
    (h : art5_8_lid2_groot a = true) : art5_8_lid1_groot a = true := by
  simp [art5_8_lid2_groot, art5_8_lid1_groot] at *; omega

/-- Precies 6 meter lang en 2,4 meter hoog is **niet** groot ("meer dan"). -/
example : art5_8_lid1_groot ⟨600, 240⟩ = false := by decide
example : art5_8_lid1_groot ⟨600, 241⟩ = true := by decide

/-- Lid 3 onder b: het verbod van lid 2 geldt op een werkdag tussen 08.00 en 18.00 uur niet,
in het weekend wel. -/
example : art5_8_lid3b_vrijgesteld ⟨.dinsdag, hm 12 0, by decide⟩ false = true := by decide
example : art5_8_lid3b_vrijgesteld ⟨.dinsdag, hm 18 0, by decide⟩ false = false := by decide
example : art5_8_lid3b_vrijgesteld ⟨.zaterdag, hm 12 0, by decide⟩ false = false := by decide
/-- Tweede Kerstdag op een dinsdag, 12.00 uur: geen werkdag, dus wel verboden (interpretatie). -/
example : art5_8_lid3b_vrijgesteld ⟨.dinsdag, hm 12 0, by decide⟩ true = false := by decide

/-- De vrijstelling van lid 3 onder b geldt nooit in het weekend. -/
theorem art5_8_lid3b_nooit_weekend (t : Moment) (f : Bool) (h : t.dag.isWeekend = true) :
    art5_8_lid3b_vrijgesteld t f = false := by
  simp [art5_8_lid3b_vrijgesteld, art5_8_lid3b_werkdag, h]

/-! ### Samenhang 5:6 en 5:8 -/

/-- Een kampeervoertuig als situatie voor 5:6, afgeleid uit een 5:8-situatie. -/
def art5_8_als_art5_6 (s : Art5_8_Situatie) (ontheffing5_6 : Bool) : Art5_6_Situatie :=
  { recreatievoertuig := s.kampeervoertuig, periode := s.periode,
    aangewezenSchadelijk := false, beperkingengebied := false,
    ontheffingLid1a := ontheffing5_6 }

/-- Consistentie 5:6 en 5:8: voor een kampeervoertuig geldt de vrijstelling van 5:8 lid 3
onder c **precies** wanneer 5:6 lid 1 onder a niet overtreden wordt (bij dezelfde lezing van
"drie achtereenvolgende dagen"). De bewoordingen verschillen ("langer dan op drie" tegenover
"niet langer dan drie") maar sluiten op elkaar aan. -/
theorem art5_8_lid3c_iff_niet_art5_6_lid1a (l : DagenLezing) (s : Art5_8_Situatie) (o : Bool)
    (hk : s.kampeervoertuig = true) :
    art5_8_lid3c_vrijgesteld l s = true ↔ art5_6_lid1a_verboden l (art5_8_als_art5_6 s o) = false := by
  simp [art5_8_lid3c_vrijgesteld, art5_6_lid1a_verboden, art5_8_als_art5_6, hk]

/-- Een voorbeeld-camper van 7 meter, vijf dagen op een aangewezen weg, beoordeeld op een
zaterdag om 12.00 uur. -/
def art5_8_voorbeeldCamper : Art5_8_Situatie :=
  { afmetingen := ⟨700, 300⟩, aangewezenPlaatsLid1 := false, aangewezenWegLid2 := true,
    invalidenvervoer := false, kampeervoertuig := true,
    periode := ⟨0, 5 * 1440, by decide⟩, moment := ⟨.zaterdag, hm 12 0, by decide⟩,
    feestdag := false, ontheffingLid1 := false, ontheffingLid2 := false }

/-- Twee ontheffingen nodig: een camper die langer dan drie dagen blijft staan met een
ontheffing van 5:6 (lid 2) overtreedt 5:6 niet, maar overtreedt (zonder aparte ontheffing op
grond van 5:8 lid 4) wél 5:8 lid 2: de vrijstelling van 5:8 lid 3 onder c kijkt alleen naar de
duur, niet naar een ontheffing van 5:6. -/
theorem art5_8_ontheffing_5_6_niet_genoeg (l : DagenLezing) :
    art5_6_overtreding l (art5_8_als_art5_6 art5_8_voorbeeldCamper true) = false ∧
    art5_8_overtreding l art5_8_voorbeeldCamper = true := by
  cases l <;> decide

/-! ## APV 5:8a Verboden te slapen in grote voertuigen -/

/-- Feiten bij APV 5:8a. -/
structure Art5_8a_Situatie where
  voertuig : H1.Vervoermiddel
  ingerichtVoorPersonen : Bool
  toegestaneMaximummassaKg : Nat
  /-- Geparkeerd op een door het college aangewezen plaats. -/
  aangewezenPlaats : Bool
  /-- "met het kennelijke doel deze als slaapplaats te gebruiken of daarin te slapen". -/
  kennelijkSlaapdoel : Bool
  deriving Repr

/-- APV 5:8a. Het artikel kent geen ontheffing en geen maatcriterium: ondanks de titel
("grote voertuigen") gaat het om elke vrachtauto, ongeacht de afmetingen van 5:8. -/
def art5_8a_overtreding (s : Art5_8a_Situatie) : Bool :=
  H4.art4_6c_vrachtauto s.voertuig s.ingerichtVoorPersonen s.toegestaneMaximummassaKg &&
    s.aangewezenPlaats && s.kennelijkSlaapdoel

/-! ## APV 5:9 Uitzichtbelemmerende voertuigen -/

/-- APV 5:9 lid 1: "een lengte van meer dan 6 meter of een hoogte van meer dan 2,4 meter". -/
def art5_9_groot (a : Afmetingen) : Bool :=
  art5_8_lid1_groot a

/-- Feiten bij APV 5:9. -/
structure Art5_9_Situatie where
  afmetingen : Afmetingen
  geparkeerdOpDeWeg : Bool
  /-- Afstand tot een voor bewoning of ander dagelijks gebruik bestemd gebouw, in cm. -/
  afstandTotGebouwCm : Nat
  /-- Uitzicht op hinderlijke wijze belemmerd, of anderszins hinder of overlast (open norm). -/
  hinderlijk : Bool
  /-- Lid 2: aanwezig voor noodzakelijke werkzaamheden, gedurende de daarvoor nodige tijd. -/
  noodzakelijkeWerkzaamheden : Bool
  deriving Repr

/-- APV 5:9: "bij of binnen een afstand van 6 meter" lezen we als afstand ≤ 6 meter. Er is geen
ontheffing. -/
def art5_9_overtreding (s : Art5_9_Situatie) : Bool :=
  art5_9_groot s.afmetingen && s.geparkeerdOpDeWeg && decide (s.afstandTotGebouwCm ≤ 600) &&
    s.hinderlijk && !s.noodzakelijkeWerkzaamheden

/-- 5:9 en 5:8 lid 1 hanteren dezelfde maatgrens voor "groot". -/
theorem art5_9_groot_eq_art5_8_lid1 (a : Afmetingen) : art5_9_groot a = art5_8_lid1_groot a :=
  rfl

/-! ## APV 5:10 Parkeren of laten stilstaan anders dan op de rijbaan -/

/-- Feiten bij APV 5:10. -/
structure Art5_10_Situatie where
  /-- Op een door het college aangewezen, niet tot de rijbaan behorend weggedeelte. -/
  aangewezenWeggedeelte : Bool
  /-- Parkeren of laten stilstaan. -/
  parkerenOfStilstaan : Bool
  /-- Lid 2: werkzaamheden in opdracht van een bestuursorgaan of openbaar lichaam. -/
  overheidsopdracht : Bool
  deriving Repr

/-- APV 5:10 lid 1 en 2. Geen ontheffing. -/
def art5_10_overtreding (s : Art5_10_Situatie) : Bool :=
  s.aangewezenWeggedeelte && s.parkerenOfStilstaan && !s.overheidsopdracht

/-- APV 5:10 lid 1, "niet tot de rijbaan behorend weggedeelte", met de rijbaan van art. 1
RVV 1990. Een aanwijzing door het college kan alleen zo'n weggedeelte betreffen. -/
def art5_10_nietRijbaan (w : Wetgeving.RVV1990.Weggedeelte) : Bool :=
  !Wetgeving.RVV1990.art1_rijbaan w

/-- Een fietspad (en een trottoir, dat niet voor rijdende voertuigen bestemd is) kan het college
onder 5:10 aanwijzen; een rijbaan niet. -/
example : art5_10_nietRijbaan { bestemdVoorRijdendeVoertuigen := true,
                                fietspadOfFietsBromfietspad := true } = true ∧
    art5_10_nietRijbaan { bestemdVoorRijdendeVoertuigen := false } = true ∧
    art5_10_nietRijbaan { bestemdVoorRijdendeVoertuigen := true } = false := by decide

/-! ## APV 5:11 Aantasting groenvoorzieningen door voertuigen -/

/-- Feiten bij APV 5:11. -/
structure Art5_11_Situatie where
  /-- Rijden door, of laten staan in, een park, plantsoen, gemeentelijke beplanting of
  groenstrook. -/
  inGroen : Bool
  /-- Lid 2 onder a: op de weg. -/
  opDeWeg : Bool
  /-- Lid 2 onder b: werkzaamheden door of vanwege de overheid. -/
  overheidswerk : Bool
  /-- Lid 2 onder c: standplaats op een daarvoor bestemd terrein. -/
  standplaatsterrein : Bool
  /-- Lid 3: ontheffing. -/
  ontheffing : Bool
  deriving Repr

/-- APV 5:11 lid 1–3: overtreding. -/
def art5_11_overtreding (s : Art5_11_Situatie) : Bool :=
  s.inGroen && !s.opDeWeg && !s.overheidswerk && !s.standplaatsterrein && !s.ontheffing

/-! ## APV 5:12 Overlast van fiets of bromfiets -/

/-- Feiten bij APV 5:12. -/
structure Art5_12_Situatie where
  /-- Lid 1: een aangewezen plaats (uiterlijk aanzien, overlast, openbare gezondheid). -/
  aangewezenLid1 : Bool
  /-- Lid 1: onbeheerd buiten de daarvoor bestemde ruimten of plaatsen. -/
  onbeheerdBuitenStalling : Bool
  /-- Lid 2: een aangewezen plaats. -/
  aangewezenLid2 : Bool
  /-- Periode dat de fiets of bromfiets onafgebroken staat. -/
  periode : Periode

/-- APV 5:12 lid 1. -/
def art5_12_lid1_overtreding (s : Art5_12_Situatie) : Bool :=
  s.aangewezenLid1 && s.onbeheerdBuitenStalling

/-- APV 5:12 lid 2: "langer dan dertig dagen onafgebroken". -/
def art5_12_lid2_overtreding (l : DagenLezing) (s : Art5_12_Situatie) : Bool :=
  s.aangewezenLid2 && langerDanDagen l 30 s.periode

/-- APV 5:12: overtreding van lid 1 of lid 2. Er is geen ontheffing. -/
def art5_12_overtreding (l : DagenLezing) (s : Art5_12_Situatie) : Bool :=
  art5_12_lid1_overtreding s || art5_12_lid2_overtreding l s

/-- Een fiets die 30 × 24 uur staat (van dag 0, 00.00 uur tot dag 30, 00.00 uur) is volgens de
etmalen-lezing niet "langer dan dertig dagen", maar raakt wel 31 kalenderdagen. -/
example : art5_12_lid2_overtreding .etmalen ⟨false, false, true, ⟨0, 30 * 1440, by decide⟩⟩
    = false := by decide
example : art5_12_lid2_overtreding .kalenderdagen ⟨false, false, true, ⟨0, 30 * 1440, by decide⟩⟩
    = true := by decide

/-! ## Afdeling 1: Awb § 4.1.3.3 -/

/-- APV 5:2 lid 4, 5:3 lid 2, 5:6 lid 2, 5:7 lid 2, 5:8 lid 4 en 5:11 lid 3. -/
def parkeerOntheffingsorgaan : Bestuursorgaan := .college

/-- In afdeling 1 is de regeling van de positieve fictieve beschikking niet uniform: 5:2 en 5:3
sluiten haar uit, 5:6, 5:7 en 5:8 verklaren haar van toepassing, zonder zichtbare reden voor
het verschil. -/
theorem art5_2_fictie_niet_uniform_afd1 :
    art5_2_lid5_fictie = .nietVanToepassing ∧ art5_3_lid3_fictie = .nietVanToepassing ∧
    art5_6_lid4_fictie = .vanToepassing ∧ art5_7_lid3_fictie = .vanToepassing ∧
    art5_8_lid5_fictie = .vanToepassing :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example : art5_2_lid5_fictie.beschikking 56 57 none = none := by decide
example : (art5_6_lid4_fictie.beschikking 56 57 none).map (·.inWerking) = some 59 := by decide

end Apv.H5
