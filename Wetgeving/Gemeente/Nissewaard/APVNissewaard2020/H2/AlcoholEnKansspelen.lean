import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Sluitingstijden
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Werkdagen
import Wetgeving.Rijk.Alcoholwet.H01.Vergunning
import Wetgeving.Rijk.WetOpDeKansspelen.Titel5a.Speelautomaten
import Wetgeving.Gemeente.Nissewaard.VerordeningSpeelautomatenhal.H01.Speelautomatenhal
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan

/-!
# Hoofdstuk 2, afdeling 5 en 7 — Alcoholwet en speelgelegenheden (2:34a–2:34c, 2:38a#2–2:40)

Brontekst: `bron/tekst/H2.md`. De begrippen komen uit de Alcoholwet en de Wet op de kansspelen.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020
open Wetgeving.Alcoholwet (Drank Verstrekking Organisatie)
open Wetgeving.WetOpDeKansspelen (Aanbod Horeca Toestel)

/-! ## 2:34a Definities -/

/-- De acht begrippen van APV 2:34a. -/
@[artikel "2:34a"]
inductive art2_34a_Begrip where
  | alcoholhoudendeDrank | horecabedrijf | horecalokaliteit | inrichting
  | paracommercieleRechtspersoon | sterkeDrank | slijtersbedrijf | zwakAlcoholhoudendeDrank
  deriving DecidableEq, Repr

/-- Waarover een begrip van 2:34a iets zegt. -/
@[artikel "2:34a"]
inductive Art2_34a_Zaak where
  | drank (d : Drank)
  /-- Een activiteit: de verstrekkingen die ertoe horen. -/
  | bedrijf (vs : List Verstrekking)
  | ruimte (r : Wetgeving.Alcoholwet.Ruimte)
  | organisatie (o : Organisatie)
  deriving DecidableEq, Repr

open Wetgeving.Alcoholwet in
/-- APV 2:34a: "dat wat daaronder wordt verstaan in de Alcoholwet" (art. 1). -/
@[artikel "2:34a"]
def art2_34a_betekenis : art2_34a_Begrip → Art2_34a_Zaak → Bool
  | .alcoholhoudendeDrank, .drank d => art1_alcoholhoudend d
  | .sterkeDrank, .drank d => art1_sterkeDrank d
  | .zwakAlcoholhoudendeDrank, .drank d => art1_zwakAlcoholhoudend d
  | .horecabedrijf, .bedrijf vs => art1_horecabedrijf vs
  | .slijtersbedrijf, .bedrijf vs => art1_slijtersbedrijf vs
  | .horecalokaliteit, .ruimte r => art1_horecalokaliteit r
  | .inrichting, .ruimte r => art1_inrichting r
  | .paracommercieleRechtspersoon, .organisatie o => art1_paracommercieel o
  | _, _ => false

/-- Bier van 5% is zwak-alcoholhoudend, jenever van 35% sterk; malt van 0,5% geen van beide. -/
example :
    art2_34a_betekenis .zwakAlcoholhoudendeDrank (.drank { promille := 50 }) = true ∧
    art2_34a_betekenis .sterkeDrank (.drank { promille := 350 }) = true ∧
    art2_34a_betekenis .alcoholhoudendeDrank (.drank { promille := 5 }) = false := by decide

/-! ## 2:34b Paracommerciële rechtspersonen -/

/-- Categorieën in APV 2:34b leden 1, 3 en 4. -/
@[artikel "2:34b"]
inductive Art2_34b_Soort where
  | sportief | socialeInteractie | overige
  deriving DecidableEq, Repr

/-- De categorie van een organisatie; `none` als zij volgens de Alcoholwet geen paracommerciële
rechtspersoon is en 2:34b niet geldt. `socialeInteractieUitDoel`: het faciliteren van sociale
interactie vloeit direct voort uit de doelstellingen (lid 3), een beoordeling van de statuten. Een
studentensportvereniging valt onder lid 1 én 3; wij kiezen lid 1, dat door lid 2 ruimer is. -/
@[artikel "2:34b"]
def art2_34b_soort (o : Organisatie) (socialeInteractieUitDoel : Bool) : Option Art2_34b_Soort :=
  if !Wetgeving.Alcoholwet.art1_paracommercieel o then none
  else if Wetgeving.Alcoholwet.paracommercieelSportief o then some .sportief
  else if socialeInteractieUitDoel then some .socialeInteractie
  else some .overige

/-- APV 2:34b leden 1 en 3: "van 12:00 uur tot en met 00:00 uur". -/
@[artikel "2:34b"]
def art2_34b_regulier (t : Moment) : Bool := decide (hm 12 0 ≤ t.minuut) || t.minuut == 0

/-- APV 2:34b lid 2: na een verenigings- of wedstrijdactiviteit die eindigt in het laatste uur vóór
of na afloop van de schenktijd (00.00 uur), mag tot één uur na het einde worden verstrekt. `t` valt na
die middernacht. De activiteit was toen al begonnen en eindigt vóór de volgende schenktijd (12.00
uur); een activiteit overdag geeft dus geen uitloop. -/
@[artikel "2:34b" 2]
def art2_34b_lid2_uitloop (activiteit : Periode) (t : Moment) : Bool :=
  let middernacht := t.dag * 1440
  decide (activiteit.van.tijdstip ≤ middernacht) &&
    decide (middernacht ≤ activiteit.tot.tijdstip + 60) &&
    decide (activiteit.tot.tijdstip < middernacht + hm 12 0) &&
    decide (t.tijdstip ≤ activiteit.tot.tijdstip + 60)

/-- APV 2:34b lid 4: van één uur vóór tot één uur na een activiteit binnen de statutaire doelen. -/
@[artikel "2:34b" 4]
def art2_34b_lid4_rondActiviteit (activiteit : Periode) (t : Moment) : Bool :=
  decide (activiteit.van.tijdstip ≤ t.tijdstip + 60) &&
    decide (t.tijdstip ≤ activiteit.tot.tijdstip + 60)

/-- APV 2:34b leden 1–4: alcohol mag op `t` worden verstrekt. `activiteiten`: verenigings- en
wedstrijdactiviteiten (lid 2) of activiteiten binnen de statutaire doelen (lid 4). -/
@[artikel "2:34b"]
def art2_34b_schenktijd (soort : Art2_34b_Soort) (activiteiten : List Periode) (t : Moment) : Bool :=
  match soort with
  | .sportief => art2_34b_regulier t || activiteiten.any (art2_34b_lid2_uitloop · t)
  | .socialeInteractie => art2_34b_regulier t
  | .overige => activiteiten.any (art2_34b_lid4_rondActiviteit · t)

/-- Een ontheffing van de burgemeester op grond van art. 4 lid 4 Alcoholwet. 2:34b noemt haar niet;
zij volgt rechtstreeks uit de wet. -/
@[artikel "2:34b"]
structure Art2_34b_Ontheffing where
  van : Dag
  totEnMet : Dag
  bijzondereGelegenheid : Bool := true
  deriving DecidableEq, Repr

/-- De ontheffing geldt op dag `d` en blijft binnen art. 4 lid 4 Alcoholwet (twaalf dagen). -/
def Art2_34b_Ontheffing.geldtOp (o : Art2_34b_Ontheffing) (d : Dag) : Bool :=
  Wetgeving.Alcoholwet.art4_lid4_kanOntheffen .burgemeester o.bijzondereGelegenheid
      (o.totEnMet + 1 - o.van) &&
    decide (o.van ≤ d) && decide (d ≤ o.totEnMet)

/-- APV 2:34b leden 1–4: een paracommerciële rechtspersoon verstrekt buiten de schenktijden
alcoholhoudende drank. -/
@[artikel "2:34b" 1]
def art2_34b_lid1_4_overtreding (o : Organisatie) (socialeInteractieUitDoel : Bool) (drank : Drank)
    (activiteiten : List Periode) (ontheffing : Option Art2_34b_Ontheffing) (t : Moment) : Bool :=
  (art2_34b_soort o socialeInteractieUitDoel).any fun s =>
    Wetgeving.Alcoholwet.art1_alcoholhoudend drank && !art2_34b_schenktijd s activiteiten t &&
      !ontheffing.any (·.geldtOp t.dag)

/-- De Alcoholwet beslist wie en wat: een sportclub mag zaterdag om 11.00 uur geen bier schenken, wel
malt van 0,5%. Is de kantine verpacht, dan geldt 2:34b niet. Met een ontheffing mag het wel. -/
example :
    let club : Organisatie := ⟨.vereniging, [.sportief], true⟩
    let t : Moment := .inPeilweek .zaterdag 11 0
    let overtreedt (o : Organisatie) (p : Nat) (h : Option Art2_34b_Ontheffing) :=
      art2_34b_lid1_4_overtreding o false { promille := p } [] h t
    overtreedt club 50 none = true ∧ overtreedt club 5 none = false ∧
    overtreedt { club with horecabedrijfInEigenBeheer := false } 50 none = false ∧
    overtreedt club 50 (some ⟨t.dag, t.dag, true⟩) = false := by decide +kernel

/-- Lid 2: eindigt een wedstrijd vrijdag om 23.30 uur, dan mag de club tot en met 00.30 uur schenken;
een studentenvereniging (lid 3) alleen tot en met 00.00 uur. -/
example :
    let w : Periode := ⟨.inPeilweek .vrijdag 20 0, .inPeilweek .vrijdag 23 30⟩
    art2_34b_schenktijd .sportief [w] (.inPeilweek .zaterdag 0 30) = true ∧
    art2_34b_schenktijd .sportief [w] (.inPeilweek .zaterdag 0 31) = false ∧
    art2_34b_schenktijd .socialeInteractie [w] (.inPeilweek .zaterdag 0 0) = true ∧
    art2_34b_schenktijd .socialeInteractie [w] (.inPeilweek .zaterdag 0 30) = false := by
  decide +kernel

/-- Een wedstrijd op zaterdag van 10.00 tot 14.00 uur vervroegt de schenktijd niet. -/
example :
    let w : Periode := ⟨.inPeilweek .zaterdag 10 0, .inPeilweek .zaterdag 14 0⟩
    art2_34b_schenktijd .sportief [w] (.inPeilweek .zaterdag 11 0) = false ∧
    art2_34b_schenktijd .sportief [w] (.inPeilweek .zaterdag 12 0) = true := by
  decide +kernel

/-- Een bijeenkomst als bedoeld in leden 5–7. -/
@[artikel "2:34b"]
structure Art2_34b_Bijeenkomst where
  dag : Dag
  /-- Bijeenkomst van persoonlijke aard: niet gerelateerd aan de doelstelling (lid 5). -/
  persoonlijk : Bool := false
  /-- Gericht op personen die niet (rechtstreeks) bij de activiteiten zijn betrokken. -/
  externPubliek : Bool := false
  deriving DecidableEq, Repr

/-- Aantal bijeenkomsten van een soort in het kalenderjaar van dag `d`. -/
@[artikel "2:34b" 6]
def art2_34b_lid6_aantal (soort : Art2_34b_Bijeenkomst → Bool) (alle : List Art2_34b_Bijeenkomst)
    (d : Dag) : Nat :=
  (alle.filter fun b =>
    soort b && Wetgeving.Kalender.jaarVan b.dag == Wetgeving.Kalender.jaarVan d).length

/-- APV 2:34b lid 6: gekozen lezing met een afzonderlijk maximum van tien per kalenderjaar en per
soort bijeenkomst. `alle` bevat de beoordeelde bijeenkomst `b` en de eerdere waarbij alcohol is
verstrekt; een overlappende
bijeenkomst telt voor beide. -/
@[artikel "2:34b" 6]
def art2_34b_lid6_binnenMaximum (alle : List Art2_34b_Bijeenkomst) (b : Art2_34b_Bijeenkomst) : Bool :=
  (!b.persoonlijk || decide (art2_34b_lid6_aantal (·.persoonlijk) alle b.dag ≤ 10)) &&
    (!b.externPubliek || decide (art2_34b_lid6_aantal (·.externPubliek) alle b.dag ≤ 10))

/-- APV 2:34b leden 5 en 6: geen alcohol bij een bijzondere bijeenkomst als dat tot oneerlijke
mededinging leidt (lid 5, oordeel van de burgemeester), en ook niet boven het maximum van lid 6. Lid 5
geldt "onverminderd" lid 6: beide gelden naast elkaar, zodat het maximum geen vrijstelling van lid 5
is. -/
@[artikel "2:34b" 5]
def art2_34b_lid5_6_verboden (alle : List Art2_34b_Bijeenkomst) (b : Art2_34b_Bijeenkomst)
    (oneerlijkeMededinging : Prop) : Prop :=
  (b.persoonlijk = true ∨ b.externPubliek = true) ∧
    (oneerlijkeMededinging ∨ art2_34b_lid6_binnenMaximum alle b = false)

/-- De elfde bruiloft in een jaar is verboden, ook zonder oneerlijke mededinging; de tiende niet. -/
example :
    let bruiloft (d : Datum) : Art2_34b_Bijeenkomst := { dag := d.nr, persoonlijk := true }
    let b := bruiloft ⟨2024, 2, 9⟩
    let eerder (n : Nat) := b :: List.replicate n (bruiloft ⟨2024, 1, 5⟩)
    art2_34b_lid5_6_verboden (eerder 10) b False ∧ ¬ art2_34b_lid5_6_verboden (eerder 9) b False := by
  unfold art2_34b_lid5_6_verboden
  decide +kernel

/-- Tien bruiloften in 2023 tellen niet mee voor 2024; tien eerdere in 2024 wel. -/
example :
    let bruiloft (d : Datum) : Art2_34b_Bijeenkomst := { dag := d.nr, persoonlijk := true }
    let b := bruiloft ⟨2024, 2, 9⟩
    art2_34b_lid6_binnenMaximum (b :: List.replicate 10 (bruiloft ⟨2023, 12, 30⟩)) b = true ∧
    art2_34b_lid6_binnenMaximum (b :: List.replicate 10 (bruiloft ⟨2024, 1, 5⟩)) b = false := by
  decide +kernel

/-- APV 2:34b lid 7: melding aan de burgemeester uiterlijk tien werkdagen vóór de bijeenkomst. -/
@[artikel "2:34b" 7]
def art2_34b_lid7_tijdig (b : Art2_34b_Bijeenkomst) (melding : Option Dag) : Bool :=
  meldingVooraf 10 b.dag melding

/-- Voor een feest op vrijdag 9 februari 2024 moet de melding uiterlijk op 26 januari zijn gedaan. -/
example :
    let b : Art2_34b_Bijeenkomst := { dag := voorbeelddag.nr, persoonlijk := true }
    art2_34b_lid7_tijdig b (some (⟨2024, 1, 26⟩ : Datum).nr) = true ∧
    art2_34b_lid7_tijdig b (some (⟨2024, 1, 29⟩ : Datum).nr) = false := by decide +kernel

/-! ## 2:34c Beperkingen voor horeca- en slijtersbedrijven -/

/-- APV 2:34c: de burgemeester kan aan een vergunning van art. 3 Alcoholwet voorschriften verbinden en
haar beperken tot zwak-alcoholhoudende drank. De Alcoholwet beslist of zo'n vergunning voor de
activiteit bestaat; de vier belangen zijn oordelen van de burgemeester. -/
@[artikel "2:34c"]
def art2_34c_kanBeperken (plaats : Wetgeving.Alcoholwet.Art1_Lid3_Plaats) (vs : List Verstrekking)
    (orde veiligheid zedelijkheid volksgezondheid : Prop) : Prop :=
  Wetgeving.Alcoholwet.art3_vergunningplichtig plaats vs = true ∧
    (orde ∨ veiligheid ∨ zedelijkheid ∨ volksgezondheid)

/-- Wat een beperkte vergunning nog toelaat. -/
@[artikel "2:34c"]
def art2_34c_magNogVerstrekken (d : Drank) : Bool := Wetgeving.Alcoholwet.art1_zwakAlcoholhoudend d

/-- Een café dat bier schenkt valt onder 2:34c, een koffiehuis zonder alcohol niet. Na de beperking
mag het café nog bier schenken, maar geen jenever. -/
example :
    let glas (p : Nat) : Verstrekking := ⟨{ promille := p }, true, false, true, true⟩
    art2_34c_kanBeperken .elders [glas 50] True False False False ∧
    ¬ art2_34c_kanBeperken .elders [glas 0] True False False False ∧
    art2_34c_magNogVerstrekken { promille := 50 } = true ∧
    art2_34c_magNogVerstrekken { promille := 350 } = false :=
  ⟨⟨by decide, .inl trivial⟩, fun h => absurd h.1 (by decide), by decide, by decide⟩

/-! ## 2:38a (afdeling 7) Definities -/

/-- APV 2:38a (tweede voorkomen, afdeling 7) lid 1: definitie speelgelegenheid. -/
@[artikel "2:38a#2" 1]
def art2_38a_2_lid1_speelgelegenheid (publiekToegankelijk bedrijfsmatig spel
    geldOfInwisselbaarTeWinnenOfVerliezen : Prop) : Prop :=
  publiekToegankelijk ∧ bedrijfsmatig ∧ spel ∧ geldOfInwisselbaarTeWinnenOfVerliezen

/-- De begrippen van afdeling 7 die de Wet op de kansspelen omschrijft (2:39 en 2:40). -/
@[artikel "2:38a#2"]
inductive Art2_38a_2_Begrip where
  | kansspelautomaat (t : Toestel)
  | hoogdrempeligeInrichting (h : Horeca)
  | laagdrempeligeInrichting (h : Horeca)
  deriving DecidableEq, Repr

open Wetgeving.WetOpDeKansspelen in
/-- APV 2:38a (afdeling 7) lid 2: deze begrippen hebben de betekenis van de Wet op de kansspelen
(art. 30). -/
@[artikel "2:38a#2" 2]
def art2_38a_2_lid2_betekenis : Art2_38a_2_Begrip → Bool
  | .kansspelautomaat t => art30_c_kansspelautomaat t
  | .hoogdrempeligeInrichting h => art30_d_hoogdrempelig h
  | .laagdrempeligeInrichting h => art30_e_laagdrempelig h

/-! ## 2:39 Speelgelegenheden -/

/-- De feiten over een gelegenheid die 2:38a (afdeling 7) lid 1 toetst. -/
@[artikel "2:39"]
structure Art2_39_Gelegenheid where
  publiekToegankelijk : Bool := true
  bedrijfsmatig : Bool := true
  /-- Er wordt enig spel beoefend. -/
  spel : Bool := true
  /-- Daarbij kunnen geld of in geld inwisselbare voorwerpen worden gewonnen of verloren. -/
  geldOfInwisselbaar : Bool := true
  deriving DecidableEq, Repr

/-- De gelegenheid is een speelgelegenheid volgens 2:38a (afdeling 7) lid 1. -/
def Art2_39_Gelegenheid.isSpeelgelegenheid (g : Art2_39_Gelegenheid) : Prop :=
  art2_38a_2_lid1_speelgelegenheid (g.publiekToegankelijk = true) (g.bedrijfsmatig = true)
    (g.spel = true) (g.geldOfInwisselbaar = true)

/-- APV 2:39 leden 1 en 2: vergunningplicht en afbakening. De Wet op de kansspelen beslist over het
aanbod, de Verordening speelautomatenhal over de hal (`none`: er is geen hal). -/
@[artikel "2:39"]
def art2_39_verboden (gelegenheid : Art2_39_Gelegenheid) (vergunning : Bool) (aanbod : List Aanbod)
    (hal : Option Wetgeving.VerordeningSpeelautomatenhal.Hal) : Prop :=
  overtreding gelegenheid.isSpeelgelegenheid
    (vergunning = true ∨ Wetgeving.WetOpDeKansspelen.speelgelegenheid_voorziet aanbod = true ∨
      hal.any Wetgeving.VerordeningSpeelautomatenhal.art4_voorziet = true)

instance (e : Art2_39_Gelegenheid) (v : Bool) (a : List Aanbod)
    (h : Option Wetgeving.VerordeningSpeelautomatenhal.Hal) : Decidable (art2_39_verboden e v a h) := by
  unfold art2_39_verboden Art2_39_Gelegenheid.isSpeelgelegenheid art2_38a_2_lid1_speelgelegenheid
  infer_instance

/-- De wet beslist: voor bingo om geld geldt het APV-verbod niet (de Wet op de kansspelen verbiedt het
al), voor een zaal met poolbiljart om geld wel. Een speelautomatenhal valt onder de verordening, maar
niet op een datum voordat die gold. Zonder geldprijs is het geen speelgelegenheid (2:38a lid 1). -/
example :
    let bingo : Aanbod := .spel ⟨true, true, false, true, true, false⟩
    let biljart : Aanbod := .spel ⟨true, false, true, true, true, false⟩
    let hal (op : Datum) : Wetgeving.VerordeningSpeelautomatenhal.Hal :=
      { op, speelautomatenhal := true }
    ¬ art2_39_verboden {} false [bingo] none ∧ art2_39_verboden {} false [biljart] none ∧
    ¬ art2_39_verboden {} false [biljart] (some (hal voorbeelddag)) ∧
    art2_39_verboden {} false [biljart] (some (hal ⟨2015, 2, 12⟩)) ∧
    ¬ art2_39_verboden { geldOfInwisselbaar := false } false [biljart] none := by decide

/-- APV 2:39 lid 3: verplichte weigering, naast de algemene weigeringsgronden. Onder a is een oordeel
van de burgemeester; onder b volgt uit het omgevingsplan. -/
@[artikel "2:39" 3]
def art2_39_lid3_moetWeigeren {L : Type} (ontoelaatbareInvloedWoonLeefOfOrde : Prop)
    (d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel L) (op : Datum) (plaats : L)
    (a : Wetgeving.OmgevingsplanNissewaard.Activiteit) : Prop :=
  ontoelaatbareInvloedWoonLeefOfOrde ∨
    Wetgeving.OmgevingsplanNissewaard.strijdMetOmgevingsplan d op.nr plaats
      { a with gebruik := .speelgelegenheid } = true

/-- Een (verzonnen) plan dat op perceel 1 alleen openbare inrichtingen toelaat, dwingt daar tot
weigeren van een speelgelegenheid; op perceel 2 niet. -/
example :
    let d : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Nat := { besluiten := [
      { figuur := .bestemmingsplan, inwerkingtreding := 0
        regels := [{ bron := "voorbeeld", geldtOp := (· == 1)
                     werking := .functie fun a => a.gebruik == .openbareInrichting }] }] }
    let a : Wetgeving.OmgevingsplanNissewaard.Activiteit :=
      { gebruik := .speelgelegenheid, feiten := { plaats := .bouwwerk } }
    art2_39_lid3_moetWeigeren False d voorbeelddag 1 a ∧
    ¬ art2_39_lid3_moetWeigeren False d voorbeelddag 2 a :=
  ⟨.inr (by decide +kernel), fun h => h.elim id fun h => absurd h (by decide +kernel)⟩

/-- APV 2:39 lid 4: geen positieve fictieve beschikking. -/
@[artikel "2:39" 4]
def art2_39_lid4_lexSilentioPositivo : Wetgeving.Dienstenwet.Regeling := .nietVanToepassing

/-! ## 2:40 Kansspelautomaten -/

/-- APV 2:40: het maximum voor hoogdrempelige (twee) en laagdrempelige (nul) inrichtingen, zoals de
Wet op de kansspelen die onderscheidt. `none`: geen van beide; 2:40 zegt dan niets. -/
@[artikel "2:40"]
def art2_40_maximum (h : Horeca) : Option Nat :=
  if art2_38a_2_lid2_betekenis (.hoogdrempeligeInrichting h) then some 2
  else if art2_38a_2_lid2_betekenis (.laagdrempeligeInrichting h) then some 0
  else none

/-- APV 2:40: het aantal kansspelautomaten onder de aanwezige toestellen blijft binnen het maximum. -/
@[artikel "2:40"]
def art2_40_toegestaan (h : Horeca) (toestellen : List Toestel) : Bool :=
  (art2_40_maximum h).all fun m =>
    decide ((toestellen.filter fun t => art2_38a_2_lid2_betekenis (.kansspelautomaat t)).length ≤ m)

/-- 2:40 zegt voor beide soorten hetzelfde als art. 30c lid 2 van de wet. -/
theorem art2_40_volgt_art30c (h : Horeca) (n m : Nat) (hm : art2_40_maximum h = some m) :
    m = Wetgeving.WetOpDeKansspelen.art30c_lid2_aantal n (.publiekToegankelijk (some h)) := by
  obtain ⟨h1, h2⟩ := Wetgeving.WetOpDeKansspelen.art30c_aantal_per_inrichting n h
  simp only [art2_40_maximum, art2_38a_2_lid2_betekenis] at hm
  by_cases hd : Wetgeving.WetOpDeKansspelen.art30_d_hoogdrempelig h = true
  · rw [h1 hd]; simpa [hd] using hm.symm
  · by_cases he : Wetgeving.WetOpDeKansspelen.art30_e_laagdrempelig h = true
    · rw [h2 he]; simpa [hd, he] using hm.symm
    · simp [hd, he] at hm

/-- De wet beslist: een café (18+, zonder andere activiteiten) mag twee kansspelautomaten hebben, geen
drie; een sportkantine geen enkele. Een behendigheidsautomaat telt niet mee. -/
example :
    let cafe : Horeca :=
      { ruimte := { besloten := true, bestemdVoorAlcoholTerPlaatse := true,
                    verstrekkingen := [⟨{ promille := 50 }, true, false, true, true⟩] }
        rechtmatig := true, bezoekStaatOpZichzelf := true, gerichtOp18Plus := true }
    let kantine := { cafe with bezoekStaatOpZichzelf := false }
    let gokkast : Toestel := ⟨true, true, false, false, false⟩
    let flipperkast : Toestel := ⟨true, true, true, true, true⟩
    art2_40_toegestaan cafe [gokkast, gokkast, flipperkast] = true ∧
    art2_40_toegestaan cafe [gokkast, gokkast, gokkast] = false ∧
    art2_40_toegestaan kantine [gokkast] = false ∧ art2_40_toegestaan kantine [flipperkast] = true := by
  decide

end Wetgeving.APVNissewaard2020.H2
