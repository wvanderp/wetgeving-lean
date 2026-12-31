import Basis.Kalender
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Maatregelen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Verdachte
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Schadevergoeding
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafrecht, Boek 1, titel VII en VIII: klacht, verjaring en transactie (art. 64–77 en 77d)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De verjaringstermijn volgt uit het strafmaximum dat Boek 2 bij een misdrijf bedreigt. Art. 77d (jeugd) staat hier, omdat
het op art. 70 voortbouwt.
-/

namespace Wetgeving.WetboekVanStrafrecht

open Kalender

/-! ## Art. 64–67: de klacht -/

/-- Over wie de klacht kan indienen (art. 64 en 65). -/
inductive Klager where
  | slachtoffer
  | wettigeVertegenwoordiger
  /-- Lid 2 en 3: de echtgenoot, ook de geregistreerde partner (art. 90octies). -/
  | echtgenoot
  | ouderOfKind
  /-- Lid 3: een bloedverwant in de rechte lijn. -/
  | bloedverwantRechteLijn
  | broerOfZus
  | ander
  deriving DecidableEq, Repr

/-- Iemand die een klacht zou kunnen indienen. -/
structure Klachtgerechtigde where
  leeftijd : Nat
  /-- Onder curatele, anders dan wegens verkwisting. -/
  onderCuratele : Bool := false
  /-- Een psychische stoornis, aandoening of handicap waardoor hij zijn belang bij de klacht niet kan beoordelen. -/
  kanBelangNietBeoordelen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 65 lid 1 en 4: kan iemand zelf klagen? Vanaf zestien jaar. -/
@[artikel "65" 1, artikel "65" 4]
def Klachtgerechtigde.zelfstandig (k : Klachtgerechtigde) : Bool :=
  decide (16 ≤ k.leeftijd) && !k.onderCuratele && !k.kanBelangNietBeoordelen

/-- De omstandigheden waarvan afhangt wie klaagt. -/
structure Klachtsituatie where
  slachtoffer : Klachtgerechtigde
  /-- Lid 2: het slachtoffer is overleden; `wildeGeenVervolging`: gebleken is dat het geen vervolging wilde. -/
  overleden : Bool := false
  wildeGeenVervolging : Bool := false
  /-- Lid 3: de klacht moet tegen de wettige vertegenwoordiger zelf worden gericht. -/
  tegenVertegenwoordiger : Bool := false
  /-- Lid 3: er is een echtgenoot of bloedverwant in de rechte lijn. -/
  naasteAanwezig : Bool := true
  deriving DecidableEq, Repr

/-- Art. 64 en 65: mag deze persoon klagen? Broers en zussen alleen als er in het geval van lid 3 geen echtgenoot of
bloedverwant in de rechte lijn is. -/
@[artikel "64", artikel "65" 1, artikel "65" 2, artikel "65" 3]
def Klachtsituatie.gerechtigd (s : Klachtsituatie) (k : Klager) : Bool :=
  if s.overleden then (k == .echtgenoot || k == .ouderOfKind) && !s.wildeGeenVervolging
  else if s.slachtoffer.zelfstandig then k == .slachtoffer
  else if s.tegenVertegenwoordiger then
    k == .echtgenoot || k == .bloedverwantRechteLijn || k == .ouderOfKind || (k == .broerOfZus && !s.naasteAanwezig)
  else k == .wettigeVertegenwoordiger

/-- Een vijftienjarige kan niet zelf klagen, ook niet over de ouder die hem vertegenwoordigt. -/
example : ({ slachtoffer := { leeftijd := 15 } } : Klachtsituatie).gerechtigd .slachtoffer = false ∧
    ({ slachtoffer := { leeftijd := 15 }, tegenVertegenwoordiger := true } : Klachtsituatie).gerechtigd .slachtoffer = false ∧
    ({ slachtoffer := { leeftijd := 16 } } : Klachtsituatie).gerechtigd .slachtoffer = true := by decide

/-- Art. 66 lid 1: de laatste dag om te klagen: drie maanden na de dag van kennisneming. Een maand is dertig dagen (art. 88)
en de Algemene termijnenwet schuift een einde in het weekend of op een feestdag door. Overlijden of verlies van het
klachtrecht verlengt de termijn niet (lid 2). -/
@[artikel "66" 1, artikel "66" 2, artikel "88"]
def art66_laatsteDag (kennisneming : Dag) : Option Dag := AlgemeneTermijnenwet.einddag kennisneming (.dagen (maand 3))

/-- Art. 67: de laatste dag om de klacht in te trekken: acht dagen na de dag van indiening. -/
@[artikel "67"]
def art67_laatsteDagIntrekken (ingediend : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ingediend (.dagen 8)

set_option maxRecDepth 8000 in
/-- **Drie maanden is negentig dagen.** Kennisneming op 10 juli 2024: de termijn eindigt op 8 oktober, niet op 10
oktober. -/
example : (art66_laatsteDag (Datum.nr ⟨2024, 7, 10⟩)).map datumVan = some ⟨2024, 10, 8⟩ := by decide

/-! ## Art. 68, 69 en 77: geen tweede vervolging -/

/-- Een eerdere afdoening van hetzelfde feit tegen dezelfde persoon (art. 68). -/
@[artikel "68"]
inductive EerdereAfdoening where
  /-- Lid 1: onherroepelijke uitspraak in Nederland, Aruba, Curaçao, Sint Maarten of de BES. -/
  | rechterKoninkrijk (herzieningMogelijk : Bool)
  /-- Lid 2 onder 1°: vrijspraak of ontslag door een andere rechter. -/
  | buitenlandVrijspraakOfOntslag
  /-- Lid 2 onder 2°: veroordeling elders; `strafVoltooid`: helemaal uitgevoerd, kwijtgescholden of verjaard. -/
  | buitenlandVeroordeling (strafOpgelegd strafVoltooid : Bool)
  /-- Lid 3: elders onherroepelijk afgedaan door te voldoen aan een voorwaarde. -/
  | buitenlandTransactie
  deriving DecidableEq, Repr

/-- Art. 68: staat de eerdere afdoening aan vervolging in de weg? -/
@[artikel "68" 1, artikel "68" 2, artikel "68" 3]
def EerdereAfdoening.beletVervolging : EerdereAfdoening → Bool
  | .rechterKoninkrijk herziening => !herziening
  | .buitenlandVrijspraakOfOntslag | .buitenlandTransactie => true
  | .buitenlandVeroordeling opgelegd voltooid => opgelegd && voltooid

/-- **Een buitenlandse schuldigverklaring zonder straf beschermt niet.** Een vrijspraak of transactie in het buitenland doet
dat wel. Art. 54 van de Schengenuitvoeringsovereenkomst kan verder gaan; dat valt buiten dit wetboek. -/
theorem art68_schuldigZonderStraf (v : Bool) : (EerdereAfdoening.buitenlandVeroordeling false v).beletVervolging = false := rfl

/-! ## Art. 70 en 77d: de verjaringstermijn -/

/-- Een feit, voor de vraag of en wanneer het verjaart. -/
structure Verjaringsfeit where
  artikel : Artikelnr
  lid : Nat := 1
  soort : Feitsoort := .misdrijf
  /-- De maxima die op het feit zijn gesteld. Bij poging, voorbereiding of medeplichtigheid zijn dat de verlaagde maxima
  (interpretatiekeuze; de andere lezing kijkt naar het voltooide misdrijf). -/
  maxima : Strafmaxima
  /-- Het slachtoffer was jonger dan achttien. -/
  minderjarigSlachtoffer : Bool := false
  /-- De leeftijd van de dader, als hij jonger dan achttien was (art. 77a). -/
  jeugdigeDader : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 70 lid 1 en 2 onder 1°: de termijn in jaren bij een maximum van zoveel dagen gevangenisstraf. `none`: verjaart
niet. -/
@[artikel "70" 1, artikel "70" 2]
def art70_misdrijf (gevangenisstraf : Nat) : Option Nat :=
  if jaar 12 ≤ gevangenisstraf then none
  else if jaar 8 ≤ gevangenisstraf then some 20
  else if jaar 3 < gevangenisstraf then some 12
  else some 6

/-- Art. 70 lid 2 onder 2° en 77d lid 3 onder b: seksuele misdrijven tegen een minderjarige die niet verjaren, hoewel er minder dan twaalf jaar op
staat. Interpretatiekeuze: "indien het feit is gepleegd ten aanzien van een persoon die de leeftijd van achttien jaren nog niet heeft bereikt"
hoort bij de hele reeks. Leest men het alleen bij art. 241, dan verjaren schuldverkrachting (242) en opzetverkrachting (243 lid 1) ook bij een
volwassen slachtoffer nooit. -/
@[artikel "70" 2, artikel "77d" 3]
def Verjaringsfeit.zedenZonderVerjaring (f : Verjaringsfeit) : Bool :=
  f.minderjarigSlachtoffer &&
    (srs!"241, 242, 245, 247, 252, 253".bevat f.artikel || (srs!"243, 246, 249".bevat f.artikel && f.lid == 1))

/-- De termijn voor een volwassen dader. -/
@[artikel "70" 1, artikel "70" 2]
def Verjaringsfeit.termijnVolwassene (f : Verjaringsfeit) : Option Nat :=
  match f.soort with
  | .overtreding => some 3
  | .misdrijf => if f.zedenZonderVerjaring then none else art70_misdrijf (f.maxima.gevangenisstraf.getD 0)

/-- Art. 77d lid 2: seksueel benaderen van een kind (art. 251) door iemand van zestien of ouder: de termijn wordt niet gehalveerd. -/
@[artikel "77d" 2]
def Verjaringsfeit.jeugdNietGehalveerd (f : Verjaringsfeit) (leeftijd : Nat) : Bool :=
  decide (16 ≤ leeftijd) && f.minderjarigSlachtoffer && f.artikel == sr!"251"

/-- Art. 70 en 77d: de verjaringstermijn in jaren; `none`: het feit verjaart niet. Voor een jeugdige is de termijn bij
misdrijven de helft (lid 1), en twintig jaar waar een volwassene altijd vervolgbaar blijft (lid 3). -/
@[artikel "70", artikel "77d" 1, artikel "77d" 2, artikel "77d" 3]
def Verjaringsfeit.termijn (f : Verjaringsfeit) : Option Nat :=
  match f.jeugdigeDader with
  | none => f.termijnVolwassene
  | some l => match f.termijnVolwassene, f.soort with
    | none, _ => some 20
    | some n, .overtreding => some n
    | some n, .misdrijf => some (if f.jeugdNietGehalveerd l then n else n / 2)

/-- Bij een jeugdige verjaart alles. -/
theorem Verjaringsfeit.jeugdVerjaartAltijd (f : Verjaringsfeit) (l : Nat) (h : f.jeugdigeDader = some l) :
    f.termijn.isSome = true := by
  unfold Verjaringsfeit.termijn
  rw [h]
  cases f.termijnVolwassene with
  | none => rfl
  | some n => cases f.soort <;> rfl

/-- **Voor een jeugdige verjaart een licht misdrijf net zo snel als een overtreding.** Beide na drie jaar. -/
theorem jeugd_misdrijfAlsOvertreding :
    ({ artikel := sr!"300", maxima := (gevangenisOfBoete (jaar 3) .vierde).maxima .misdrijf, jeugdigeDader := some 15 } :
      Verjaringsfeit).termijn = some 3 ∧
    ({ artikel := sr!"424", soort := .overtreding, maxima := (alleenBoete .eerste).maxima .overtreding
       jeugdigeDader := some 15 } : Verjaringsfeit).termijn = some 3 := by decide

/-! ## Art. 71–73: begin, stuiting en schorsing -/

/-- Wat het begin van de termijn kan uitstellen (art. 71). -/
structure Verjaringsbegin where
  gepleegdOp : Dag
  /-- 1°: een milieumisdrijf (art. 173 lid 1 of 173b) kwam ter kennis van een opsporingsambtenaar. -/
  bekendBijOpsporing : Option Dag := none
  /-- 2°: gebruik gemaakt van het vervalste voorwerp. -/
  gebruikVervalsing : Option Dag := none
  /-- 3°: het minderjarige slachtoffer werd achttien. -/
  slachtofferAchttien : Option Dag := none
  /-- 3°: het feit is genitale verminking, mishandeling van een minderjarige, of gedwongen abortus of sterilisatie. -/
  lichamelijkGenoemd : Bool := false
  /-- 4°: bevrijding of dood van het slachtoffer. -/
  bevrijdingOfDood : Option Dag := none
  /-- 5°: de registers van de burgerlijke stand gingen naar de centrale bewaarplaats. -/
  registersOvergebracht : Option Dag := none
  deriving DecidableEq, Repr

/-- De dag waarna de termijn begint te lopen. Onder 3° staat sinds 1 januari 2027 ook art. 285ba lid 1 (Stb. 2026, 294, art. I onder A). -/
@[artikel "71"]
def Verjaringsbegin.peildag (b : Verjaringsbegin) (f : Verjaringsfeit) : Dag :=
  let a := f.artikel
  let bij (o : Option Dag) := o.getD b.gepleegdOp
  if (a == sr!"173" && f.lid == 1) || a == sr!"173b" then bij b.bekendBijOpsporing
  else if b.gebruikVervalsing.isSome then bij b.gebruikVervalsing
  else if f.minderjarigSlachtoffer &&
      (srs!"251, 284, 285c".bevat a || (a == sr!"285ba" && f.lid == 1) || (srs!"300 t/m 302".bevat a && b.lichamelijkGenoemd)) then bij b.slachtofferAchttien
  else if a == sr!"279" || (a == sr!"282" && f.lid ≤ 2) then bij b.bevrijdingOfDood
  else if srs!"465, 466, 467".bevat a then bij b.registersOvergebracht
  else b.gepleegdOp

/-- **Schuldaanranding van een zestienjarige is na zes jaar verjaard, te rekenen vanaf de daad.** Art. 240 staat in geen van beide lijsten: het
verjaart gewoon (art. 70), en de termijn wacht niet op de achttiende verjaardag (art. 71). Bij opzet (art. 241) verjaart het nooit, en bij
online benaderen (art. 251) begint de termijn pas bij achttien jaar. -/
theorem schuldaanranding_minderjarige (b : Verjaringsbegin) (hv : b.gebruikVervalsing = none) :
    let f (a : Artikelnr) (jaren : Nat) : Verjaringsfeit :=
      { artikel := a, maxima := (gevangenisOfBoete (jaar jaren) .vierde).maxima .misdrijf, minderjarigSlachtoffer := true }
    (f sr!"240" 2).termijn = some 6 ∧ b.peildag (f sr!"240" 2) = b.gepleegdOp ∧ (f sr!"241" 6).termijn = none ∧
    b.peildag (f sr!"251" 2) = b.slachtofferAchttien.getD b.gepleegdOp := by
  refine ⟨by decide, ?_, by decide, ?_⟩ <;> simp [Verjaringsbegin.peildag, hv, Opsomming.bevat, Artikelnr.le]

/-- **Wie als kind een conversiebehandeling onderging, heeft vanaf zijn achttiende zes jaar.** De verjaring wacht op die verjaardag (art. 71 onder 3°). Bij de zwaardere vorm van lid 5, met een
gewoonte of met meer personen, wacht zij niet: art. 71 noemt alleen lid 1. -/
theorem art71_conversie (b : Verjaringsbegin) (hv : b.gebruikVervalsing = none) :
    let f (l jaren : Nat) : Verjaringsfeit :=
      { artikel := sr!"285ba", lid := l, maxima := (gevangenisOfBoete (jaar jaren) .vierde).maxima .misdrijf, minderjarigSlachtoffer := true }
    (f 1 1).termijn = some 6 ∧ b.peildag (f 1 1) = b.slachtofferAchttien.getD b.gepleegdOp ∧ b.peildag (f 5 2) = b.gepleegdOp := by
  refine ⟨by decide, ?_, ?_⟩ <;> simp [Verjaringsbegin.peildag, hv, Opsomming.bevat, Artikelnr.le]

/-- Een verjaringstermijn van zoveel jaar die begint op de dag na `na`: de laatste dag waarop vervolging nog kan. -/
def laatsteDag (na : Dag) (jaren : Nat) : Dag := jarenLater na jaren

/-- Art. 72 lid 2: hoe lang het recht tot vervolging na stuiting hoogstens blijft bestaan, in jaren: tien jaar bij
overtredingen, tweemaal de termijn bij misdrijven. -/
@[artikel "72" 2]
def art72_uiterste (soort : Feitsoort) (termijn : Nat) : Nat :=
  match soort with
  | .overtreding => 10
  | .misdrijf => 2 * termijn

/-- Art. 70–73: de laatste dag waarop vervolging nog kan; `none` als het feit niet verjaart. Elke daad van vervolging binnen
een lopende termijn begint een nieuwe (`stuitingen`, op volgorde), tot aan de uiterste grens. Schorsing wegens een
prejudicieel geschil (art. 73) schuift alles op met `geschorst` dagen. -/
@[artikel "71", artikel "72" 1, artikel "72" 2, artikel "73"]
def Verjaringsbegin.uiterlijk (b : Verjaringsbegin) (f : Verjaringsfeit) (stuitingen : List Dag := []) (geschorst : Nat := 0) :
    Option Dag :=
  f.termijn.map fun n =>
    let begin_ := b.peildag f
    let eind := stuitingen.foldl (fun e s => if s ≤ e then max e (laatsteDag s n) else e) (laatsteDag begin_ n)
    min eind (laatsteDag begin_ (art72_uiterste f.soort n)) + geschorst

/-- Is de vervolging op deze dag verjaard? -/
@[artikel "70"]
def verjaard (b : Verjaringsbegin) (f : Verjaringsfeit) (op : Dag) (stuitingen : List Dag := []) (geschorst : Nat := 0) :
    Bool :=
  (b.uiterlijk f stuitingen geschorst).any fun e => decide (e < op)

/-- Een diefstal (vier jaar) van 9 februari 2012 is op de peildatum nog net vervolgbaar en een dag later niet meer. -/
def voorbeeldDiefstal : Verjaringsfeit :=
  { artikel := sr!"310", maxima := (gevangenisOfBoete (jaar 4) .vierde).maxima .misdrijf }

set_option maxRecDepth 8000 in
example : verjaard { gepleegdOp := Datum.nr ⟨2012, 2, 9⟩ } voorbeeldDiefstal (Datum.nr ⟨2024, 2, 9⟩) = false ∧
    verjaard { gepleegdOp := Datum.nr ⟨2012, 2, 9⟩ } voorbeeldDiefstal (Datum.nr ⟨2024, 2, 10⟩) = true ∧
    verjaard { gepleegdOp := Datum.nr ⟨2012, 2, 9⟩ } voorbeeldDiefstal (Datum.nr ⟨2024, 2, 10⟩) [Datum.nr ⟨2020, 1, 1⟩] =
      false := by decide

/-- Wat niet verjaart, verjaart ook na eeuwen niet. -/
theorem verjaard_nooit (b : Verjaringsbegin) (f : Verjaringsfeit) (h : f.termijn = none) (op : Dag) (s : List Dag) (g : Nat) :
    verjaard b f op s g = false := by simp [verjaard, Verjaringsbegin.uiterlijk, h]

/-- Art. 69 en 77: andere gronden waarop het recht tot vervolging vervalt. Bij overdracht aan een andere staat herleeft het
als die staat ervan terugkomt, niet vervolgt of de vervolging staakt. -/
@[artikel "69", artikel "77" 1, artikel "77" 2]
inductive Vervalgrond where
  | doodVerdachte
  | overdracht (teruggekomenOfGestaakt : Bool)
  /-- Art. 74 lid 1: aan de voorwaarden van de transactie is voldaan; `beklag`: een belanghebbende klaagde over het uitblijven van
  vervolging (art. 74b lid 1 met art. 12k Wetboek van Strafvordering). -/
  | transactieVoldaan (beklag : Option WetboekVanStrafvordering.Beklag)
  deriving DecidableEq, Repr

/-- Beveelt het gerechtshof vervolging op dit beklag? -/
def bevelTotVervolging (beklag : Option WetboekVanStrafvordering.Beklag) : Bool := beklag.any (·.uitkomst == .bevelVervolging)

/-- Is het recht tot vervolging vervallen? -/
@[artikel "69", artikel "74" 1, artikel "74b" 1, artikel "77" 1, artikel "77" 2]
def Vervalgrond.vervallen : Vervalgrond → Bool
  | .doodVerdachte => true
  | .overdracht terug => !terug
  | .transactieVoldaan beklag => !bevelTotVervolging beklag

/-- **Een te laat beklag doet het recht tot vervolging niet herleven.** -/
theorem Vervalgrond.beklagTeLaat (b : WetboekVanStrafvordering.Beklag) (h : b.ontvankelijk = false) :
    (Vervalgrond.transactieVoldaan (some b)).vervallen = true := by
  have hu : b.uitkomst ≠ .bevelVervolging := by
    unfold WetboekVanStrafvordering.Beklag.uitkomst
    simp only [h, Bool.not_false, ite_true]
    split <;> simp
  simp [Vervalgrond.vervallen, bevelTotVervolging, hu]

/-! ## Art. 74–74b: transactie -/

/-- Art. 74 lid 2: de voorwaarden die de officier van justitie kan stellen. -/
@[artikel "74" 2]
inductive Transactievoorwaarde where
  /-- a -/ | geldsom (euro : Nat)
  /-- b -/ | afstandVoorwerpen
  /-- c -/ | uitleveringOfWaarde
  /-- d -/ | ontnemingVoordeel
  /-- e -/ | schadevergoeding
  /-- f: onbetaalde arbeid of een leerproject, in uren; `maandenTotVoltooiing` na de instemming (lid 5). -/
  | arbeidOfLeerproject (uren maandenTotVoltooiing : Nat)
  deriving DecidableEq, Repr

/-- Art. 74 lid 2 en 5: blijft de voorwaarde binnen de grenzen? Arbeid hoogstens 120 uren, binnen negen maanden, en niet als
art. 22b een taakstraf uitsluit. -/
@[artikel "74" 2, artikel "74" 5]
def Transactievoorwaarde.toegestaan (maximumGeldboete : Nat) (taakstrafToegestaan : Bool) : Transactievoorwaarde → Bool
  | .geldsom e => art74_lid2_a_geldsomToegestaan e maximumGeldboete
  | .arbeidOfLeerproject u m => decide (u ≤ 120) && decide (m ≤ 9) && taakstrafToegestaan
  | _ => true

/-- Art. 74 lid 1: is een transactie mogelijk? Bij elke overtreding, en bij een misdrijf waarop niet meer dan zes jaar
staat. -/
@[artikel "74" 1]
def Strafbedreiging.transactieMogelijk (s : Strafbedreiging) (soort : Feitsoort) : Bool :=
  soort == .overtreding || s.gevangenisstraf.all fun g => decide (g.maximum ≤ jaar 6)

/-- Art. 74 lid 4: de minister voert de voorwaarden uit. Uiterlijk op deze dag heeft het openbaar ministerie ze aan hem verstrekt (art. 6:1:1
Wetboek van Strafvordering). -/
@[artikel "74" 4]
def art74_lid4_verstrekkenTot (uitvoerbaarSinds : Dag) : Dag := WetboekVanStrafvordering.art6_1_1_verstrekkenTot uitvoerbaarSinds

/-- `Strafbedreiging.transactieMogelijk` en `art74_lid1_mogelijk` komen overeen, voor hele jaren. -/
theorem transactie_gelijk (n : Nat) (c : Boetecategorie) :
    (gevangenisOfBoete (jaar n) c).transactieMogelijk .misdrijf = art74_lid1_mogelijk .misdrijf n := by
  have h : (jaar n ≤ jaar 6) ↔ n ≤ 6 := by simp only [jaar, maand]; omega
  simp [Strafbedreiging.transactieMogelijk, gevangenisOfBoete, art74_lid1_mogelijk, Gevangenisstraf.maximum, h]

/-- Art. 74 lid 3: bij een misdrijf krijgt de belanghebbende die bekend is, onverwijld bericht. -/
@[artikel "74" 3]
def art74_lid3_bericht (soort : Feitsoort) (belanghebbendeBekend : Bool) : Bool := soort == .misdrijf && belanghebbendeBekend

/-- Art. 74 lid 5: hoe de identiteit bij de arbeid of het leerproject wordt vastgesteld. Alleen de eerste volzin van art. 27a lid 1 Wetboek van
Strafvordering geldt, dus nooit met nieuwe foto's en vingerafdrukken; verwerkte vingerafdrukken mogen wel worden vergeleken (lid 2). -/
@[artikel "74" 5]
def art74_lid5_identiteit (vingerafdrukkenVerwerkt : Bool) : List WetboekVanStrafvordering.Identiteitshandeling :=
  WetboekVanStrafvordering.art27a_lid1_vaststellen false ++ WetboekVanStrafvordering.art27a_lid2_verifieren vingerafdrukkenVerwerkt

/-- Art. 74 lid 6: regels bij algemene maatregel van bestuur over de betaling zijn verplicht en regelen plaats en wijze,
termijn en verantwoording; over andere voorwaarden zijn regels facultatief. -/
@[artikel "74" 6]
def art74_lid6_regelsVerplicht : Transactievoorwaarde → Bool
  | .geldsom _ => true
  | _ => false

/-- Art. 74a: de officier van justitie moet een transactie aanbieden als op het feit alleen geldboete staat en de verdachte
aanbiedt op tijd het maximum te betalen en aan de andere voorwaarden te voldoen. -/
@[artikel "74a"]
def art74a_recht (s : Strafbedreiging) (biedtMaximumOpTijd biedtOverigeVoorwaarden : Bool) : Bool :=
  s.gevangenisstraf.isNone && s.hechtenis.isNone && s.geldboete != .geen && biedtMaximumOpTijd && biedtOverigeVoorwaarden

/-- Wie het maximum aanbiedt voor een overtreding met alleen geldboete, kan de strafzaak zelf voorkomen. Bij hechtenis kan
dat niet. -/
example : art74a_recht (alleenBoete .tweede) true true = true ∧
    art74a_recht (hechtenisOfBoete (.dagen 6) .tweede) true true = false := by decide

/-- Art. 74b lid 2: na een bevel tot vervolging krijgt de betaler geld terug dat hij betaalde op grond van a, c en d. -/
@[artikel "74b" 2]
def Transactievoorwaarde.terugbetaald : Transactievoorwaarde → Bool
  | .geldsom _ | .uitleveringOfWaarde | .ontnemingVoordeel => true
  | _ => false

/-- Art. 74b lid 3: bij veroordeling houdt de rechter rekening met wat is afgestaan of uitgeleverd, vergoed of gewerkt. -/
@[artikel "74b" 3]
def Transactievoorwaarde.rechterHoudtRekening : Transactievoorwaarde → Bool
  | .afstandVoorwerpen | .uitleveringOfWaarde | .schadevergoeding | .arbeidOfLeerproject .. => true
  | _ => false

/-- Elke voorwaarde wordt terugbetaald of meegewogen; geen valt buiten beide leden. -/
theorem Transactievoorwaarde.gecompenseerd (v : Transactievoorwaarde) :
    (v.terugbetaald || v.rechterHoudtRekening) = true := by cases v <;> rfl

/-- Art. 74b lid 4: eindigt de zaak zonder straf of maatregel, dan kan de rechter een vergoeding geven voor het gewerkte. Het verzoek moet binnen
drie maanden na het einde van de zaak komen (art. 533 lid 3 Wetboek van Strafvordering). -/
@[artikel "74b" 4]
def art74b_lid4_vergoedingMogelijk (arbeidVerricht strafOfMaatregel : Bool) (einde : Dag) (verzoek : Option Dag) : Bool :=
  arbeidVerricht && !strafOfMaatregel && verzoek.any fun v => decide (v ≤ WetboekVanStrafvordering.art533_verzoekTot einde)


end Wetgeving.WetboekVanStrafrecht
