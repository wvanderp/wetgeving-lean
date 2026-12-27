import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Gerechten
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Wet op de rechterlijke organisatie, art. 6, 47–56 en 63–71: de kamers en hun samenstelling

Bron: BWBR0001830, toestand van 1 juli 2025.
<https://wetten.overheid.nl/BWBR0001830/2025-07-01>

De kamers van de Hoge Raad staan in `H02/HogeRaad.lean`.
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open Wetgeving.WetOpDeRechterlijkeIndeling (Rechtbank Gerechtshof)

/-- Hoeveel leden een kamer heeft. -/
@[artikel "6" 2]
structure Samenstelling where
  /-- Rechterlijke ambtenaren met rechtspraak belast. -/
  rechters : Nat
  /-- Leden die geen rechterlijk ambtenaar zijn: deskundige of militaire leden. -/
  anderen : Nat := 0
  deriving DecidableEq, Repr

def Samenstelling.totaal (s : Samenstelling) : Nat := s.rechters + s.anderen

/-- Art. 6 lid 2: "Tenzij in deze wet anders is bepaald, bestaan de meervoudige kamers uit drie rechterlijke ambtenaren met rechtspraak
belast". -/
@[artikel "6" 2]
def meervoudig : Samenstelling := ⟨3, 0⟩

def enkelvoudig : Samenstelling := ⟨1, 0⟩

/-- De gerechten die over de feiten oordelen en kamers van afdeling 3 en 4 hebben; de Hoge Raad hoort daar niet bij (art. 3 en 6 lid 4). -/
@[artikel "3", artikel "6" 4]
inductive Feitengerecht where
  | rechtbank | gerechtshof
  deriving DecidableEq, Repr

def Feitengerecht.gerecht : Feitengerecht → Gerecht
  | .rechtbank => .rechtbank
  | .gerechtshof => .gerechtshof

/-- De kamers die het bestuur van een rechtbank of gerechtshof vormt. Bij `Bool` betekent `true` de meervoudige kamer. -/
@[artikel "6" 1, artikel "47" 1, artikel "48" 1, artikel "49", artikel "50" 1, artikel "51" 1, artikel "52" 1, artikel "53" 1,
  artikel "54" 1, artikel "55" 1, artikel "55a" 1, artikel "56", artikel "63" 1, artikel "64", artikel "65", artikel "66" 1,
  artikel "66" 3, artikel "67" 1, artikel "68" 1, artikel "69" 1, artikel "70" 1, artikel "71"]
inductive Kamer where
  /-- Art. 6 lid 1: zonder bijzondere naam. -/
  | gewoon (bij : Feitengerecht) (meervoudig : Bool)
  /-- Art. 47: kantonzaken. -/
  | kanton
  /-- Art. 48: pachtzaken (art. 1019j Wetboek van Burgerlijke Rechtsvordering). -/
  | pacht
  /-- Art. 49: militaire kantonzaken. -/
  | militairKanton
  /-- Art. 50 en 63: onverwijlde spoed. -/
  | voorzieningen (bij : Feitengerecht)
  /-- Art. 51: strafzaken in eerste aanleg die geen kantonzaken zijn. -/
  | politierechter
  /-- Art. 52 en 64. -/
  | economisch (bij : Feitengerecht) (meervoudig : Bool)
  /-- Art. 53. -/
  | kinder
  /-- Art. 54: Wet ambtenaren defensie. -/
  | militaireAmbtenaren (meervoudig : Bool)
  /-- Art. 55: Wet militaire strafrechtspraak. -/
  | militair (meervoudig : Bool)
  /-- Art. 55a. -/
  | kwekersrecht (meervoudig : Bool)
  /-- Art. 56 en 65. -/
  | douane (bij : Feitengerecht) (meervoudig : Bool)
  /-- Art. 66 lid 1. -/
  | ondernemingskamer
  /-- Art. 66 lid 3: over het gerechtshof Amsterdam zelf als onderneming. -/
  | ondernemingszakenDenHaag
  /-- Art. 67: tenuitvoerlegging van straffen en maatregelen. `aangevuld`: met de twee deskundige leden. -/
  | tenuitvoerlegging (aangevuld : Bool)
  /-- Art. 68. -/
  | militairHof
  /-- Art. 69. -/
  | pachtHof
  /-- Art. 70. -/
  | kwekersrechtHof
  /-- Art. 71: verkeersboetes en bestuurlijke boetes van art. 154b Gemeentewet. -/
  | verkeersboete (meervoudig : Bool)
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "1019j" voor Kamer omdat "art. 48 lid 1: welke zaken naar de pachtkamer gaan"
vereist WetboekVanBurgerlijkeRechtsvordering art "1019o" lid 1 voor Kamer omdat "art. 69 lid 1: hoger beroep in pachtzaken"
vereist WetAmbtenarenDefensie voor Kamer omdat "art. 54: de zaken op grond van die wet"
vereist WetMilitaireStrafrechtspraak art "2" voor Kamer omdat "art. 55 lid 1: de zaken van de militaire kamers"
vereist ZaaizaadEnPlantgoedwet2005 art "78" voor Kamer omdat "art. 55a en 70: het kwekersrecht"
vereist AlgemeneDouanewet art "8:2" voor Kamer omdat "art. 56: lid 2 en 3, de douanezaken"
vereist WetOpDeOndernemingsraden art "46d" voor Kamer omdat "art. 66 lid 3: onder i, het gerechtshof Amsterdam als onderneming"
vereist WetAdministratiefrechtelijkeHandhavingVerkeersvoorschriften voor Kamer omdat "art. 71: het hoger beroep over verkeersboetes"

/-- Alle kamers. -/
def Kamer.alle : List Kamer :=
  ([Feitengerecht.rechtbank, .gerechtshof].flatMap fun g =>
    [.gewoon g false, .gewoon g true, .voorzieningen g, .economisch g false, .economisch g true, .douane g false, .douane g true]) ++
  [.kanton, .pacht, .militairKanton, .politierechter, .kinder, .militaireAmbtenaren false, .militaireAmbtenaren true, .militair false,
    .militair true, .kwekersrecht false, .kwekersrecht true, .ondernemingskamer, .ondernemingszakenDenHaag,
    .tenuitvoerlegging false, .tenuitvoerlegging true, .militairHof, .pachtHof, .kwekersrechtHof, .verkeersboete false,
    .verkeersboete true]

theorem Kamer.mem_alle (k : Kamer) : k ∈ Kamer.alle := by
  cases k <;> first
    | decide
    | (rename_i a; cases a <;> decide)
    | (rename_i a b; cases a <;> cases b <;> decide)

/-- **De samenstelling van elke kamer.** Zegt de wet niets, dan heeft een meervoudige kamer drie rechters (art. 6 lid 2). -/
@[artikel "6" 2, artikel "48" 2, artikel "54" 3, artikel "55" 2, artikel "55a" 2, artikel "66" 2, artikel "66" 3, artikel "67" 3,
  artikel "68" 2, artikel "69" 2, artikel "70" 2]
def Kamer.samenstelling : Kamer → Samenstelling
  | .kanton | .militairKanton | .politierechter | .kinder | .voorzieningen _ => enkelvoudig
  | .gewoon _ m | .economisch _ m | .douane _ m | .verkeersboete m => if m then meervoudig else enkelvoudig
  | .pacht => ⟨1, 2⟩
  | .militaireAmbtenaren m | .militair m | .kwekersrecht m => if m then ⟨2, 1⟩ else enkelvoudig
  | .militairHof => ⟨2, 1⟩
  | .ondernemingskamer | .ondernemingszakenDenHaag | .pachtHof | .kwekersrechtHof => ⟨3, 2⟩
  | .tenuitvoerlegging a => if a then ⟨3, 2⟩ else meervoudig

/-- Bij welk gerecht de kamer hoort. -/
@[artikel "47" 1, artikel "63" 1]
def Kamer.gerecht : Kamer → Feitengerecht
  | .gewoon g _ | .voorzieningen g | .economisch g _ | .douane g _ => g
  | .kanton | .pacht | .militairKanton | .politierechter | .kinder | .militaireAmbtenaren _ | .militair _ | .kwekersrecht _ => .rechtbank
  | .ondernemingskamer | .ondernemingszakenDenHaag | .tenuitvoerlegging _ | .militairHof | .pachtHof | .kwekersrechtHof
  | .verkeersboete _ => .gerechtshof

/-- De enige rechtbank die zo'n kamer heeft (art. 49, 54–56); `none` als elke rechtbank haar kan vormen. -/
@[artikel "49", artikel "54" 1, artikel "55" 1, artikel "55a" 1, artikel "56"]
def Kamer.alleenRechtbank : Kamer → Option Rechtbank
  | .militairKanton | .militair _ => some .gelderland
  | .militaireAmbtenaren _ | .kwekersrecht _ => some .denHaag
  | .douane .rechtbank _ => some .noordHolland
  | _ => none

/-- Het enige gerechtshof dat zo'n kamer heeft (art. 65–71). -/
@[artikel "65", artikel "66" 1, artikel "66" 3, artikel "67" 1, artikel "68" 1, artikel "69" 1, artikel "70" 1, artikel "71"]
def Kamer.alleenHof : Kamer → Option Gerechtshof
  | .douane .gerechtshof _ | .ondernemingskamer => some .amsterdam
  | .ondernemingszakenDenHaag | .kwekersrechtHof => some .denHaag
  | .tenuitvoerlegging _ | .militairHof | .pachtHof | .verkeersboete _ => some .arnhemLeeuwarden
  | _ => none

/-- De titel van wie in de enkelvoudige kamer zit. -/
@[artikel "47" 2, artikel "49", artikel "50" 2, artikel "51" 2, artikel "52" 2, artikel "53" 2, artikel "54" 2, artikel "55" 3,
  artikel "63" 2]
def Kamer.titel : Kamer → Option String
  | .kanton => some "kantonrechter"
  | .militairKanton => some "militaire kantonrechter"
  | .voorzieningen _ => some "voorzieningenrechter"
  | .politierechter => some "politierechter"
  | .economisch .rechtbank false => some "economische politierechter"
  | .kinder => some "kinderrechter"
  | .militaireAmbtenaren false => some "militaire ambtenarenrechter"
  | .militair false => some "militaire politierechter"
  | _ => none

/-- Art. 50 lid 3: in kort geding wordt de voorzieningenrechter ter zitting aangesproken als president in kort geding. Bij het
gerechtshof (art. 63) ontbreekt zo'n regel. -/
@[artikel "50" 3]
def Kamer.aanspreektitelKortGeding (k : Kamer) : Option String :=
  if k = .voorzieningen .rechtbank then some "president in kort geding" else none

/-- Art. 50 lid 1 en 63 lid 1: wat naar de voorzieningenrechter kan: spoed, en wat de wet hem verder toebedeelt. -/
@[artikel "50" 1, artikel "63" 1]
def art50_voorzieningenrechter (onverwijldeSpoed voorzieningGevraagd bijWetToebedeeld : Bool) : Bool :=
  (onverwijldeSpoed && voorzieningGevraagd) || bijWetToebedeeld

/-- Art. 6 lid 2: de voorzitter is altijd een rechterlijk ambtenaar met rechtspraak belast, ook als er andere leden zijn. -/
@[artikel "6" 2]
def art6_lid2_voorzitter : Functionaris → Bool
  | .rechterlijk a => a.metRechtspraakBelast
  | _ => false

/-! ## Wat uit de samenstelling volgt -/

/-- **In elke kamer zit een rechter**, en elke kamer heeft een oneven aantal leden, zodat de stemmen nooit staken (art. 7). -/
theorem kamer_oneven (k : Kamer) : 1 ≤ k.samenstelling.rechters ∧ k.samenstelling.totaal % 2 = 1 :=
  (by decide : ∀ k ∈ Kamer.alle, 1 ≤ k.samenstelling.rechters ∧ k.samenstelling.totaal % 2 = 1) k k.mem_alle

/-- **Alleen in de pachtkamer van de rechtbank zijn de rechters in de minderheid.** De twee deskundige leden kunnen daar samen de
kantonrechter overstemmen. -/
theorem pacht_enigeMinderheid (k : Kamer) : k.samenstelling.rechters < k.samenstelling.anderen ↔ k = .pacht :=
  (by decide : ∀ k ∈ Kamer.alle, (k.samenstelling.rechters < k.samenstelling.anderen ↔ k = .pacht)) k k.mem_alle

/-- In hoger beroep zijn de rechters altijd in de meerderheid. -/
theorem hof_rechtersMeerderheid (k : Kamer) (h : k.gerecht = .gerechtshof) : k.samenstelling.anderen < k.samenstelling.rechters :=
  (by decide : ∀ k ∈ Kamer.alle, k.gerecht = .gerechtshof → k.samenstelling.anderen < k.samenstelling.rechters) k k.mem_alle h

/-- De kamers met leden die geen rechter zijn. -/
theorem kamersMetLeken : (Kamer.alle.filter (0 < ·.samenstelling.anderen)) =
    [.pacht, .militaireAmbtenaren true, .militair true, .kwekersrecht true, .ondernemingskamer, .ondernemingszakenDenHaag,
      .tenuitvoerlegging true, .militairHof, .pachtHof, .kwekersrechtHof] := by decide

/-! ## Naar welke kamer van het hof -/

/-- Waar het hoger beroep van een kamer van de rechtbank naartoe gaat (art. 64, 65, 68, 69 en 70). `none`: naar een gewone kamer. -/
@[artikel "64", artikel "65", artikel "68" 1, artikel "69" 1, artikel "70" 1]
def Kamer.beroepskamer (meervoudig : Bool) : Kamer → Option Kamer
  | .economisch .rechtbank _ => some (.economisch .gerechtshof meervoudig)
  | .douane .rechtbank _ => some (.douane .gerechtshof meervoudig)
  | .militair _ => some .militairHof
  | .pacht => some .pachtHof
  | .kwekersrecht _ => some .kwekersrechtHof
  | _ => none

/-- Bij douane-, militaire en kwekerszaken ligt de rechtbank in het ressort van het hof dat het beroep behandelt, zoals art. 60 lid 1 wil. -/
theorem beroepskamer_inRessort (k : Kamer) (r : Rechtbank) (g : Gerechtshof) (m : Bool) (hr : k.alleenRechtbank = some r)
    (hg : (k.beroepskamer m).bind (·.alleenHof) = some g) : r.ressort = g := by
  have h : ∀ k ∈ Kamer.alle, ∀ m, (match k.alleenRechtbank, (k.beroepskamer m).bind (·.alleenHof) with
    | some r, some g => decide (r.ressort = g)
    | _, _ => true) = true := by decide
  have := h k k.mem_alle m
  rw [hr, hg] at this
  exact of_decide_eq_true this

/-- **Pachtzaken gaan juist buiten het eigen ressort.** Elke rechtbank heeft een pachtkamer, maar alleen Arnhem-Leeuwarden heeft er een in
hoger beroep: dat geldt voor de zeven rechtbanken van de andere drie ressorten. -/
theorem pacht_buitenRessort : Kamer.pacht.alleenRechtbank = none ∧ Kamer.pachtHof.alleenHof = some .arnhemLeeuwarden ∧
    Rechtbank.limburg.ressort ≠ .arnhemLeeuwarden := by decide

/-! ## De vulling van de bijzondere kamers -/

/-- De wetten die de ondernemingskamer aanwijzen (art. 66 lid 1). -/
@[artikel "66" 1]
inductive Ondernemingszaak where
  | boek2BurgerlijkWetboek
  | pensioenwet                       -- art. 173 en 217
  | verplichteBeroepspensioenregeling -- art. 168 en 211a
  | europeseOndernemingsraden         -- art. 5
  | ondernemingsraden                 -- art. 26
  | medezeggenschapOpScholen          -- art. 36
  /-- Art. 997 en 1000 Wetboek van Burgerlijke Rechtsvordering. Art. 1000 is vervallen. -/
  | burgerlijkeRechtsvordering
  deriving DecidableEq, Repr

vereist BurgerlijkWetboek voor Ondernemingszaak omdat "art. 66 lid 1: de zaken van Boek 2"
vereist Pensioenwet art "173" voor Ondernemingszaak omdat "art. 66 lid 1: een bewindvoerder over een pensioenfonds"
vereist Pensioenwet art "217" voor Ondernemingszaak omdat "art. 66 lid 1: beroep van het verantwoordingsorgaan"
vereist WetVerplichteBeroepspensioenregeling art "168" voor Ondernemingszaak omdat "art. 66 lid 1: een bewindvoerder"
vereist WetVerplichteBeroepspensioenregeling art "211a" voor Ondernemingszaak omdat "art. 66 lid 1: beroep van het verantwoordingsorgaan"
vereist WetOpDeEuropeseOndernemingsraden art "5" voor Ondernemingszaak omdat "art. 66 lid 1: verzoeken om naleving"
vereist WetOpDeOndernemingsraden art "26" voor Ondernemingszaak omdat "art. 66 lid 1: beroep van de ondernemingsraad"
vereist WetMedezeggenschapOpScholen art "36" voor Ondernemingszaak omdat "art. 66 lid 1: beroep over een geschil"
vereist WetboekVanBurgerlijkeRechtsvordering art "997" voor Ondernemingszaak omdat "art. 66 lid 1: verzet van een schuldeiser"

/-- De taken van de kamer van art. 67. -/
@[artikel "67" 1, artikel "67" 2]
inductive Tenuitvoerleggingstaak where
  /-- Beroep van art. 6:6:15 Wetboek van Strafvordering: terbeschikkingstelling. -/
  | beroepTbs
  /-- Beroep van art. 6:6:23f: de gedragsbeïnvloedende en vrijheidsbeperkende maatregel. -/
  | beroepVrijheidsbeperking
  /-- Beroep van art. 6:6:37. `lid1`: een beslissing van dat lid 1. -/
  | beroepJeugd (lid1 : Bool)
  /-- Oordeel over een buitenlandse of over te dragen sanctie (Wet overdracht tenuitvoerlegging strafvonnissen, art. 43b, en Wet wederzijdse
  erkenning en tenuitvoerlegging, art. 2:11 lid 3 en 2:27 lid 4). -/
  | overdracht
  /-- De last van art. 37a lid 6 en 7 Wetboek van Strafrecht: medische gegevens van een weigerende verdachte. -/
  | lastMedischeGegevens
  deriving DecidableEq, Repr

vereist WetOverdrachtTenuitvoerleggingStrafvonnissen art "43b" voor Tenuitvoerleggingstaak omdat "art. 67 lid 2"
vereist WetErkenningTenuitvoerleggingSancties art "2:11" lid 3 voor Tenuitvoerleggingstaak omdat "art. 67 lid 2"
vereist WetErkenningTenuitvoerleggingSancties art "2:27" lid 4 voor Tenuitvoerleggingstaak omdat "art. 67 lid 2"

/-- Art. 67 lid 3: bij beroep over tbs en over de jeugdmaatregel van art. 6:6:37 lid 1 horen de twee deskundige leden erbij; in de andere
zaken kan de voorzitter hen toevoegen. -/
@[artikel "67" 3]
def Tenuitvoerleggingstaak.kamer (voorzitterVoegtToe : Bool) : Tenuitvoerleggingstaak → Kamer
  | .beroepTbs | .beroepJeugd true => .tenuitvoerlegging true
  | _ => .tenuitvoerlegging voorzitterVoegtToe

/-- **Over het gebruik van medische gegevens van een weigerende verdachte beslissen drie juristen**, tenzij de voorzitter deskundigen
toevoegt; over de tbs zelf altijd ook twee deskundigen. -/
example : (Tenuitvoerleggingstaak.lastMedischeGegevens.kamer false).samenstelling = ⟨3, 0⟩ ∧
    (Tenuitvoerleggingstaak.beroepTbs.kamer false).samenstelling = ⟨3, 2⟩ := by decide

/-- Art. 68 lid 3: de militaire kamer van het hof oordeelt ook over het beklag over niet-vervolgen in militaire zaken. -/
@[artikel "68" 3]
def art68_lid3_beklag (militaireZaak : Bool) : Kamer := if militaireZaak then .militairHof else .gewoon .gerechtshof true

/-- Een krijgsmachtdeel. -/
inductive Krijgsmachtdeel where
  | zeemacht | landmacht | luchtmacht | marechaussee
  deriving DecidableEq, Repr

/-- Art. 54 lid 3, 55 lid 2 en 68 lid 2: het militaire lid komt "bij voorkeur" uit het krijgsmachtdeel van de verdachte of eiser. Horen
verdachten bij verschillende delen, dan kiest de voorzitter; art. 54 kent dat geval niet. Een voorkeur, dus een ander lid maakt de
samenstelling niet ongeldig. -/
@[artikel "54" 3, artikel "55" 2, artikel "68" 2]
def voorkeurKrijgsmachtdeel (betrokkenen : List Krijgsmachtdeel) (keuzeVoorzitter : Krijgsmachtdeel) : Krijgsmachtdeel :=
  match betrokkenen.eraseDups with
  | [d] => d
  | _ => keuzeVoorzitter

/-! ## De rechtspositie van deskundige en militaire leden -/

/-- De bepalingen die de wet op leden zonder rechterlijk ambt toepast: per kamer. -/
@[artikel "48" 2, artikel "48b" 1, artikel "54" 3, artikel "55" 2, artikel "55a" 2, artikel "66" 2, artikel "67" 3, artikel "68" 2,
  artikel "69" 2, artikel "69a" 2, artikel "70" 2]
structure Lekenregime where
  /-- Geheimhouding, contactverbod en de klachtregeling van de Hoge Raad (art. 7 lid 3, 12 en 13–13g). -/
  gedragsregels : Bool := true
  /-- Tucht, schorsing en ontslag door de Hoge Raad (hoofdstuk 6A Wet rechtspositie rechterlijke ambtenaren). -/
  tucht : Bool
  /-- Nevenbetrekkingen: de wet waarvan art. 44 en 44a volgens de tekst gelden. `true`: "van deze wet", dus de Wet RO zelf. -/
  nevenbetrekkingenVanDezeWet : Bool
  deriving DecidableEq, Repr

vereist WetRechtspositieRechterlijkeAmbtenaren art "44" voor Lekenregime omdat "nevenbetrekkingen van deskundige en militaire leden"
vereist WetRechtspositieRechterlijkeAmbtenaren art "44a" voor Lekenregime omdat "het register van nevenbetrekkingen"
vereist WetRechtspositieRechterlijkeAmbtenaren art "46c" voor Lekenregime omdat "disciplinaire maatregelen, met de artikelen daarna"

@[artikel "48" 2, artikel "48b" 1, artikel "54" 3, artikel "55" 2, artikel "55a" 2, artikel "66" 2, artikel "67" 3, artikel "68" 2,
  artikel "69" 2, artikel "69a" 2, artikel "70" 2]
def Kamer.lekenregime : Kamer → Option Lekenregime
  | .pacht | .pachtHof | .ondernemingskamer | .ondernemingszakenDenHaag | .tenuitvoerlegging true =>
    some { tucht := true, nevenbetrekkingenVanDezeWet := true }
  | .militaireAmbtenaren true | .militair true | .kwekersrecht true | .militairHof | .kwekersrechtHof =>
    some { tucht := false, nevenbetrekkingenVanDezeWet := false }
  | _ => none

/-- Elke kamer met zulke leden heeft een regime, en geen andere. -/
theorem lekenregime_iff (k : Kamer) : k.lekenregime.isSome = decide (0 < k.samenstelling.anderen) :=
  (by decide : ∀ k ∈ Kamer.alle, k.lekenregime.isSome = decide (0 < k.samenstelling.anderen)) k k.mem_alle

/-- **De tuchtregels gelden precies waar de verwijzing naar de nevenbetrekkingen misgaat.** Art. 48b, 66 en 67 noemen art. 44 en 44a "van
deze wet"; art. 44 Wet RO gaat over belastingzaken en een art. 44a bestaat er niet. Bedoeld is de Wet rechtspositie rechterlijke ambtenaren,
zoals art. 54, 55, 55a, 68 en 70 wel zeggen. Voor militaire leden en het kwekersrecht ontbreken in deze wet de tuchtregels. -/
@[verkeerdeVerwijzing in "48b" lid 1, staat "44" en "44a", bedoeld WetRechtspositieRechterlijkeAmbtenaren "44" en WetRechtspositieRechterlijkeAmbtenaren "44a",
  verkeerdeVerwijzing in "66" lid 2, staat "44" en "44a", bedoeld WetRechtspositieRechterlijkeAmbtenaren "44" en WetRechtspositieRechterlijkeAmbtenaren "44a",
  verkeerdeVerwijzing in "67" lid 3, staat "44" en "44a", bedoeld WetRechtspositieRechterlijkeAmbtenaren "44" en WetRechtspositieRechterlijkeAmbtenaren "44a"]
theorem lekenregime_verkeerdeWet (k : Kamer) (r : Lekenregime) (h : k.lekenregime = some r) :
    r.nevenbetrekkingenVanDezeWet = r.tucht := by
  have a : ∀ k ∈ Kamer.alle, k.lekenregime.all (fun r => r.nevenbetrekkingenVanDezeWet == r.tucht) = true := by decide
  have := a k k.mem_alle
  rw [h] at this
  simpa using this

end Wetgeving.WetOpDeRechterlijkeOrganisatie
