import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H09.Ombudsman
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Wet Nationale ombudsman, art. 1 en 1a: over wie kun je klagen?

Bron: BWBR0003372, toestand 2022-07-01.
<https://wetten.overheid.nl/BWBR0003372/2022-07-01>
-/

namespace Wetgeving.WetNationaleOmbudsman

/-! ## Begrippen (art. 1) -/

/-- De twee functies die de Tweede Kamer aan een substituut-ombudsman geeft (art. 1 onder b en c, art. 9 lid 1). -/
@[artikel "1", artikel "9" 1]
inductive Functie where
  | kinderombudsman | veteranenombudsman
  deriving DecidableEq, Repr

/-- Wie een ambt van deze wet bekleedt. -/
@[artikel "1", artikel "2" 1, artikel "9" 1]
inductive Ambtsdrager where
  /-- Art. 1 onder a: de Nationale ombudsman. -/
  | ombudsman
  /-- Art. 9 lid 1: een substituut-ombudsman, met of zonder bijzondere functie. -/
  | substituut (functie : Option Functie)
  deriving DecidableEq, Repr

/-- Art. 1 onder b en c: kan deze persoon in de functie optreden? De Kinderombudsman is altijd een aangewezen substituut. Als Veteranenombudsman kan ook de Nationale ombudsman
zelf optreden, "voor zover hij optreedt als bedoeld in hoofdstuk IIB". -/
@[artikel "1"]
def Ambtsdrager.kanOptredenAls (a : Ambtsdrager) (f : Functie) : Bool :=
  a == .substituut (some f) || (a == .ombudsman && f == .veteranenombudsman)

/-- **Zonder aangewezen substituut is er geen Kinderombudsman, maar wel een Veteranenombudsman**: dat is dan de Nationale ombudsman zelf. -/
theorem kanOptredenAls_zonderSubstituut (f : Functie) :
    (Ambtsdrager.ombudsman.kanOptredenAls f = true ↔ f = .veteranenombudsman) ∧ (Ambtsdrager.substituut none).kanOptredenAls f = false ∧
      (Ambtsdrager.substituut (some f)).kanOptredenAls f = true ∧ (Ambtsdrager.substituut (some .kinderombudsman)).kanOptredenAls .veteranenombudsman = false := by
  cases f <;> decide

/-- Wie zich gedroeg (art. 1 onder d). -/
@[artikel "1"]
inductive Medewerker where
  | ambtenaar
  | gewezenAmbtenaar
  /-- Genoemd in dit onderdeel van art. 3 Ambtenarenwet 2017. -/
  | zonderArbeidsovereenkomst (onderdeel : Char)
  /-- Genoemd in art. 1 onder b Wet op de rechterlijke organisatie. -/
  | rechterlijk (ambt : WetOpDeRechterlijkeOrganisatie.Ambt)
  | ander
  deriving DecidableEq, Repr

vereist Ambtenarenwet2017 art "3" voor Medewerker omdat "onderdeel a, c, d, e en f: met wie de overheid geen arbeidsovereenkomst sluit"

/-- Art. 1 onder d: door de wet bij name genoemd als ambtenaar. Van art. 3 Ambtenarenwet 2017 ontbreekt onderdeel b (rechters en tuchtrechters); van de Wet op de rechterlijke
organisatie telt alleen 7°, de officieren van justitie. -/
@[artikel "1"]
def Medewerker.genoemd : Medewerker → Bool
  | .ambtenaar | .gewezenAmbtenaar => true
  | .zonderArbeidsovereenkomst c => c ∈ ['a', 'c', 'd', 'e', 'f']
  | .rechterlijk a => a.onderdeel == 7
  | .ander => false

/-- Art. 1 onder d: ambtenaar voor deze wet is ook ieder ander die werkt onder de verantwoordelijkheid van het bestuursorgaan. Dat iemand intussen weg is, maakt niet uit. -/
@[artikel "1"]
def Medewerker.isAmbtenaar (m : Medewerker) (onderVerantwoordelijkheid : Bool) : Bool := m.genoemd || onderVerantwoordelijkheid

/-- **De wet noemt de officier van justitie, maar niet zijn collega's bij het gerechtshof.** Een advocaat-generaal, een officier in opleiding en een lid van het College van
procureurs-generaal vallen alleen onder de restgroep. Een rechter werkt niet onder een bestuursorgaan en valt overal buiten. -/
theorem rechterlijk_alleenOfficier (a : WetOpDeRechterlijkeOrganisatie.Ambt) :
    ((Medewerker.rechterlijk a).genoemd = true ↔ a ∈ [.hoofdofficier, .plvHoofdofficier, .seniorOfficierA, .seniorOfficier, .officier, .substituutOfficier, .plvOfficier,
      .officierEnkelvoudigeZittingen, .plvOfficierEnkelvoudigeZittingen]) ∧ (Medewerker.rechterlijk a).isAmbtenaar true = true ∧
      (a.metRechtspraakBelast = true → (Medewerker.rechterlijk a).isAmbtenaar false = false) := by cases a <;> decide

/-- Van art. 3 Ambtenarenwet 2017 ontbreekt precies onderdeel b. Een uitzendkracht telt mee zolang het bestuursorgaan verantwoordelijk is. -/
theorem genoemd_zonderRechters : ['a', 'b', 'c', 'd', 'e', 'f'].filter (fun c => !(Medewerker.zonderArbeidsovereenkomst c).genoemd) = ['b'] ∧
    Medewerker.gewezenAmbtenaar.isAmbtenaar false = true ∧ Medewerker.ander.isAmbtenaar true = true ∧ Medewerker.ander.isAmbtenaar false = false := by decide

/-! ## Welke bestuursorganen (art. 1a) -/

/-- De decentrale overheden van art. 1a lid 1 onder b en d. -/
@[artikel "1", artikel "1a" 1]
inductive Decentraal where
  | provincie | gemeente | waterschap
  /-- Art. 1 onder e: Bonaire, Sint Eustatius of Saba. -/
  | openbaarLichaam
  /-- Een gemeenschappelijke regeling, met het hoofdstuk van de Wgr waaronder zij valt. -/
  | gemeenschappelijkeRegeling (h : WetGemeenschappelijkeRegelingen.Hoofdstuk)
  deriving DecidableEq, Repr

/-- Van wie de gedraging is. -/
@[artikel "1a" 1, artikel "1a" 3]
inductive Orgaan where
  | minister
  | decentraal (d : Decentraal)
  /-- Het College voor de rechten van de mens; `bureau`: een ambtenaar van zijn bureau. -/
  | collegeRechtenMens (bureau : Bool)
  /-- Een ander bestuursorgaan, ook een met een zetel in Caribisch Nederland. -/
  | ander
  | geenBestuursorgaan
  deriving DecidableEq, Repr

vereist WetCollegeVoorDeRechtenVanDeMens art "1" voor Orgaan omdat "art. 1a lid 3: het College"
vereist WetCollegeVoorDeRechtenVanDeMens art "18" voor Orgaan omdat "art. 1a lid 3: het bureau van het College"

/-- Een gedraging waarover iemand wil klagen (art. 1a lid 1). -/
@[artikel "1a" 1]
structure Gedraging where
  orgaan : Orgaan
  /-- Onder b: wie volgens de Provinciewet, Gemeentewet, Waterschapswet, WolBES of Wgr de verzoekschriften behandelt. `decentraal` is een eigen voorziening. -/
  instantie : Awb.Ombudsman := .nationaal
  /-- Onder c: het gaat om een taak met betrekking tot de politie, opgedragen bij of krachtens wettelijk voorschrift. -/
  politietaak : Bool := false
  /-- Onder d: een buitengewoon opsporingsambtenaar die voor het orgaan werkt. -/
  doorBoa : Bool := false
  /-- Onder e: uitgezonderd bij algemene maatregel van bestuur. -/
  uitgezonderd : Bool := false
  deriving DecidableEq, Repr

vereist Gemeentewet art "81p" voor Gedraging omdat "art. 1a lid 1 onder b: de gemeentelijke ombudsman"
vereist Provinciewet art "79q" voor Gedraging omdat "art. 1a lid 1 onder b: de provinciale ombudsman"
vereist Waterschapswet art "51b" voor Gedraging omdat "art. 1a lid 1 onder b: de ombudsman van het waterschap"
vereist WetOpenbareLichamenBES art "107" voor Gedraging omdat "art. 1a lid 1 onder b: de eigen ombudsman in Caribisch Nederland"

def Orgaan.isDecentraal : Orgaan → Bool
  | .decentraal _ => true
  | _ => false

/-- Art. 1a lid 1 en 3: onder welke letters de gedraging valt. -/
@[artikel "1a" 1, artikel "1a" 3]
def Gedraging.onderdelen (g : Gedraging) : List Char :=
  [('a', g.orgaan == .minister),
   ('b', g.orgaan.isDecentraal && g.instantie == .nationaal),
   ('c', g.politietaak && g.orgaan != .geenBestuursorgaan && g.orgaan != .collegeRechtenMens false),
   ('d', g.orgaan.isDecentraal && g.doorBoa),
   ('e', (g.orgaan == .ander || g.orgaan == .collegeRechtenMens true) && !g.uitgezonderd)].filterMap fun p => if p.2 then some p.1 else none

/-- Art. 1a lid 1 en 3: is de wet van toepassing? Eén letter is genoeg. -/
@[artikel "1a" 1, artikel "1a" 3]
def Gedraging.onderDeWet (g : Gedraging) : Bool := !g.onderdelen.isEmpty

/-- **Klagen over een minister kan altijd bij de Nationale ombudsman.** Een algemene maatregel van bestuur kan alleen "andere" bestuursorganen uitzonderen. -/
theorem minister_altijd (g : Gedraging) (h : g.orgaan = .minister) : g.onderDeWet = true := by
  simp [Gedraging.onderDeWet, Gedraging.onderdelen, h]

/-- **Ook in een gemeente met een eigen ombudsman blijft de Nationale ombudsman bevoegd over de boa's en de politietaak van de burgemeester.** Onderdeel c en d kennen de uitzondering
van onderdeel b niet. Voor de rest van het gemeentebestuur telt alleen de eigen voorziening. -/
theorem eigenOmbudsman_nietVoorBoa (d : Decentraal) (politie boa : Bool) :
    ({ orgaan := .decentraal d, instantie := .decentraal, politietaak := politie, doorBoa := boa } : Gedraging).onderDeWet = (politie || boa) ∧
      ({ orgaan := .decentraal d, politietaak := politie, doorBoa := boa } : Gedraging).onderDeWet = true := by
  cases politie <;> cases boa <;> simp [Gedraging.onderDeWet, Gedraging.onderdelen, Orgaan.isDecentraal]

/-- **Een uitzondering bij amvb raakt een politietaak niet**: onderdeel c staat op zichzelf. -/
theorem uitgezonderd_behalvePolitie (p : Bool) (i : Awb.Ombudsman) (b : Bool) :
    ({ orgaan := .ander, uitgezonderd := true, politietaak := p, instantie := i, doorBoa := b } : Gedraging).onderDeWet = p ∧
      ({ orgaan := .ander, politietaak := p, instantie := i, doorBoa := b } : Gedraging).onderDeWet = true := by
  cases p <;> cases i <;> cases b <;> decide

/-- **Over het College voor de rechten van de mens zelf kun je niet klagen, over de mensen van zijn bureau wel** (lid 3). -/
theorem college_alleenBureau (b : Bool) : ({ orgaan := .collegeRechtenMens b } : Gedraging).onderDeWet = b ∧
    ({ orgaan := .collegeRechtenMens b, politietaak := true } : Gedraging).onderDeWet = b := by cases b <;> decide

/-- Een bedrijf of vereniging valt er nooit onder, wat er ook gebeurde. -/
theorem geenBestuursorgaan_nooit (g : Gedraging) (h : g.orgaan = .geenBestuursorgaan) : g.onderDeWet = false := by
  simp [Gedraging.onderDeWet, Gedraging.onderdelen, h, Orgaan.isDecentraal]

/-- Art. 1a lid 2: wat een ambtenaar in de uitoefening van zijn functie doet, geldt als een gedraging van het bestuursorgaan dat voor hem verantwoordelijk is. `none`: het is zijn eigen
gedraging. -/
@[artikel "1a" 2]
def toegerekendAan {O : Type} (verantwoordelijk : O) (m : Medewerker) (onderVerantwoordelijkheid inFunctie : Bool) : Option O :=
  if m.isAmbtenaar onderVerantwoordelijkheid && inFunctie then some verantwoordelijk else none

/-- **Over wat een ambtenaar in zijn vrije tijd doet, gaat de ombudsman niet.** Een ingehuurde kracht aan het loket telt wel. -/
theorem toegerekend_alleenInFunctie {O : Type} (o : O) (m : Medewerker) (v : Bool) : toegerekendAan o m v false = none ∧ toegerekendAan o .ander true true = some o ∧
    toegerekendAan o .ambtenaar v true = some o := by cases v <;> simp [toegerekendAan, Medewerker.isAmbtenaar, Medewerker.genoemd]

/-- Waar in de Wet gemeenschappelijke regelingen de eigen voorziening van een regeling staat: artikel, lid en onderdeel (art. 1a lid 1 onder b en 1b lid 1). -/
@[artikel "1a" 1, artikel "1b" 1]
def wgrVindplaats : WetGemeenschappelijkeRegelingen.Hoofdstuk → String × Option Nat × Option Char
  | .gemeenten => ("10", some 4, none)
  | .provincies => ("41", some 1, some 'a')
  | .waterschappen => ("50a", some 1, some 'a')
  | .gemeentenProvincies => ("52", some 1, some 'a')
  | .gemeentenWaterschappen => ("62", none, some 'a')
  | .alleDrie => ("74", some 1, some 'a')
  | .provinciesWaterschappen => ("84", some 1, some 'a')
  | .caribisch => ("126", none, some 'b')

/-- De opsomming noemt voor elk hoofdstuk van de Wgr een eigen plaats, in de volgorde van die wet. Er ontbreekt er geen. -/
theorem wgrVindplaats_volledig : (WetGemeenschappelijkeRegelingen.Hoofdstuk.europees ++ [WetGemeenschappelijkeRegelingen.Hoofdstuk.caribisch]).map (fun h => (wgrVindplaats h).1) =
    ["10", "41", "50a", "52", "62", "74", "84", "126"] ∧ ∀ h, h ∈ WetGemeenschappelijkeRegelingen.Hoofdstuk.europees ++ [WetGemeenschappelijkeRegelingen.Hoofdstuk.caribisch] :=
  ⟨by decide, fun h => by cases h <;> decide⟩

end Wetgeving.WetNationaleOmbudsman
