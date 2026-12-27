import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Basis.Kalender

/-!
# Grondwet, hoofdstuk 4 (art. 73–80): Raad van State, Rekenkamer, ombudsman en adviescolleges

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De regels over benoeming, schorsing en ontslag van art. 74, 77 en 78a lijken sterk op die van art. 117 en 118 over de
rechterlijke macht. Zij staan hier samen, zodat ze te vergelijken zijn.
-/

namespace Wetgeving.Grondwet

/-! ## Benoeming, schorsing en ontslag: art. 74, 77, 78a, 117 en 118 -/

/-- De ambten waarvan de Grondwet de onafhankelijkheid beschermt. -/
@[artikel "74", artikel "77", artikel "78a", artikel "117", artikel "118"]
inductive OnafhankelijkAmbt where
  | lidRaadVanState
  | lidAlgemeneRekenkamer
  | nationaleOmbudsman
  | substituutOmbudsman
  /-- Lid van de rechterlijke macht met rechtspraak belast, buiten de Hoge Raad. -/
  | rechter
  | lidHogeRaad
  | procureurGeneraalHogeRaad
  deriving DecidableEq, Repr

/-- Wie over een benoeming of ontslag beslist. -/
@[artikel "74", artikel "77", artikel "78a", artikel "117"]
inductive Beslisser where
  /-- Koninklijk besluit. -/
  | regering
  | tweedeKamer
  | raadVanState
  | hogeRaad
  /-- Een bij de wet aangewezen gerecht dat tot de rechterlijke macht behoort (art. 117 lid 3). -/
  | aangewezenGerecht
  deriving DecidableEq, Repr

/-- Art. 74 lid 2, 77 lid 1, 78a lid 2 en 117 lid 1: wie benoemt. -/
@[artikel "74" 2, artikel "77" 1, artikel "78a" 2, artikel "117" 1]
def benoemer : OnafhankelijkAmbt → Beslisser
  | .nationaleOmbudsman | .substituutOmbudsman => .tweedeKamer
  | _ => .regering

/-- Art. 74 lid 2, 77 lid 1 en 117 lid 1: "voor het leven benoemd". Ombudsmannen krijgen "een bij de wet te bepalen termijn"
(art. 78a lid 2). -/
@[artikel "74" 2, artikel "77" 1, artikel "78a" 2, artikel "117" 1]
def voorHetLeven : OnafhankelijkAmbt → Bool
  | .nationaleOmbudsman | .substituutOmbudsman => false
  | _ => true

/-- Art. 77 lid 1 en 118 lid 1: benoeming "uit een voordracht van drie personen, opgemaakt door de Tweede Kamer". Het getal is
het aantal namen; `none`: geen voordracht door de Kamer. -/
@[artikel "77" 1, artikel "118" 1]
def voordrachtTweedeKamer : OnafhankelijkAmbt → Option Nat
  | .lidAlgemeneRekenkamer | .lidHogeRaad => some 3
  | _ => none

vereist Comptabiliteitswet2016 art "7.1" voor voordrachtTweedeKamer omdat "samenstelling van de Algemene Rekenkamer"
vereist WetRechtspositieRechterlijkeAmbtenaren art "5a" voor voordrachtTweedeKamer omdat "voordracht voor de Hoge Raad"

/-- Art. 77 lid 1 en 118 lid 1: is de benoeming geldig? `voordracht` zijn de voorgedragen personen, als nummers. -/
@[artikel "77" 1, artikel "118" 1]
def benoemingGeldig (ambt : OnafhankelijkAmbt) (door : Beslisser) (persoon : Nat) (voordracht : List Nat) : Bool :=
  door == benoemer ambt &&
    match voordrachtTweedeKamer ambt with
    | none => true
    | some n => voordracht.length == n && voordracht.contains persoon

/-- De regering kiest uit de drie, en kan voor de Hoge Raad en de Rekenkamer niemand anders benoemen. -/
theorem benoeming_uitVoordracht (persoon : Nat) (voordracht : List Nat) (h : persoon ∉ voordracht) :
    benoemingGeldig .lidHogeRaad .regering persoon voordracht = false ∧
      benoemingGeldig .lidAlgemeneRekenkamer .regering persoon voordracht = false := by
  constructor <;> simp [benoemingGeldig, voordrachtTweedeKamer, h]

/-- De gronden voor ontslag. -/
@[artikel "74", artikel "77", artikel "78a", artikel "117"]
inductive Ontslaggrond where
  | eigenVerzoek
  /-- "het bereiken van een bij de wet te bepalen leeftijd" -/
  | leeftijd
  /-- "In de gevallen bij de wet aangewezen": schorsing of ontslag tegen de wil. -/
  | gevalBijDeWet
  | andere
  deriving DecidableEq, Repr

/-- Art. 74 lid 3 en 4, 77 lid 2 en 3, 78a lid 2 en 117 lid 2 en 3: wie op deze grond mag ontslaan. De leden 3, 2 en 2 zeggen
niet wie op verzoek of wegens leeftijd ontslaat. Interpretatiekeuze: wie benoemt. -/
@[artikel "74" 3, artikel "74" 4, artikel "77" 2, artikel "77" 3, artikel "78a" 2, artikel "117" 2, artikel "117" 3]
def ontslagDoor (ambt : OnafhankelijkAmbt) : Ontslaggrond → Option Beslisser
  | .eigenVerzoek | .leeftijd => some (benoemer ambt)
  | .gevalBijDeWet => some <| match ambt with
    | .lidRaadVanState => .raadVanState
    | .lidAlgemeneRekenkamer => .hogeRaad
    | .nationaleOmbudsman | .substituutOmbudsman => .tweedeKamer
    | .rechter | .lidHogeRaad | .procureurGeneraalHogeRaad => .aangewezenGerecht
  | .andere => none

vereist WetOpDeRaadVanState art "3" voor ontslagDoor omdat "leeftijd en gronden voor leden van de Raad van State"
vereist Comptabiliteitswet2016 art "7.5" voor ontslagDoor omdat "ontslag en schorsing van leden van de Rekenkamer"
vereist WetNationaleOmbudsman art "3" voor ontslagDoor omdat "ontslag van de ombudsman"
vereist WetRechtspositieRechterlijkeAmbtenaren art "46l" voor ontslagDoor omdat "ontslag van rechters door de Hoge Raad"

/-- De regering kan geen van deze ambtsdragers tegen zijn wil ontslaan. Alleen op eigen verzoek of bij het bereiken van de
leeftijdsgrens komt het besluit van haar. -/
theorem ontslag_nietDoorRegering (a : OnafhankelijkAmbt) (g : Ontslaggrond) (h : ontslagDoor a g = some .regering) :
    g = .eigenVerzoek ∨ g = .leeftijd := by
  cases a <;> cases g <;> simp_all [ontslagDoor]

/-- Alleen bij de ombudsmannen ligt gedwongen ontslag bij hetzelfde politieke orgaan dat hen benoemt. -/
theorem ontslag_doorBenoemer (a : OnafhankelijkAmbt) :
    ontslagDoor a .gevalBijDeWet = some (benoemer a) ↔ a = .nationaleOmbudsman ∨ a = .substituutOmbudsman := by
  cases a <;> decide

/-- Art. 74 lid 5, 77 lid 4, 78a lid 2 en 117 lid 4: de wet regelt overigens de rechtspositie. -/
@[artikel "74" 5, artikel "77" 4, artikel "78a" 2, artikel "117" 4]
def rechtspositie : Opdracht := ⟨.regelen, true⟩

/-- De leeftijdsgrens zelf en de gevallen van gedwongen ontslag worden "bij de wet" bepaald, zonder delegatie. -/
@[artikel "74" 3, artikel "74" 4, artikel "77" 2, artikel "77" 3, artikel "78a" 2, artikel "117" 2, artikel "117" 3]
def ontslaggevallen : Opdracht := ⟨.wetZelf, true⟩

/-! ## Art. 73–75: de Raad van State -/

/-- Waarover de Raad van State kan worden gehoord. -/
@[artikel "73" 1]
inductive Adviesonderwerp where
  | voorstelVanWet | algemeneMaatregelVanBestuur | goedkeuringVerdrag
  /-- Bijvoorbeeld een ministeriële regeling. -/
  | andereRegeling
  deriving DecidableEq, Repr

/-- Art. 73 lid 1: de Raad of een afdeling wordt gehoord. "In bij de wet te bepalen gevallen kan het horen achterwege
blijven." -/
@[artikel "73" 1]
def art73_lid1_moetHoren (uitzonderingBij : Grondslag) : Adviesonderwerp → Bool
  | .andereRegeling => false
  | _ => !bijDeWet uitzonderingBij

vereist WetOpDeRaadVanState art "17" voor art73_lid1_moetHoren omdat "wanneer de Afdeling advisering wordt gehoord"
vereist WetOpDeRaadVanState art "18" voor art73_lid1_moetHoren omdat "voorstellen van Kamerleden"

/-- Een amvb kan niet zelf bepalen dat het horen achterwege blijft. -/
example : art73_lid1_moetHoren .krachtensWet .algemeneMaatregelVanBestuur = true := rfl

/-- Taken bij geschillen van bestuur. -/
@[artikel "73" 2, artikel "73" 3]
inductive Geschiltaak where
  /-- Onderzoek en voordracht; de regering beslist bij koninklijk besluit (lid 2). -/
  | onderzoekEnVoordracht
  /-- De Raad doet zelf uitspraak (lid 3). -/
  | uitspraak
  deriving DecidableEq, Repr

/-- Art. 73 lid 2 en 3: rechtspreken mag de Raad alleen als de wet hem dat opdraagt; anders draagt hij voor. -/
@[artikel "73" 2, artikel "73" 3]
def art73_geschiltaak (uitspraakOpgedragenBij : Grondslag) : Geschiltaak :=
  if bijDeWet uitspraakOpgedragenBij then .uitspraak else .onderzoekEnVoordracht

/-- Wie zitting kan hebben zonder als lid te zijn benoemd. -/
@[artikel "74" 1]
inductive Koninklijk where
  | koning
  | vermoedelijkeOpvolger
  | anderLidKoninklijkHuis
  deriving DecidableEq, Repr

/-- Art. 74 lid 1: de Koning is voorzitter, de vermoedelijke opvolger heeft vanaf achttien jaar "van rechtswege zitting", en
andere leden van het koninklijk huis kunnen zitting krijgen "bij of krachtens de wet". -/
@[artikel "74" 1]
def art74_lid1_zitting (wie : Koninklijk) (geboren op : Datum) (verleendBij : Grondslag) : Bool :=
  match wie with
  | .koning => true
  | .vermoedelijkeOpvolger => Datum.leeftijdBereikt geboren op 18
  | .anderLidKoninklijkHuis => bijOfKrachtensDeWet verleendBij

vereist WetOpDeRaadVanState art "1" voor art74_lid1_zitting omdat "samenstelling van de Raad"

/-- Prinses Amalia (geboren 7 december 2003) had vanaf haar achttiende verjaardag zitting, zonder besluit. -/
example : art74_lid1_zitting .vermoedelijkeOpvolger ⟨2003, 12, 7⟩ ⟨2021, 12, 7⟩ .geen = true ∧
    art74_lid1_zitting .vermoedelijkeOpvolger ⟨2003, 12, 7⟩ ⟨2021, 12, 6⟩ .geen = false := by decide

/-! ## Inrichting en andere taken: art. 75, 78, 78a en 79 -/

/-- De colleges van hoofdstuk 4. -/
@[artikel "75", artikel "78", artikel "78a", artikel "79"]
inductive College where
  | raadVanState | algemeneRekenkamer | nationaleOmbudsman | vastAdviescollege
  deriving DecidableEq, Repr

/-- Art. 75 lid 1, 78 lid 1, 78a lid 3 en 79 lid 2: de wet regelt inrichting, samenstelling en bevoegdheid (bij de ombudsman:
bevoegdheid en werkwijze). -/
@[artikel "75" 1, artikel "78" 1, artikel "78a" 3, artikel "79" 2]
def inrichtingCollege (_ : College) : Opdracht := ⟨.regelen, true⟩

vereist WetOpDeRaadVanState voor inrichtingCollege omdat "inrichting, samenstelling en bevoegdheid"
vereist Comptabiliteitswet2016 art "7.1" lid 1 voor inrichtingCollege omdat "samenstelling van de Algemene Rekenkamer"
vereist Comptabiliteitswet2016 art "7.9" voor inrichtingCollege omdat "hoe de Algemene Rekenkamer besluit"
vereist Comptabiliteitswet2016 art "7.18" voor inrichtingCollege omdat "bevoegdheden van de Algemene Rekenkamer bij onderzoek"
vereist WetNationaleOmbudsman voor inrichtingCollege omdat "inrichting, samenstelling en bevoegdheid"
vereist KaderwetAdviescolleges voor inrichtingCollege omdat "inrichting, samenstelling en bevoegdheid"

/-- Art. 75 lid 2, 78 lid 2, 78a lid 4 en 79 lid 3: andere taken. Aan de Raad van State en de Rekenkamer kan alleen de wet die
opdragen; bij de ombudsman en de adviescolleges mag het ook krachtens de wet. -/
@[artikel "75" 2, artikel "78" 2, artikel "78a" 4, artikel "79" 3]
def andereTaken : College → Wetsterm
  | .raadVanState | .algemeneRekenkamer => .wetZelf
  | .nationaleOmbudsman | .vastAdviescollege => .bijOfKrachtens

/-- Art. 79 lid 1: een vast college van advies wordt "ingesteld bij of krachtens de wet". -/
@[artikel "79" 1]
def art79_lid1_instelling (g : Grondslag) : Bool := Wetsterm.bijOfKrachtens.toegestaan g

vereist KaderwetAdviescolleges art "4" voor art79_lid1_instelling omdat "een adviescollege wordt bij wet ingesteld"

/-! ## Art. 76, 78a en 80: wat de colleges doen -/

/-- Art. 76: de Rekenkamer onderzoekt "de ontvangsten en uitgaven van het Rijk". Andere lichamen vallen er alleen onder als de
wet die taak opdraagt (art. 78 lid 2). -/
@[artikel "76", artikel "78" 2]
def art76_bevoegd (vanHetRijk : Bool) (andereTaakOpgedragenBij : Grondslag) : Bool :=
  vanHetRijk || (andereTaken .algemeneRekenkamer).toegestaan andereTaakOpgedragenBij

/-- Van wie de onderzochte gedraging is. -/
@[artikel "78a" 1]
inductive Gedragingsbron where
  | bestuursorgaanRijk
  /-- Een ander bestuursorgaan, met de grondslag van de aanwijzing. -/
  | anderBestuursorgaan (aangewezenBij : Grondslag)
  | geenBestuursorgaan
  deriving DecidableEq, Repr

/-- Art. 78a lid 1: de ombudsman onderzoekt gedragingen van bestuursorganen van het Rijk en van "andere bij of krachtens de wet
aangewezen bestuursorganen", "op verzoek of uit eigen beweging". Een verzoek is dus niet nodig. -/
@[artikel "78a" 1]
def art78a_lid1_bevoegd : Gedragingsbron → Bool
  | .bestuursorgaanRijk => true
  | .anderBestuursorgaan g => bijOfKrachtensDeWet g
  | .geenBestuursorgaan => false

vereist WetNationaleOmbudsman art "1a" voor art78a_lid1_bevoegd omdat "de aangewezen bestuursorganen"

/-- Art. 80 lid 2: adviezen over voorstellen "die door of vanwege de Koning worden ingediend" gaan naar de Staten-Generaal,
behoudens bij de wet te bepalen uitzonderingen. -/
@[artikel "80" 2]
def art80_lid2_overleggen (voorstelDoorOfVanwegeKoning : Bool) (uitzonderingBij : Grondslag) : Bool :=
  voorstelDoorOfVanwegeKoning && !bijDeWet uitzonderingBij

/-- Art. 80 lid 1: openbaarmaking van alle adviezen, volgens regels bij de wet te stellen. -/
@[artikel "80" 1]
def art80_lid1_openbaarmaking : Opdracht := ⟨.regelen, true⟩

vereist WetOpenOverheid voor art80_lid1_openbaarmaking omdat "openbaarmaking van adviezen"

end Wetgeving.Grondwet
