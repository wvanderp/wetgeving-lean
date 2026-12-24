import Basis.Verwijzing

/-!
# Awb, art. 1:1: bestuursorgaan

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Lid 1 zegt wie bestuursorgaan is, lid 2 zondert organen uit en lid 3 haalt die weer terug voor besluiten en
handelingen over de rechtspositie van bepaalde ambtsdragers.
-/

namespace Wetgeving.Awb

/-- Art. 1:1 lid 2 onder a–f, h en i: de organen die de wet zelf noemt. -/
@[artikel "1:1" 2]
inductive Art1_1_Staatsorgaan where
  /-- a -/
  | wetgevendeMacht
  /-- b: de kamers en de verenigde vergadering der Staten-Generaal. -/
  | statenGeneraal
  /-- c: onafhankelijke, bij de wet ingestelde organen die met rechtspraak zijn belast. -/
  | rechtspraak
  /-- c -/
  | raadVoorDeRechtspraak
  /-- c -/
  | collegeVanAfgevaardigden
  /-- d: de Raad van State en zijn afdelingen. -/
  | raadVanState
  /-- e -/
  | algemeneRekenkamer
  /-- f: de Nationale ombudsman, de substituut-ombudsmannen, en ombudsmannen en ombudscommissies van art. 9:17
  onder b. -/
  | ombudsman
  /-- h: de commissie van toezicht op de inlichtingen- en veiligheidsdiensten en haar afdelingen. -/
  | commissieVanToezichtInlichtingendiensten
  /-- i: de toetsingscommissie inzet bevoegdheden. -/
  | toetsingscommissieInzetBevoegdheden
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 1:1 lid 2 dat het orgaan noemt. -/
@[artikel "1:1" 2]
def Art1_1_Staatsorgaan.onderdeel : Art1_1_Staatsorgaan → Char
  | .wetgevendeMacht => 'a'
  | .statenGeneraal => 'b'
  | .rechtspraak | .raadVoorDeRechtspraak | .collegeVanAfgevaardigden => 'c'
  | .raadVanState => 'd'
  | .algemeneRekenkamer => 'e'
  | .ombudsman => 'f'
  | .commissieVanToezichtInlichtingendiensten => 'h'
  | .toetsingscommissieInzetBevoegdheden => 'i'

/-- Een orgaan, persoon of college, onderscheiden zoals art. 1:1 lid 2 dat doet. -/
@[artikel "1:1" 2]
inductive Art1_1_Instantie where
  | staatsorgaan (o : Art1_1_Staatsorgaan)
  /-- g: een voorzitter, lid, griffier of secretaris van het orgaan. -/
  | functionaris (van : Art1_1_Staatsorgaan)
  /-- g: de procureur-generaal, de plaatsvervangend procureur-generaal en de advocaten-generaal bij de Hoge Raad. -/
  | parketBijHogeRaad
  /-- g: het bestuur van het orgaan, of de voorzitter van dat bestuur. -/
  | bestuurOfVoorzitterDaarvan (van : Art1_1_Staatsorgaan)
  /-- g: een commissie uit het midden van het orgaan. -/
  | commissieUitMidden (van : Art1_1_Staatsorgaan)
  /-- Lid 2 noemt de instantie niet. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:1 lid 2: de instantie wordt niet als bestuursorgaan aangemerkt. Onderdeel g geldt voor functionarissen en
commissies van de organen onder b tot en met f, en voor besturen alleen bij de organen onder c. -/
@[artikel "1:1" 2]
def art1_1_lid2_uitgezonderd : Art1_1_Instantie → Bool
  | .staatsorgaan _ | .parketBijHogeRaad => true
  | .functionaris o | .commissieUitMidden o => 'b' ≤ o.onderdeel && o.onderdeel ≤ 'f'
  | .bestuurOfVoorzitterDaarvan o => o.onderdeel == 'c'
  | .ander => false

/-- Art. 1:1 lid 3: ten aanzien van wie en waarover het uitgezonderde orgaan een besluit neemt of een handeling
verricht. -/
@[artikel "1:1" 3]
structure Art1_1_Rechtspositie where
  /-- Het gaat om iemands hoedanigheid als bedoeld in art. 3 Ambtenarenwet 2017. -/
  hoedanigheidArt3Ambtenarenwet : Bool
  /-- Het betreft de persoon zelf, zijn nagelaten betrekkingen of zijn rechtverkrijgenden. -/
  persoonNabestaandeOfRechtverkrijgende : Bool
  /-- De persoon is voor het leven benoemd en werkt bij de Raad van State en zijn afdelingen of de Algemene
  Rekenkamer. -/
  voorHetLevenBijRaadVanStateOfRekenkamer : Bool
  deriving DecidableEq, Repr

/-- Art. 1:1 lid 3: het uitgezonderde orgaan is in zoverre toch bestuursorgaan. -/
@[artikel "1:1" 3]
def art1_1_lid3_tochBestuursorgaan (r : Art1_1_Rechtspositie) : Bool :=
  r.hoedanigheidArt3Ambtenarenwet && r.persoonNabestaandeOfRechtverkrijgende &&
    !r.voorHetLevenBijRaadVanStateOfRekenkamer

/-- Art. 1:1 lid 1–3. `orgaanPubliekrechtelijk` is lid 1 onder a: een orgaan van een rechtspersoon die krachtens
publiekrecht is ingesteld. `openbaarGezag` is onder b: een ander persoon of college, met enig openbaar gezag bekleed.
`rechtspositie` is het onderwerp van het besluit of de handeling, als dat onder lid 3 kan vallen. -/
@[artikel "1:1" 1, artikel "1:1" 2, artikel "1:1" 3]
def art1_1_bestuursorgaan (orgaanPubliekrechtelijk openbaarGezag : Bool) (i : Art1_1_Instantie)
    (rechtspositie : Option Art1_1_Rechtspositie := none) : Bool :=
  (orgaanPubliekrechtelijk || openbaarGezag) &&
    (!art1_1_lid2_uitgezonderd i || rechtspositie.any art1_1_lid3_tochBestuursorgaan)

/-- Art. 1:1 lid 4: de vermogensrechtelijke gevolgen van een handeling van een bestuursorgaan treffen de
rechtspersoon waartoe het behoort, niet het orgaan zelf. -/
@[artikel "1:1" 4]
def art1_1_lid4_getroffen {Orgaan Rechtspersoon : Type} (behoortTot : Orgaan → Rechtspersoon)
    (handelend : Orgaan) : Rechtspersoon := behoortTot handelend

vereist Ambtenarenwet2017 art "3" voor Art1_1_Rechtspositie omdat "lid 3: de bedoelde hoedanigheid"
vereist WetNationaleOmbudsman art "9" lid 1 voor Art1_1_Staatsorgaan omdat "lid 2 onder f: substituut-ombudsmannen"
vereist WetInlichtingenEnVeiligheidsdiensten2017 art "97" voor Art1_1_Staatsorgaan
  omdat "lid 2 onder h: commissie van toezicht en haar afdelingen"
vereist WetInlichtingenEnVeiligheidsdiensten2017 art "32" voor Art1_1_Staatsorgaan
  omdat "lid 2 onder i: toetsingscommissie inzet bevoegdheden"

/-- Een gewoon orgaan van een gemeente of een ander openbaar lichaam is altijd bestuursorgaan. -/
theorem art1_1_gewoonOrgaan (gezag : Bool) (r : Option Art1_1_Rechtspositie) :
    art1_1_bestuursorgaan true gezag .ander r = true := by simp [art1_1_bestuursorgaan, art1_1_lid2_uitgezonderd]

/-- Buiten lid 3 is een instantie van lid 2 nooit bestuursorgaan, ook niet met openbaar gezag. -/
theorem art1_1_uitgezonderd (p g : Bool) (i : Art1_1_Instantie) (h : art1_1_lid2_uitgezonderd i = true) :
    art1_1_bestuursorgaan p g i = false := by simp [art1_1_bestuursorgaan, h]

/-- Bevinding: lid 2 zondert de twee commissies uit de Wiv 2017 uit (onder h en i), maar onderdeel g loopt alleen tot
en met f. Voor hun voorzitters, leden en commissies uit hun midden geldt de uitzondering dus niet. -/
theorem art1_1_lid2_functionarissenWivNietUitgezonderd :
    ∀ o ∈ [Art1_1_Staatsorgaan.commissieVanToezichtInlichtingendiensten, .toetsingscommissieInzetBevoegdheden],
      art1_1_lid2_uitgezonderd (.staatsorgaan o) = true ∧ art1_1_lid2_uitgezonderd (.functionaris o) = false ∧
        art1_1_lid2_uitgezonderd (.commissieUitMidden o) = false := by decide

/-- Een besluit over de rechtspositie van een rechter is een besluit van een bestuursorgaan; een uitspraak niet. -/
example : art1_1_bestuursorgaan true true (.staatsorgaan .rechtspraak) (some ⟨true, true, false⟩) = true ∧
    art1_1_bestuursorgaan true true (.staatsorgaan .rechtspraak) = false := by decide

end Wetgeving.Awb
