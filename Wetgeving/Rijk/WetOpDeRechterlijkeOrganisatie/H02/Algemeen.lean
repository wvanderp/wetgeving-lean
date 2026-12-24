import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Stemming
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Kamers

/-!
# Wet op de rechterlijke organisatie, hoofdstuk 2, afdeling 1 (art. 3–13): algemene bepalingen over rechtspraak

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Art. 3: afdeling 2 (het gerechtsbestuur) en 6 (de Raad voor de rechtspraak) gelden niet voor de Hoge Raad. -/
@[artikel "3"]
def art3_bestuurEnRaadGelden (g : Gerecht) : Bool := g != .hogeRaad

/-! ## Openbaarheid (art. 4) -/

/-- Hoe de deuren stonden. -/
@[artikel "4"]
inductive Openbaarheid where
  | openbaar | gedeeltelijk | gesloten
  deriving DecidableEq, Repr

/-- Een zitting (art. 4). -/
@[artikel "4"]
structure Zitting where
  deuren : Openbaarheid
  /-- Lid 1: de wet bepaalt dat deze zitting niet openbaar is. -/
  wetBepaaltAnders : Bool := false
  /-- Lid 2: er zijn gewichtige redenen (oordeel). -/
  gewichtigeRedenen : Bool := false
  /-- Lid 3: personen- en familierecht, of een zaak waarop art. 803 Wetboek van Burgerlijke Rechtsvordering overeenkomstig geldt. -/
  familiezaak : Bool := false
  /-- De redenen staan in het proces-verbaal. -/
  redenenVermeld : Bool := false
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "803" voor Zitting omdat "lid 3: gesloten deuren in zaken van minderjarigen"

/-- Art. 4 lid 1 en 2: mochten de deuren zo staan? Zo niet, dan is het onderzoek nietig. -/
@[artikel "4" 1, artikel "4" 2]
def Zitting.deurenToegestaan (z : Zitting) : Bool := z.deuren == .openbaar || z.wetBepaaltAnders || z.gewichtigeRedenen

/-- Art. 4 lid 2 en 3: moet het proces-verbaal de redenen vermelden? Gewoonlijk als de deuren (deels) dicht waren wegens gewichtige
redenen, in familiezaken als zij (deels) open waren. Interpretatiekeuze: lid 2 ziet niet op een sluiting die de wet zelf voorschrijft. De
andere lezing eist de redenen dan ook. -/
@[artikel "4" 2, artikel "4" 3]
def Zitting.redenenNodig (z : Zitting) : Bool :=
  (z.deuren != .openbaar && !z.wetBepaaltAnders) || (z.familiezaak && z.deuren != .gesloten)

/-- Aan art. 4 is voldaan. -/
@[artikel "4" 1, artikel "4" 2, artikel "4" 3]
def Zitting.inOrde (z : Zitting) : Bool := z.deurenToegestaan && (!z.redenenNodig || z.redenenVermeld)

/-- **In familiezaken is het andersom**: daar moet openheid worden uitgelegd, elders beslotenheid. -/
theorem familiezaak_omgekeerd (v : Bool) :
    (⟨.gesloten, true, false, true, v⟩ : Zitting).redenenNodig = false ∧ (⟨.openbaar, true, false, true, v⟩ : Zitting).redenenNodig = true ∧
    (⟨.openbaar, false, true, false, v⟩ : Zitting).redenenNodig = false ∧ (⟨.gesloten, false, true, false, v⟩ : Zitting).redenenNodig = true := by
  cases v <;> decide

/-- Nietig is alleen een zitting met de deuren ten onrechte dicht. Ontbreken de redenen in het proces-verbaal, dan is art. 4 geschonden,
maar daarop stelt lid 2 geen nietigheid. -/
@[artikel "4" 1]
def Zitting.nietig (z : Zitting) : Bool := !z.deurenToegestaan

example : (⟨.gesloten, false, true, false, false⟩ : Zitting).inOrde = false ∧
    (⟨.gesloten, false, true, false, false⟩ : Zitting).nietig = false := by decide

/-! ## Uitspraak en motivering (art. 5) -/

@[artikel "5"]
inductive Zaaksoort where
  | burgerlijk | straf | bestuursrecht
  deriving DecidableEq, Repr

/-- Een beslissing van een kamer. -/
@[artikel "5"]
structure Beslissing where
  zaak : Zaaksoort
  /-- Een beschikking, en dus geen vonnis of arrest. -/
  beschikking : Bool := false
  inHetOpenbaar : Bool
  gemotiveerd : Bool
  /-- Hoeveel leden meededen. -/
  leden : Samenstelling
  deriving DecidableEq, Repr

/-- Waarom een beslissing nietig is. -/
@[artikel "5"]
inductive Nietigheidsgrond where
  | nietOpenbaar | nietGemotiveerd
  /-- Lid 2: niet het voorgeschreven aantal rechters. -/
  | aantalRechters
  /-- Lid 3: niet het voorgeschreven aantal leden die geen rechter zijn. -/
  | aantalAnderen
  deriving DecidableEq, Repr

/-- Art. 5 lid 1 geldt voor vonnissen en arresten in burgerlijke zaken en strafzaken. -/
@[artikel "5" 1]
def Beslissing.onderLid1 (b : Beslissing) : Bool := b.zaak != .bestuursrecht && !b.beschikking

/-- **Art. 5: is de beslissing nietig, en waarom?** `voorgeschreven`: de samenstelling die de wet voor deze kamer eist. -/
@[artikel "5" 1, artikel "5" 2, artikel "5" 3]
def Beslissing.nietig (b : Beslissing) (voorgeschreven : Samenstelling) : Nietigheidsgrond → Bool
  | .nietOpenbaar => b.onderLid1 && !b.inHetOpenbaar
  | .nietGemotiveerd => b.onderLid1 && !b.gemotiveerd
  | .aantalRechters => b.leden.rechters != voorgeschreven.rechters
  | .aantalAnderen => b.leden.anderen != voorgeschreven.anderen

/-- **Ook te veel rechters maakt een uitspraak nietig.** Een zaak voor de politierechter die door drie rechters is beslist, voldoet niet
aan "het in deze wet bepaalde aantal". -/
example : ({ zaak := .straf, inHetOpenbaar := true, gemotiveerd := true, leden := meervoudig } : Beslissing).nietig
    Kamer.politierechter.samenstelling .aantalRechters = true := by decide

/-- **Een beschikking of een uitspraak van de bestuursrechter zonder motivering of openbaarheid is niet nietig op grond van art. 5.** Voor de
bestuursrechter eist de Algemene wet bestuursrecht het wel. -/
theorem art5_beschikking (b : Beslissing) (v : Samenstelling) (h : b.beschikking = true ∨ b.zaak = .bestuursrecht) :
    b.nietig v .nietGemotiveerd = false ∧ b.nietig v .nietOpenbaar = false := by
  rcases h with h | h <;> simp [Beslissing.nietig, Beslissing.onderLid1, h]

vereist AlgemeneWetBestuursrecht art "8:77" voor Beslissing.nietig omdat "de motivering van een uitspraak van de bestuursrechter"

/-- Voor het aantal rechters maakt de soort beslissing niet uit. -/
theorem art5_aantalAltijd (b : Beslissing) (v : Samenstelling) (h : b.leden.rechters ≠ v.rechters) : b.nietig v .aantalRechters = true := by
  simp [Beslissing.nietig, h]

/-! ## Kamers en reserverechters (art. 6) -/

/-- Art. 6 lid 1 en 47–71: het bestuur vormt de kamers en bepaalt de bezetting; de Hoge Raad doet dat zelf (lid 4 en art. 75 lid 1). -/
@[artikel "6" 1, artikel "6" 4, artikel "75" 1]
inductive Kamervormer where
  | gerechtsbestuur | hogeRaad
  deriving DecidableEq, Repr

@[artikel "6" 1, artikel "6" 4, artikel "75" 1]
def Gerecht.kamervormer : Gerecht → Kamervormer
  | .hogeRaad => .hogeRaad
  | _ => .gerechtsbestuur

/-- Art. 6 lid 3: kan het bestuur een reserverechter aanwijzen? -/
@[artikel "6" 3]
def art6_lid3_reserveMogelijk (meervoudig veiligheidVanPersonen langerDanEenDag : Bool) : Bool :=
  meervoudig && (veiligheidVanPersonen || langerDanEenDag)

/-- Een reserverechter bij een zitting. -/
@[artikel "6" 3]
structure Reserverechter where
  aanwezigBijBehandeling : Bool
  /-- Een lid is uitgevallen en de voorzitter heeft hem gevraagd in te vallen. -/
  ingevallen : Bool
  deriving DecidableEq, Repr

/-- Art. 6 lid 3: hij beraadslaagt en beslist alleen mee als hij is ingevallen, en moet dan bij de behandeling aanwezig zijn geweest. -/
@[artikel "6" 3]
def Reserverechter.beslistMee (r : Reserverechter) : Bool := r.ingevallen && r.aanwezigBijBehandeling

/-- Het aantal rechters dat beslist, als `uitgevallen` leden door reserves zijn vervangen. -/
def rechtersNaVervanging (kamer uitgevallen : Nat) (reserves : List Reserverechter) : Nat :=
  kamer - uitgevallen + (reserves.filter (·.beslistMee)).length

/-- Een reserve die niet is ingevallen, verandert het aantal niet: de kamer blijft op drie. -/
theorem reserve_teltNietMee (n : Nat) (r : Reserverechter) (h : r.ingevallen = false) : rechtersNaVervanging n 0 [r] = n := by
  simp [rechtersNaVervanging, Reserverechter.beslistMee, h]

/-! ## Raadkamer en geheimhouding (art. 7, 12 en 13) -/

/-- Art. 7 lid 1: de voorzitter vraagt hoofdelijk om en geeft als laatste zijn oordeel. `volgorde`: wie sprak, met `true` voor de
voorzitter. -/
@[artikel "7" 1]
def art7_lid1_volgorde (volgorde : List Bool) : Bool :=
  volgorde.getLast? == some true && (volgorde.dropLast.all (!·))

/-- **Art. 7 lid 2: ieder lid moet meebeslissen. Daarom komt er altijd een beslissing**: elke kamer telt een oneven aantal leden, en
onthouden kan niet. Een regel voor staking van stemmen heeft de wet daarom alleen nodig bij ambtsmisdrijven (art. 76 lid 4). -/
@[artikel "7" 2]
theorem raadkamer_beslist (k : Kamer) (s : Stemming) (h : s.aanwezig = k.samenstelling.totaal) : s.uitslag.isSome = true :=
  s.oneven_beslist (by rw [h]; exact (kamer_oneven k).2)

/-- De drie plichten die de wet aan het personeel van gerechten oplegt. -/
@[artikel "7" 3, artikel "12", artikel "13"]
inductive Ambtsplicht where
  /-- Art. 7 lid 3: zwijgen over wat in raadkamer is geuit. -/
  | geheimRaadkamer
  /-- Art. 12: geen contact met partijen, advocaten of gemachtigden over aanhangige of te verwachten geschillen. -/
  | contactverbod
  /-- Art. 13: zwijgen over vertrouwelijke gegevens. -/
  | geheimGegevens
  deriving DecidableEq, Repr

/-- **Voor wie geldt welke plicht?** Art. 12 en 13 gelden ook voor het parket bij de Hoge Raad (art. 120 lid 1), art. 13 voor het openbaar
ministerie (art. 144). -/
@[artikel "7" 3, artikel "12", artikel "13", artikel "120" 1, artikel "144"]
def Ambtsplicht.geldtVoor (p : Ambtsplicht) : Functionaris → Bool
  | .rechterlijk a =>
    match a.onderdeel with
    | 1 | 2 | 3 | 8 | 9 | 10 => true
    | 4 => p != .geheimRaadkamer
    | _ => p == .geheimGegevens
  | .gerechtsambtenaar | .buitengriffier | .waarnemendGriffierHR => p != .contactverbod
  /- Art. 48 lid 2, 54 lid 3, 55 lid 2, 55a lid 2, 66 lid 2, 67 lid 3, 68 lid 2, 69 lid 2 en 70 lid 2. -/
  | .lekenlid => true
  | .procureurGeneraalNietRechterlijk | .parketambtenaar => false

/-- **Het contactverbod heeft een gat.** Een gerechtsjurist met een arbeidsovereenkomst, een buitengriffier en een waarnemend griffier van de
Hoge Raad moeten zwijgen over de raadkamer, maar het verbod om met partijen over de zaak te praten noemt hen niet. Een gerechtsauditeur, die
hetzelfde werk kan doen (art. 14 lid 3), valt er wel onder. -/
theorem contactverbod_gat :
    [Functionaris.gerechtsambtenaar, .buitengriffier, .waarnemendGriffierHR].all (fun f =>
      Ambtsplicht.geheimRaadkamer.geldtVoor f && !Ambtsplicht.contactverbod.geldtVoor f) = true ∧
    Ambtsplicht.contactverbod.geldtVoor (.rechterlijk .gerechtsauditeur) = true := by decide

/-- **De procureur-generaal die geen rechterlijk ambtenaar is, valt buiten de geheimhouding van deze wet.** Art. 144 geldt voor art. 1 onder b,
5°, en dat zondert hem uit. -/
theorem geheimhouding_pgBuitenBeeld : Ambtsplicht.geheimGegevens.geldtVoor .procureurGeneraalNietRechterlijk = false ∧
    Ambtsplicht.geheimGegevens.geldtVoor (.rechterlijk .procureurGeneraal) = true := by decide

/-- Art. 12: het verbod geldt voor aanhangige geschillen en voor geschillen waarvan men weet of vermoedt dat zij komen. -/
@[artikel "12"]
def art12_verboden (f : Functionaris) (aanhangig weetOfVermoedt : Bool) : Bool :=
  Ambtsplicht.contactverbod.geldtVoor f && (aanhangig || weetOfVermoedt)

/-- Art. 13: mag hij het vertrouwelijke gegeven meedelen? Alleen als een wettelijk voorschrift verplicht of het ambt noodzaakt. -/
@[artikel "13"]
def art13_magMededelen (f : Functionaris) (kentOfVermoedtVertrouwelijk wettelijkVerplicht ambtNoodzaakt : Bool) : Bool :=
  !(Ambtsplicht.geheimGegevens.geldtVoor f && kentOfVermoedtVertrouwelijk) || wettelijkVerplicht || ambtNoodzaakt

/-! ## Plaatsvervangers, griffie en orde van dienst (art. 8–11) -/

/-- Art. 8: het bestuur kan plaatsvervangers oproepen. -/
@[artikel "8"]
def art8_oproepbaar : Ambt → Bool
  | .raadsheerPlaatsvervanger | .rechterPlaatsvervanger => true
  | _ => false

/-- Art. 9: waarneming van een ambt bij een ander hof of een andere rechtbank: de Raad beslist, de rechter en zijn bestuur stemmen in. Het
ontvangende gerecht staat er niet bij. -/
@[artikel "9"]
def art9_waarneming (a : Ambt) (raadBelast rechterStemtIn eigenBestuurStemtIn : Bool) : Bool :=
  (a.gerecht == some .rechtbank || a.gerecht == some .gerechtshof) && raadBelast && rechterStemtIn && eigenBestuurStemtIn

/-- Een griffie (art. 10). -/
@[artikel "10" 1, artikel "10" 2]
structure Griffie where
  /-- Een zittingsplaats van art. 21b lid 1 (algemene maatregel van bestuur); anders een overige zittingsplaats (lid 2). -/
  vasteZittingsplaats : Bool
  /-- Het bestuur heeft bepaald dat er een griffie is. -/
  doorBestuurBepaald : Bool := false
  /-- Uren open op elke werkdag. -/
  urenPerWerkdag : Nat
  deriving DecidableEq, Repr

/-- Art. 10 lid 1 en 2: moet er een griffie zijn? -/
@[artikel "10" 1, artikel "10" 2]
def Griffie.verplicht (g : Griffie) : Bool := g.vasteZittingsplaats || g.doorBestuurBepaald

/-- Art. 10 lid 1–3: zes uur per werkdag open. Interpretatiekeuze: dat minimum geldt voor vaste zittingsplaatsen; bij een overige zittingsplaats
stelt het bestuur de tijden vrij vast (lid 2). De andere lezing past "de griffies" van lid 1 op alle griffies toe. -/
@[artikel "10" 1, artikel "10" 2, artikel "10" 3]
def Griffie.inOrde (g : Griffie) (tijdenInBestuursreglement : Bool) : Bool :=
  (!g.vasteZittingsplaats || decide (6 ≤ g.urenPerWerkdag)) && tijdenInBestuursreglement

/-- Art. 10 lid 4: waar men stukken indient: bij de griffie waar de zaak wordt behandeld, tenzij het bestuursreglement anders bepaalt. -/
@[artikel "10" 4]
def art10_lid4_indienen {P : Type} (behandelplaats : P) (reglement : Option P) : P := reglement.getD behandelplaats

end Wetgeving.WetOpDeRechterlijkeOrganisatie
