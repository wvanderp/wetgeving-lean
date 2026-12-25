import Basis.Verwijzing
import Wetgeving.Rijk.Opiumwet.H01.Lijsten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Opiumwet, art. 1–3 en 10–13, en lijst IA: middelen, verboden en strafbepalingen

Bron: BWBR0001941, toestand 26 november 2026 (`BWBR0001941_2026-11-26_0.xml`).
<https://wetten.overheid.nl/BWBR0001941/2026-11-26>

De wet heeft geen hoofdstukken; de artikelen zijn doorlopend genummerd. Alles staat in `H01`.

Keuzes:
* Een substantie heeft de naam uit de tabel (`Regel.naam`): de INN, of anders de andere
  benaming, letterlijk zoals in de lijst. Een zout (art. 1 lid 2) telt als de substantie zelf.
* De generieke groepen onder de tabel van lijst I (esters van ecgonine, derivaten van
  lyserginezuur, isomeren van THC …) vragen scheikundige kennis. Dat een stof tot zo'n groep
  behoort, is een feit: `groepLijstI`.
* Ook of een stof binnen een stofgroep van lijst IA valt (art. 2a), is een feit: `Waar.stofgroep`.
* Aanwijzing bij ministeriële regeling (art. 3a lid 5) is een feit van het middel. Of er nu zo'n
  regeling geldt, is niet onderzocht.
-/

namespace Wetgeving.Opiumwet

/-- Art. 1 lid 1 onder b: een substantie. -/
@[artikel "1" 1]
inductive Substantie where
  /-- Een stof met de naam uit een van de lijsten (of een andere naam: dan staat zij er niet op). -/
  | stof (naam : String)
  /-- Art. 1 lid 2: een zout van die stof. -/
  | zoutVan (naam : String)
  /-- Lijst I, slot: een van de generieke groepen (ecgonine, lyserginezuur, morfine, THC, en
  ethers, esters en enantiomeren van de genoemde substanties, met de uitzonderingen aldaar). -/
  | groepLijstI
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder c en d: een middel is een substantie of een preparaat (mengsel). -/
@[artikel "1" 1]
inductive Middel where
  | substantie (s : Substantie)
  | preparaat (bestanddelen : List Substantie)
  deriving DecidableEq, Repr

def Substantie.inTabel (tabel : List Regel) : Substantie → Bool
  | .stof n | .zoutVan n => tabel.any fun r => r.naam == n
  | .groepLijstI => false

/-- Lijst I: substanties. -/
def Substantie.opLijstI (s : Substantie) : Bool :=
  s == .groepLijstI || s.inTabel lijstI_tabel

/-- Lijst II: substanties, met de paddo's onder A en B. -/
def Substantie.opLijstII (s : Substantie) : Bool :=
  s.inTabel lijstII_tabel || s.inTabel lijstII_paddosA || s.inTabel lijstII_paddosB

/-- Lijst I met de slotzin: ook "preparaten die één of meer van de bovengenoemde substanties
bevatten". -/
def lijstI : Middel → Bool
  | .substantie s => s.opLijstI
  | .preparaat bs => bs.any Substantie.opLijstI

/-- Lijst II met de slotzin: ook preparaten, "met uitzondering van hennepolie". Hennepolie staat
zelf op lijst I. -/
def lijstII : Middel → Bool
  | .substantie s => s.opLijstII
  | .preparaat bs => bs.any Substantie.opLijstII && !bs.contains (.stof "hennepolie")

/-- Art. 1 lid 1 onder k: een stofgroep is een "groep van substanties die afgeleid is van eenzelfde
structuur". Lijst IA noemt er vier. -/
@[artikel "1" 1, artikel "2a" 1]
inductive Stofgroep where
  /-- 1: afgeleid van 2-fenethylamine, ook met de basisstructuur van cathinon. -/
  | fenethylamine
  /-- 2: cannabimimetica of synthetische cannabinoïden. -/
  | cannabimimeticum
  /-- 3: afgeleid van 4-aminopiperidine. -/
  | aminopiperidine
  /-- 4: benzimidazol-opioïden (nitazenen). -/
  | nitazeen
  deriving DecidableEq, Repr

/-- Art. 2a lid 2 onder a, e, h en i: middelen waarvoor het verbod van lid 1 niet geldt. Onderdeel j
(middelen van art. 2 en 3) staat in `art2a_middel`. -/
@[artikel "2a" 2]
inductive Art2a_VrijMiddel where
  /-- a: met handelsvergunning, of bedoeld in art. 40 lid 3 Geneesmiddelenwet. -/
  | geneesmiddel
  /-- e: met een vergunning krachtens art. 2.19 Wet dieren. -/
  | diergeneesmiddel
  /-- h en i: geregistreerde stof van bijlage I bij Verordening 273/2004 of de bijlage bij
  Verordening 111/2005. -/
  | drugsprecursor
  deriving DecidableEq, Repr

/-- Art. 2a lid 2 onder b, c, d, f en g: personen voor wie het verbod van lid 1 niet geldt. -/
@[artikel "2a" 2]
inductive Art2a_VrijPersoon where
  /-- b: fabrikant of groothandelaar van geneesmiddelen. -/
  | geneesmiddelenbedrijf
  /-- c: geregistreerde fabrikant of groothandelaar van werkzame stoffen. -/
  | werkzameStoffen
  /-- d: apotheker of huisarts die geneesmiddelen bereidt. -/
  | bereider
  /-- f en g: fabrikant of groothandel van diergeneesmiddelen met vergunning. -/
  | diergeneesmiddelenbedrijf
  deriving DecidableEq, Repr

/-- Een middel, met wat er in een regeling of naar zijn scheikundige aard over vaststaat. -/
structure Waar where
  middel : Middel
  /-- Art. 3a lid 5: bij ministeriële regeling aangewezen onder art. 2. -/
  spoedaanwijzingArt2 : Bool := false
  /-- Art. 3a lid 5: bij ministeriële regeling aangewezen onder art. 3. -/
  spoedaanwijzingArt3 : Bool := false
  /-- De stofgroep van lijst IA waarvan het middel deel uitmaakt, of waarvan het een preparaat is. -/
  stofgroep : Option Stofgroep := none
  /-- Art. 2a lid 2 onder a, e, h en i. -/
  vrijMiddel : Option Art2a_VrijMiddel := none
  deriving DecidableEq, Repr

/-- Art. 2, aanhef: een middel van lijst I of aangewezen krachtens art. 3a lid 5. -/
@[artikel "2"]
def art2_middel (w : Waar) : Bool := lijstI w.middel || w.spoedaanwijzingArt2

/-- Art. 3, aanhef: een middel van lijst II of aangewezen krachtens art. 3a lid 5. -/
@[artikel "3"]
def art3_middel (w : Waar) : Bool := lijstII w.middel || w.spoedaanwijzingArt3

/-- **Koppelpunt voor APV 2:74–2:74b**: "middelen als bedoeld in de artikelen 2 en 3 van de
Opiumwet". -/
@[artikel "2", artikel "3"]
def art2_3_middel (w : Waar) : Bool := art2_middel w || art3_middel w

/-- **Art. 2a lid 1, aanhef, en lid 2 onder a, e, h, i en j**: een substantie uit een stofgroep van
lijst IA of een preparaat daarvan, "met uitzondering van de middelen bedoeld in artikel 2a, tweede
lid". Een middel van lijst I of II valt dus nooit ook onder art. 2a. -/
@[artikel "2a"]
def art2a_middel (w : Waar) : Bool :=
  w.stofgroep.isSome && w.vrijMiddel.isNone && !art2_3_middel w

/-! ## De verboden -/

/-- De handelingen van art. 2, 2a en 3, onder A–D. Art. 2a noemt telen niet. -/
inductive Handeling where
  /-- A: binnen of buiten Nederland brengen. -/
  | inOfUitvoer
  /-- B. -/
  | telen | bereiden | bewerken | verwerken | verkopen | afleveren | verstrekken | vervoeren
  /-- C. -/
  | aanwezigHebben
  /-- D. -/
  | vervaardigen
  deriving DecidableEq, Repr

inductive Onderdeel where
  | a | b | c | d
  deriving DecidableEq, Repr

def Handeling.onderdeel : Handeling → Onderdeel
  | .inOfUitvoer => .a
  | .aanwezigHebben => .c
  | .vervaardigen => .d
  | _ => .b

/-- Een handeling met een middel. -/
structure Feit where
  waar : Waar
  handeling : Handeling
  /-- Art. 3c, 5 en 6: een uitzondering (apotheker, arts, dierenarts, aangewezen instelling of
  middel, vervoer in opdracht) of een ontheffing van de Minister die deze handeling dekt. -/
  toegestaan : Bool := false
  /-- Art. 2a lid 2 onder b, c, d, f en g: wie handelt, valt buiten het verbod van art. 2a. -/
  vrijPersoon : Option Art2a_VrijPersoon := none
  deriving DecidableEq, Repr

/-- **Art. 2**. -/
@[artikel "2"]
def art2_verboden (f : Feit) : Bool := art2_middel f.waar && !f.toegestaan

/-- **Art. 3**. -/
@[artikel "3"]
def art3_verboden (f : Feit) : Bool := art3_middel f.waar && !f.toegestaan

/-- **Art. 2a leden 1 en 2**. -/
@[artikel "2a"]
def art2a_verboden (f : Feit) : Bool :=
  art2a_middel f.waar && f.handeling != .telen && f.vrijPersoon.isNone && !f.toegestaan

/-! ## Strafbepalingen (APV 3:7 lid 1 onder i) -/

/-- De strafbepalingen van de wet, met het lid. -/
inductive Strafbepaling where
  | art10 (lid : Nat)
  | art10a
  | art10b (lid : Nat)
  | art10c
  | art11 (lid : Nat)
  | art11a
  | art11b
  deriving DecidableEq, Repr

/-- De leden die een straf stellen (art. 10 lid 6 en art. 11 leden 5–7 bepalen alleen de maat of
de reikwijdte; art. 13 noemt art. 10 lid 6 en art. 11 lid 5 wel als strafbaar gesteld). -/
def Strafbepaling.bestaat : Strafbepaling → Bool
  | .art10 l => decide (1 ≤ l ∧ l ≤ 6)
  | .art10b l => decide (1 ≤ l ∧ l ≤ 3)
  | .art11 l => decide (1 ≤ l ∧ l ≤ 5)
  | _ => true

/-- **Art. 13 leden 1 en 2**: alleen art. 10 lid 1, 10b lid 1 en 11 lid 1 zijn overtredingen; de rest
zijn misdrijven. Art. 13 noemt art. 10b lid 3 niet. Dat lid verlaagt de straf op een feit van lid 2,
dus lezen we het als misdrijf, net als art. 10 lid 6. -/
@[artikel "13"]
def art13_misdrijf : Strafbepaling → Bool
  | .art10 1 | .art10b 1 | .art11 1 => false
  | _ => true

/-- De omstandigheden die bepalen welke strafbepaling geldt bij overtreding van art. 2, 2a of 3. -/
structure Schuld where
  opzet : Bool
  /-- Art. 11 lid 3. -/
  beroepOfBedrijf : Bool := false
  /-- Art. 11 lid 6: hennep of hasjiesj van ten hoogste 30 gram. -/
  hennepTot30Gram : Bool := false
  /-- Art. 10 lid 6, 10b lid 3 en 11 lid 7: een geringe hoeveelheid voor eigen gebruik. -/
  geringEigenGebruik : Bool := false
  /-- Art. 11 lid 5: meer dan de bij AMvB bepaalde grote hoeveelheid. -/
  groteHoeveelheid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10 leden 1 en 3–6: overtreding van art. 2. Lid 6 verwijst naar lid 2, 3 en 5, dus niet
naar lid 4 (telen, verkopen, vervaardigen …). -/
@[artikel "10"]
def art10_bepaling (h : Handeling) (s : Schuld) : Strafbepaling :=
  if !s.opzet then .art10 1
  else match h.onderdeel with
    | .c => if s.geringEigenGebruik then .art10 6 else .art10 3
    | .b | .d => .art10 4
    | .a => if s.geringEigenGebruik then .art10 6 else .art10 5

/-- Art. 11 leden 1–7: overtreding van art. 3. `hennep` geeft aan dat het middel hennep of
hasjiesj is: dan geldt lid 7 niet, maar lid 6 wel. -/
@[artikel "11"]
def art11_bepaling (h : Handeling) (hennep : Bool) (s : Schuld) : Strafbepaling :=
  if !s.opzet then .art11 1
  else if s.beroepOfBedrijf && h.onderdeel == .b then .art11 3
  else if s.geringEigenGebruik && !hennep then .art11 1
  else if h.onderdeel == .a then (if s.groteHoeveelheid then .art11 5 else .art11 4)
  else if hennep && s.hennepTot30Gram then .art11 1
  else if s.groteHoeveelheid then .art11 5
  else .art11 2

/-- **Art. 10b**: overtreding van art. 2a. De lagere straf van lid 3 geldt alleen voor in- en uitvoer en
aanwezig hebben. -/
@[artikel "10b"]
def art10b_bepaling (h : Handeling) (s : Schuld) : Strafbepaling :=
  if !s.opzet then .art10b 1
  else if s.geringEigenGebruik && (h.onderdeel == .a || h.onderdeel == .c) then .art10b 3
  else .art10b 2

/-- **Art. 10c**: is het strafbaar om deze handeling met een stof van lijst IA voor te bereiden of te
bevorderen? Aanwezig hebben en telen staan er niet in; lid 2 zondert in- en uitvoer van een geringe
hoeveelheid voor eigen gebruik uit. -/
@[artikel "10c"]
def art10c_strafbaar (h : Handeling) (geringEigenGebruik : Bool) : Bool :=
  match h with
  | .telen | .aanwezigHebben => false
  | .inOfUitvoer => !geringEigenGebruik
  | _ => true

open WetboekVanStrafrecht (Strafbedreiging gevangenisOfBoete hechtenisOfBoete maand jaar) in
/-- De straf die elke bepaling bedreigt; `none` als het lid geen straf stelt. Art. 11 lid 2 noemt
sinds de wijziging de vijfde categorie; in de tekst van 2023 was dat de vierde. -/
@[artikel "10", artikel "10a" 1, artikel "10b", artikel "10c" 1, artikel "11", artikel "11a", artikel "11b" 1]
def Strafbepaling.straf : Strafbepaling → Option Strafbedreiging
  | .art10 1 => some (hechtenisOfBoete (.maanden 6) .vierde)
  | .art10 2 => some (gevangenisOfBoete (jaar 4) .vijfde)
  | .art10 3 => some (gevangenisOfBoete (jaar 6) .vijfde)
  | .art10 4 => some (gevangenisOfBoete (jaar 8) .vijfde)
  | .art10 5 => some (gevangenisOfBoete (jaar 12) .vijfde)
  | .art10 6 => some (gevangenisOfBoete (jaar 1) .derde)
  | .art10a => some (gevangenisOfBoete (jaar 6) .vijfde)
  | .art10b 1 => some (hechtenisOfBoete (.maanden 3) .derde)
  | .art10b 2 => some (gevangenisOfBoete (jaar 6) .vijfde)
  | .art10b 3 => some (gevangenisOfBoete (maand 6) .derde)
  | .art10c => some (gevangenisOfBoete (jaar 3) .vijfde)
  | .art11 1 => some (hechtenisOfBoete (.maanden 1) .tweede)
  | .art11 2 => some (gevangenisOfBoete (jaar 2) .vijfde)
  | .art11 3 => some (gevangenisOfBoete (jaar 6) .vijfde)
  | .art11 4 => some (gevangenisOfBoete (jaar 4) .vijfde)
  | .art11 5 => some (gevangenisOfBoete (jaar 6) .vijfde)
  | .art11a => some (gevangenisOfBoete (jaar 3) .vijfde)
  | .art11b => some (gevangenisOfBoete (jaar 8) .vijfde)
  | _ => none

/-! ## Eigenschappen -/

/-- **De indeling van art. 13 volgt de straf.** Op elk misdrijf van de wet staat gevangenisstraf en op
elke overtreding niet. Ook art. 10b lid 3, dat art. 13 niet noemt, past daarin alleen als misdrijf. -/
theorem art13_volgtStraf (b : Strafbepaling) (s : WetboekVanStrafrecht.Strafbedreiging)
    (h : b.straf = some s) : art13_misdrijf b = s.gevangenisstraf.isSome := by
  unfold Strafbepaling.straf at h
  split at h <;> first | (cases h; rfl) | cases h

/-- **Stofgroepen vullen lijst I en II alleen aan.** Wat onder art. 2 of 3 valt, valt niet onder art. 2a,
dus gelden nooit twee verboden tegelijk (art. 2a lid 2 onder j). -/
theorem art2a_nietOokArt2_3 (f : Feit) (h : art2a_verboden f = true) :
    art2_verboden f = false ∧ art3_verboden f = false := by
  simp [art2a_verboden, art2a_middel, art2_3_middel] at h
  simp [art2_verboden, art3_verboden, h]

/-- Telen van een stof uit een stofgroep is niet verboden; van een middel van lijst I wel. -/
theorem art2a_telen (w : Waar) :
    art2a_verboden { waar := w, handeling := .telen } = false ∧
    art2_verboden { waar := w, handeling := .telen } = art2_middel w := by
  simp [art2a_verboden, art2_verboden]

/-- Wat iemand voor zichzelf in kleine hoeveelheid bezit, valt bij lijst I en bij lijst IA onder een
lichtere bepaling. Handel krijgt die nooit. -/
theorem art10b_eigenGebruik (s : Schuld) (ho : s.opzet = true) (hg : s.geringEigenGebruik = true) :
    art10_bepaling .aanwezigHebben s = .art10 6 ∧ art10b_bepaling .aanwezigHebben s = .art10b 3 ∧
    art10_bepaling .verkopen s = .art10 4 ∧ art10b_bepaling .verkopen s = .art10b 2 := by
  simp [art10_bepaling, art10b_bepaling, Handeling.onderdeel, ho, hg]

/-- De stof 3-MMC, voor de verhuizing van lijst II naar lijst I. -/
def drieMMC : Middel := .substantie (.stof "3-MMC (3-methylmethcathinon)")

set_option maxRecDepth 4000 in
/-- **3-MMC is een harddrug geworden**: het stond in 2023 op lijst II en staat nu op lijst I. Zij is ook een
afgeleide van cathinon, maar valt daardoor niet onder art. 2a. -/
theorem drieMMC_lijstI (g : Option Stofgroep) :
    lijstI drieMMC = true ∧ lijstII drieMMC = false ∧
      art2a_middel { middel := drieMMC, stofgroep := g } = false := by
  have h : lijstI drieMMC = true := by decide
  exact ⟨h, by decide, by simp [art2a_middel, art2_3_middel, art2_middel, h]⟩

/-- Voorbereiden is alleen strafbaar als de handeling zelf onder art. 2a verboden is. -/
theorem art10c_alleenVerboden (f : Feit) (g : Bool) (hm : art2a_middel f.waar = true)
    (hp : f.vrijPersoon = none) (ht : f.toegestaan = false)
    (h : art10c_strafbaar f.handeling g = true) : art2a_verboden f = true := by
  cases hh : f.handeling <;> simp_all [art10c_strafbaar, art2a_verboden]

/-- De namen van de lijsten die de bewijzen gebruiken. -/
def hennep : Middel := .substantie (.stof "hennep")
def lachgas : Middel := .substantie (.stof "distikstofmonoxide, lachgas")

theorem hennep_lijstII : lijstII hennep = true := by decide
set_option maxRecDepth 4000 in
theorem hennep_nietLijstI : lijstI hennep = false := by decide
theorem lachgas_lijstII : lijstII lachgas = true := by decide

set_option maxRecDepth 4000 in
/-- Een niet genoemde stof (bijvoorbeeld tabak) valt onder geen van beide lijsten. -/
theorem tabak_geenMiddel : art2_3_middel { middel := .substantie (.stof "tabak") } = false := by
  decide

/-- Het bezit van ten hoogste 30 gram hennep is een overtreding, ook met opzet; van meer een
misdrijf. -/
theorem art11_lid6_overtreding (o : Bool) :
    art13_misdrijf (art11_bepaling .aanwezigHebben true ⟨o, false, true, false, false⟩) = false ∧
    art13_misdrijf (art11_bepaling .aanwezigHebben true ⟨true, false, false, false, false⟩) = true := by
  cases o <;> decide

end Wetgeving.Opiumwet
