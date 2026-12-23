import Basis.Verwijzing
import Wetgeving.Rijk.Opiumwet.H01.Lijsten

/-!
# Opiumwet, art. 1–3 en 10–13: middelen, verboden en strafbepalingen

Bron: BWBR0001941, toestand 12 september 2023 (`BWBR0001941_2023-09-12_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0001941/2024-02-09>

De wet heeft geen hoofdstukken; de artikelen zijn doorlopend genummerd. Alles staat in `H01`.

Keuzes:
* Een substantie heeft de naam uit de tabel (`Regel.naam`): de INN, of anders de andere
  benaming, letterlijk zoals in de lijst. Een zout (art. 1 lid 2) telt als de substantie zelf.
* De generieke groepen onder de tabel van lijst I (esters van ecgonine, derivaten van
  lyserginezuur, isomeren van THC …) vragen scheikundige kennis. Dat een stof tot zo'n groep
  behoort, is een feit: `groepLijstI`.
* Aanwijzing bij ministeriële regeling (art. 3a lid 5) is een feit van het middel. Of op de
  peildatum zo'n regeling gold, is niet onderzocht.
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

/-- Een middel met de aanwijzing van art. 3a lid 5: bij ministeriële regeling, onder art. 2 of
art. 3. -/
structure Waar where
  middel : Middel
  spoedaanwijzingArt2 : Bool := false
  spoedaanwijzingArt3 : Bool := false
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

/-! ## De verboden -/

/-- De handelingen van art. 2 en 3, onder A–D. -/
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
  deriving DecidableEq, Repr

/-- **Art. 2**. -/
@[artikel "2"]
def art2_verboden (f : Feit) : Bool := art2_middel f.waar && !f.toegestaan

/-- **Art. 3**. -/
@[artikel "3"]
def art3_verboden (f : Feit) : Bool := art3_middel f.waar && !f.toegestaan

/-! ## Strafbepalingen (APV 3:7 lid 1 onder i) -/

/-- De strafbepalingen van de wet, met het lid. -/
inductive Strafbepaling where
  | art10 (lid : Nat)
  | art10a
  | art11 (lid : Nat)
  | art11a
  | art11b
  deriving DecidableEq, Repr

/-- De leden die een straf stellen (art. 10 lid 6 en art. 11 leden 5–7 bepalen alleen de maat of
de reikwijdte; art. 13 noemt art. 10 lid 6 en art. 11 lid 5 wel als strafbaar gesteld). -/
def Strafbepaling.bestaat : Strafbepaling → Bool
  | .art10 l => decide (1 ≤ l ∧ l ≤ 6)
  | .art11 l => decide (1 ≤ l ∧ l ≤ 5)
  | _ => true

/-- **Art. 13 leden 1 en 2**: alleen art. 10 lid 1 en art. 11 lid 1 zijn overtredingen; de rest
zijn misdrijven. -/
@[artikel "13"]
def art13_misdrijf : Strafbepaling → Bool
  | .art10 1 | .art11 1 => false
  | _ => true

/-- De strafbepaling die geldt bij overtreding van art. 2 of 3, naar opzet en omvang. -/
structure Schuld where
  opzet : Bool
  /-- Art. 11 lid 3. -/
  beroepOfBedrijf : Bool := false
  /-- Art. 11 lid 6: hennep of hasjiesj van ten hoogste 30 gram. -/
  hennepTot30Gram : Bool := false
  /-- Art. 10 lid 6 en 11 lid 7: een geringe hoeveelheid voor eigen gebruik. -/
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

/-! ## Eigenschappen -/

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
