import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Kieswet.HE.Stembureaus
import Wetgeving.Rijk.Kieswet.HP.Kandidaten
import Wetgeving.Rijk.Kieswet.HV.Opvolging
import Wetgeving.Rijk.Waterschapswet.H02.Reglement

/-!
# Waterschapswet, hoofdstuk IV: wie in het algemeen bestuur zitten (art. 12–14, 26, 28 en 29)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

De ingezetenen kiezen hun vertegenwoordigers volgens de Kieswet. De vier "geborgde zetels" gaan naar organisaties die in het reglement zijn aangewezen. Sinds 17 december 2022 heeft het
bedrijfsleven geen geborgde zetel meer (Stb. 2022, 517).
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 12 en 13: categorieën en zetels -/

/-- De belanghebbenden die in het algemeen bestuur zijn vertegenwoordigd (art. 12 lid 1 en 2). -/
@[artikel "12" 1, artikel "12" 2]
inductive Categorie where
  /-- a. -/
  | ingezetenen
  /-- b: eigenaren, bezitters en beperkt gerechtigden van ongebouwde grond die geen natuurterrein is. -/
  | ongebouwd
  /-- c: idem van natuurterreinen. -/
  | natuur
  deriving DecidableEq, Repr

/-- Art. 13 lid 1: een aantal leden dat het reglement kan vaststellen: ten minste achttien en ten hoogste dertig. -/
@[artikel "13" 1]
def art13_aantalMag (leden : Nat) : Bool := decide (18 ≤ leden) && decide (leden ≤ 30)

/-- Art. 13 lid 1 en 2: de zetels per categorie: twee voor de grondeigenaren, twee voor de natuur en de rest voor de ingezetenen. -/
@[artikel "13" 1, artikel "13" 2]
def Categorie.zetels (leden : Nat) : Categorie → Nat
  | .ongebouwd | .natuur => 2
  | .ingezetenen => leden - 4

/-- **De ingezetenen hebben altijd ruim driekwart van de zetels**: veertien tot zesentwintig. De vier geborgde zetels kunnen nooit een besluit tegenhouden waar alle gekozen leden voor zijn. -/
theorem zetels_verdeling (n : Nat) (h : art13_aantalMag n = true) : Categorie.ingezetenen.zetels n + Categorie.ongebouwd.zetels n + Categorie.natuur.zetels n = n ∧ 14 ≤ Categorie.ingezetenen.zetels n ∧
    Categorie.ingezetenen.zetels n ≤ 26 ∧ 3 * n < 4 * Categorie.ingezetenen.zetels n + n / 3 := by
  simp only [art13_aantalMag, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Categorie.zetels]; omega

/-- Zeventien en eenendertig leden kunnen niet; elk aantal ertussen wel, ook een even aantal. Raad en provinciale staten zijn altijd oneven. -/
theorem art13_grenzen : (List.range 40).filter art13_aantalMag = [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] := by decide

/-! ## De verkiezing van de ingezetenen (Kieswet) -/

/-- Hoeveel zetels elke lijst krijgt: de verkiezing gaat over de zetels van de ingezetenen (art. A 1 en C 4 Kieswet), niet over alle leden. -/
@[artikel "12" 2, artikel "13" 1]
def verkiezingsuitslag (leden : Nat) (lijsten : List Kieswet.Lijst) (lot : Nat → Nat := id) : List Nat := Kieswet.zetelverdeling .algemeenBestuur (Categorie.ingezetenen.zetels leden) lijsten lot

/-- **Of een waterschap 22 of 23 bestuursleden heeft, bepaalt hoe de restzetels worden verdeeld.** Tot en met 22 leden zijn er minder dan negentien te kiezen: dan gelden de grootste overschotten, met een drempel van driekwart
van de kiesdeler (art. P 8 Kieswet). Vanaf 23 gelden de grootste gemiddelden (art. P 7), en die zijn gunstiger voor grote lijsten. -/
theorem verkiezing_stelsel (n : Nat) (h : art13_aantalMag n = true) : (Kieswet.stelselVoor .algemeenBestuur (Categorie.ingezetenen.zetels n) = .overschotten true true ↔ n ≤ 22) ∧
    (Kieswet.stelselVoor .algemeenBestuur (Categorie.ingezetenen.zetels n) = .gemiddelden false ↔ 23 ≤ n) := by
  have alle : ∀ m ∈ (List.range 40).filter art13_aantalMag, (Kieswet.stelselVoor .algemeenBestuur (Categorie.ingezetenen.zetels m) = .overschotten true true ↔ m ≤ 22) ∧
      (Kieswet.stelselVoor .algemeenBestuur (Categorie.ingezetenen.zetels m) = .gemiddelden false ↔ 23 ≤ m) := by decide
  refine alle n (List.mem_filter.mpr ⟨List.mem_range.mpr ?_, h⟩)
  simp only [art13_aantalMag, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Dezelfde stemmen, een ander bestuur: met 22 leden krijgt de kleine derde lijst een restzetel op haar overschot; bij 23 leden gaat de extra zetel naar de grootste. -/
theorem verkiezing_voorbeeld : verkiezingsuitslag 22 [⟨9000, 30⟩, ⟨7100, 30⟩, ⟨1900, 30⟩] = [9, 7, 2] ∧ verkiezingsuitslag 23 [⟨9000, 30⟩, ⟨7100, 30⟩, ⟨1900, 30⟩] = [10, 7, 2] := by decide +kernel

/-- **Alleen in een klein algemeen bestuur gaat een lege zetel naar een andere lijst** als de eigen lijst is uitgeput (art. W 4 Kieswet): tot en met 22 leden. Daarboven blijft de zetel leeg. -/
theorem opvolging_legeZetel (n : Nat) (h : art13_aantalMag n = true) : Kieswet.art_W4_lid1_andereLijst .algemeenBestuur (Categorie.ingezetenen.zetels n) true = decide (n ≤ 22) := by
  simp only [art13_aantalMag, Bool.and_eq_true, decide_eq_true_eq] at h
  have : (n - 4 < 19) ↔ n ≤ 22 := by omega
  simp only [Kieswet.art_W4_lid1_andereLijst, Categorie.zetels, this]
  cases decide (n ≤ 22) <;> rfl

/-! ## Art. 14: de geborgde zetels -/

/-- Hoe iemand in het algemeen bestuur komt. -/
@[artikel "14" 1]
inductive Toegang where
  /-- Verkiezing volgens de Kieswet. -/
  | verkiezing
  /-- Benoeming door een organisatie die in het reglement is aangewezen. -/
  | benoemingDoorOrganisatie
  deriving DecidableEq, Repr

/-- Art. 12 lid 2 en 14 lid 1. -/
@[artikel "12" 2, artikel "14" 1]
def Categorie.toegang : Categorie → Toegang
  | .ingezetenen => .verkiezing
  | .ongebouwd | .natuur => .benoemingDoorOrganisatie

/-- De benoeming in een geborgde zetel (art. 14). -/
@[artikel "14" 1, artikel "14" 2]
structure GeborgdeBenoeming where
  /-- Lid 1: het aantal organisaties dat het reglement voor deze categorie aanwijst. -/
  organisaties : Nat
  /-- Lid 1: het reglement zegt hoe meer organisaties samen tot een benoeming komen. -/
  wijzeInReglement : Bool
  /-- Lid 1: de benoemende organisatie is aangewezen. -/
  doorAangewezen : Bool
  /-- Lid 2: er is tijdig een regeling over selectie en benoeming, die aan het waterschapsbestuur is gezonden. -/
  regelingToegezonden : Bool
  /-- Lid 2: het waterschapsbestuur maakte de regeling bekend. -/
  regelingBekend : Bool
  deriving DecidableEq, Repr

/-- Art. 14: is de benoeming volgens wet en reglement gedaan? -/
@[artikel "14" 1, artikel "14" 2]
def GeborgdeBenoeming.inOrde (g : GeborgdeBenoeming) : Bool := g.doorAangewezen && decide (1 ≤ g.organisaties) && (g.organisaties == 1 || g.wijzeInReglement) && g.regelingToegezonden && g.regelingBekend

/-- **Voor een geborgde zetel wordt niet gestemd, maar hoe de organisatie kiest moet ieder kunnen lezen.** Eén organisatie heeft geen verdeelregel nodig, twee wel. -/
theorem geborgd_elkeEis (w d t b : Bool) (c : Categorie) : (GeborgdeBenoeming.mk 1 w d t b).inOrde = (d && t && b) ∧ (GeborgdeBenoeming.mk 2 w d t b).inOrde = (w && d && t && b) ∧ (GeborgdeBenoeming.mk 0 true true true true).inOrde = false ∧
    (c.toegang = .verkiezing ↔ c = .ingezetenen) := by cases w <;> cases d <;> cases t <;> cases b <;> cases c <;> decide

/-! ## Art. 26, 28 en 29: een nieuw waterschap -/

/-- Een verandering die voor § 4 telt als instelling van het ene en opheffing van het andere waterschap (art. 26). -/
@[artikel "26" 1, artikel "26" 2]
inductive Gebiedswijziging where
  | nieuwWaterschap | opgehevenWaterschap
  /-- Een gedeelte van het gebied gaat naar een ander waterschap. -/
  | overgangGedeelte (aanmerkelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 26: gelden de regels van § 4? Bij de overgang van een deel alleen als het "aanmerkelijk" is (oordeel). -/
@[artikel "26" 1, artikel "26" 2]
def Gebiedswijziging.paragraaf4Geldt : Gebiedswijziging → Bool
  | .nieuwWaterschap | .opgehevenWaterschap => true
  | .overgangGedeelte aanmerkelijk => aanmerkelijk

/-- Een bevoegdheid die tijdens de voorbereiding bij het aangewezen waterschap ligt (art. 28 lid 2). -/
@[artikel "28" 2]
inductive Voorbereidingstaak where
  /-- Het bureau aanwijzen en benoemen dat de uitslag vaststelt. -/
  | bureau
  /-- Art. V 4 Kieswet: geloofsbrieven onderzoeken. -/
  | geloofsbrieven
  /-- Art. V 4a Kieswet: tot een nieuwe stemopneming besluiten. -/
  | nieuweStemopneming
  /-- Art. 19 lid 1: over de toelating van een benoemde voor een geborgde zetel beslissen. -/
  | toelatingGeborgd
  deriving DecidableEq, Repr

/-- Art. 28 lid 1–3: welk orgaan van het aangewezen waterschap de taak uitvoert. Overige medewerking (lid 3) geeft het gelijknamige orgaan. -/
@[artikel "28" 1, artikel "28" 2, artikel "28" 3]
def Voorbereidingstaak.orgaan : Voorbereidingstaak → Orgaan
  | .bureau => .dagelijksBestuur
  | .geloofsbrieven | .nieuweStemopneming | .toelatingGeborgd => .algemeenBestuur

/-- Art. 28 lid 2: het artikel van de Kieswet dat de tekst voor de bevoegdheid over het bureau noemt. -/
@[artikel "28" 2]
def art28_lid2_kieswetartikel : String := "E 13"

/-- Het bureau dat elk van deze artikelen van de Kieswet nu regelt, met het orgaan waarvoor het werkt. -/
@[artikel "28" 2]
def kieswetbureau (artikel : String) : Option (Kieswet.Bureau × Kieswet.Vertegenwoordiging) :=
  if artikel == "E 13" then some (.nationaalBrief, .tweedeKamer) else if artikel == "E 18" then some (.centraal, .algemeenBestuur) else none

/-- **Art. 28 lid 2 verwijst naar het verkeerde bureau.** Art. E 13 Kieswet gaat sinds 1 januari 2026 (Stb. 2025, 271) over het nationaal briefstembureau voor de Tweede Kamer, dat Den Haag benoemt. Bedoeld is art. E 18: het centraal stembureau van het
waterschap. Beide hebben vijf leden, maar alleen dat van art. E 18 is van het waterschap. -/
@[verkeerdeVerwijzing in "28" lid 2, staat Kieswet "E 13" lid 1 en Kieswet "E 13" lid 3, bedoeld Kieswet "E 18"]
theorem art28_lid2_verkeerdBureau : kieswetbureau art28_lid2_kieswetartikel = some (.nationaalBrief, .tweedeKamer) ∧ kieswetbureau "E 18" = some (.centraal, .algemeenBestuur) ∧
    Kieswet.Bureau.centraal.aantallen .algemeenBestuur = some [5] ∧ Kieswet.art_E15_centraalStembureau .algemeenBestuur = .waterschap ∧ Voorbereidingstaak.bureau.orgaan = .dagelijksBestuur ∧
    [Voorbereidingstaak.geloofsbrieven, .nieuweStemopneming, .toelatingGeborgd].map (·.orgaan) = [.algemeenBestuur, .algemeenBestuur, .algemeenBestuur] ∧ (Gebiedswijziging.overgangGedeelte false).paragraaf4Geldt = false ∧
    [Gebiedswijziging.nieuwWaterschap, .opgehevenWaterschap, .overgangGedeelte true].all (·.paragraaf4Geldt) = true := by decide

/-- De bijdrage van een waterschap dat opgaat in het nieuwe (art. 29 lid 2). -/
@[artikel "29" 2]
structure OpTeHeffen where
  /-- Kiesgerechtigde ingezetenen bij de laatste verkiezing. -/
  kiesgerechtigden : Nat
  /-- De uitslag van die verkiezing. -/
  uitslag : List Kieswet.Lijst
  deriving DecidableEq, Repr

/-- Art. 29 lid 2: de zetels per op te heffen waterschap "naar rato" van het aantal kiesgerechtigden. Interpretatiekeuze: de tekst zegt niet hoe wordt afgerond; hier gaan de restzetels naar de grootste overschotten, zoals binnen een
lijstengroep (art. P 12 Kieswet). -/
@[artikel "29" 1, artikel "29" 2]
def art29_perWaterschap (leden : Nat) (oud : List OpTeHeffen) : List Nat := Kieswet.art_P12_P13_binnenGroep (Categorie.ingezetenen.zetels leden) (oud.map fun o => ⟨o.kiesgerechtigden, leden⟩)

/-- Art. 29 lid 2: het eerste bestuur zonder nieuwe verkiezing: per oud waterschap worden zijn zetels verdeeld volgens de laatste uitslag. -/
@[artikel "29" 2]
def art29_eersteBestuur (leden : Nat) (oud : List OpTeHeffen) : List (List Nat) := (art29_perWaterschap leden oud).zipWith (fun n o => Kieswet.zetelverdeling .algemeenBestuur n o.uitslag) oud

/-- **Na een fusie zit het eerste bestuur er zonder nieuwe verkiezing.** Een waterschap met drie keer zoveel kiezers levert drie keer zoveel zetels, ook als er minder mensen stemden. -/
theorem art29_fusie : art29_perWaterschap 24 [⟨900000, []⟩, ⟨300000, []⟩] = [15, 5] ∧ art29_eersteBestuur 24 [⟨900000, [⟨200000, 30⟩, ⟨100000, 30⟩]⟩, ⟨300000, [⟨120000, 30⟩, ⟨80000, 30⟩]⟩] = [[10, 5], [3, 2]] := by decide +kernel

/-- Art. 29 lid 3: de dag waarop het eerste bestuur aftreedt: aan het eind van de zittingsperiode van art. C 4 Kieswet, of eerder bij opheffing. -/
@[artikel "29" 3]
def art29_aftreden (jaar : Nat) (opheffing : Option Dag) : Dag := (opheffing.map (min (Kieswet.art_C1_lid2_aftreden jaar))).getD (Kieswet.art_C1_lid2_aftreden jaar)

/-- Art. 29 lid 4: is de waarnemend voorzitter op tijd benoemd? Door de commissaris van de Koning, uiterlijk een maand voor de beoogde datum van instelling. -/
@[artikel "29" 4]
def art29_lid4_tijdig (doorCommissaris : Bool) (benoeming instelling : Dag) : Bool := doorCommissaris && decide (Kalender.maandenLater benoeming 1 ≤ instelling)

/-- Het eerste bestuur maakt de lopende periode af, en op nieuwjaarsdag beginnen betekent dat er op 1 december een waarnemend voorzitter is. -/
theorem art29_begin (c : Bool) (d : Dag) : art29_aftreden 2027 none = Datum.nr ⟨2027, 3, 31⟩ ∧ art29_aftreden 2027 (some (Datum.nr ⟨2027, 1, 1⟩)) = Datum.nr ⟨2027, 1, 1⟩ ∧ art29_aftreden 2027 (some (Datum.nr ⟨2028, 1, 1⟩)) = Datum.nr ⟨2027, 3, 31⟩ ∧
    art29_lid4_tijdig c (Datum.nr ⟨2026, 12, 1⟩) (Datum.nr ⟨2027, 1, 1⟩) = c ∧ art29_lid4_tijdig true (Datum.nr ⟨2026, 12, 2⟩) (Datum.nr ⟨2027, 1, 1⟩) = false ∧ (∀ t, Voorbereidingstaak.orgaan t = .voorzitter → d = d + 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by cases c <;> decide +kernel, by decide +kernel, fun t h => by cases t <;> cases h⟩

end Wetgeving.Waterschapswet
