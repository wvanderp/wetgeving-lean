import Basis.Verwijzing
import Wetgeving.Rijk.Alcoholwet.H01.Begrippen

/-!
# Alcoholwet, art. 13, 20, 25, 45 en 45a: wie mag drank krijgen, hebben en drinken

Bron: BWBR0002458, toestand 12 februari 2025. <https://wetten.overheid.nl/BWBR0002458/2025-02-12>

De wet verbiedt een volwassene nergens te drinken. Zij richt zich tot de verkoper en de zaak (art. 13, 20 en 25), tot wie jonger is
dan achttien (art. 45) en tot de volwassene die zo iemand in het openbaar drank geeft (art. 45a).

"Voor publiek toegankelijke plaatsen" is ruimer dan "openbare plaats" in een APV: ook een café, winkel of station valt eronder. Of een
plaats voor publiek toegankelijk is, is een feit van de zaak.
-/

namespace Wetgeving.Alcoholwet

/-! ## Art. 13 en 25: de zaak -/

/-- Art. 13 lid 1: een horecalokaliteit of terras verstrekt geen drank om elders te gebruiken. Een glas of flesje bier meegeven
mag dus niet. -/
@[artikel "13" 1]
def art13_lid1_verboden (r : Ruimte) (v : Verstrekking) : Bool :=
  (art1_horecalokaliteit r || r.terras) && art1_alcoholhoudend v.drank && !v.terPlaatse

/-- Een ruimte die voor het publiek open is, zoals een winkel, kapper of wachtkamer. -/
@[artikel "25" 2]
structure Art25_Ruimte where
  openVoorPubliek : Bool
  /-- De houder oefent er rechtmatig het horecabedrijf uit. -/
  rechtmatigHorecabedrijf : Bool := false
  /-- Laten proeven in een slijterij (art. 13 lid 2) of een toegestane proeverij (art. 25e). -/
  proeven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 25 lid 2: de houder mag niet toelaten dat er alcohol wordt genuttigd. Het maakt niet uit van wie de drank is of of er
betaald wordt. -/
@[artikel "25" 2]
def art25_lid2_verboden (r : Art25_Ruimte) (d : Drank) : Bool :=
  r.openVoorPubliek && !r.rechtmatigHorecabedrijf && !r.proeven && art1_alcoholhoudend d

/-- **Gratis helpt niet.** Een winkel of kapper mag geen wijn laten drinken, ook geen eigen fles van de klant. Is de zaak dicht voor
het publiek, dan geldt het verbod niet. -/
theorem art25_lid2_zaak (d : Drank) (h : art1_alcoholhoudend d = true) (open_ : Bool) :
    art25_lid2_verboden { openVoorPubliek := open_ } d = open_ := by
  simp [art25_lid2_verboden, h]

/-! ## Art. 20: verkopen -/

/-- Wie de drank krijgt, zoals de verkoper hem ziet. -/
@[artikel "20" 1, artikel "20" 2]
structure Art20_Koper where
  leeftijd : Nat
  /-- Lid 2 onder a: de leeftijd is vastgesteld met een identiteitsbewijs of een andere aangewezen wijze. -/
  gecontroleerd : Bool := false
  /-- Lid 2 onder b (open norm): iemand die onmiskenbaar achttien is. -/
  onmiskenbaarOudGenoeg : Bool := false
  /-- Lid 1, tweede volzin: de drank is kennelijk bestemd voor iemand van wie de leeftijd niet is vastgesteld. -/
  kennelijkVoorAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 20 lid 1 en 2: bedrijfsmatig of tegen betaling verstrekken zonder vastgestelde leeftijd van achttien. -/
@[artikel "20" 1, artikel "20" 2]
def art20_lid1_verboden (k : Art20_Koper) (v : Verstrekking) : Bool :=
  v.bedrijfsmatigOfTegenVergoeding && art1_alcoholhoudend v.drank &&
    (!((k.gecontroleerd && decide (18 ≤ k.leeftijd)) || k.onmiskenbaarOudGenoeg) || k.kennelijkVoorAnder)

/-- **De controle telt, niet de leeftijd.** Ook aan een twintigjarige mag de kassa niets verkopen zolang de leeftijd niet is
vastgesteld en niet onmiskenbaar is. -/
theorem art20_zonderControle (l : Nat) (v : Verstrekking) (hb : v.bedrijfsmatigOfTegenVergoeding = true)
    (hd : art1_alcoholhoudend v.drank = true) : art20_lid1_verboden { leeftijd := l } v = true := by
  simp [art20_lid1_verboden, hb, hd]

/-- Art. 20 lid 4: een kennelijk dronken bezoeker mag niet worden toegelaten in de zaak of op het terras. -/
@[artikel "20" 4]
def art20_lid4_verboden (r : Ruimte) (slijterij kennelijkDronken : Bool) : Bool :=
  (slijterij || art1_horecalokaliteit r || r.terras) && kennelijkDronken

/-! ## Art. 45 en 45a: jonger dan achttien -/

/-- Art. 45 lid 2: wie van zestien of zeventien toch drank bij zich mag hebben, en leerlingen. -/
@[artikel "45" 2]
inductive Art45_Lid2 where
  /-- a: dienst doen in een horecazaak, ook als barvrijwilliger. -/
  | dienstInHoreca
  /-- b: in opdracht van een toezichthouder. -/
  | testkoper
  /-- c: verstrekken in het kader van onderwijs (art. 24 lid 5); hier geldt geen ondergrens. -/
  | onderwijs
  deriving DecidableEq, Repr

@[artikel "45" 2]
def Art45_Lid2.geldt : Art45_Lid2 → (leeftijd : Nat) → Bool
  | .dienstInHoreca, l | .testkoper, l => decide (16 ≤ l) && decide (l < 18)
  | .onderwijs, _ => true

/-- Waar iemand drank bij zich heeft. -/
@[artikel "45" 1]
structure Art45_Plaats where
  publiekToegankelijk : Bool
  /-- Een winkel die drank verkoopt om mee te nemen. Bij de kassa staan met een fles is niet strafbaar. -/
  afhaalverkoop : Bool := false
  deriving DecidableEq, Repr

/-- Art. 45 lid 1: jonger dan achttien en in het openbaar alcohol bij je hebben of klaar hebben om te drinken. Ook een dichte fles
telt. -/
@[artikel "45" 1]
def art45_lid1_verboden (leeftijd : Nat) (p : Art45_Plaats) (d : Drank) (uitzondering : Option Art45_Lid2 := none) : Bool :=
  decide (leeftijd < 18) && p.publiekToegankelijk && !p.afhaalverkoop && art1_alcoholhoudend d &&
    !uitzondering.any (·.geldt leeftijd)

/-- Art. 45a lid 1: een volwassene die in het openbaar, anders dan bedrijfsmatig, drank geeft aan iemand onder de achttien. -/
@[artikel "45a" 1]
def art45a_lid1_verboden (gever ontvanger : Nat) (publiekToegankelijk bedrijfsmatig : Bool) (d : Drank) : Bool :=
  decide (18 ≤ gever) && decide (ontvanger < 18) && publiekToegankelijk && !bedrijfsmatig && art1_alcoholhoudend d

/-- **Thuis geldt geen leeftijdsgrens.** Op een plaats die niet voor publiek toegankelijk is, verbieden art. 45 en 45a niets, welke
leeftijd en drank ook. -/
theorem art45_thuis (l g : Nat) (afhaal b : Bool) (d : Drank) (u : Option Art45_Lid2) :
    art45_lid1_verboden l ⟨false, afhaal⟩ d u = false ∧ art45a_lid1_verboden g l false b d = false := by
  simp [art45_lid1_verboden, art45a_lid1_verboden]

/-- **Achttien is de grens, in het openbaar en voor elke drank met alcohol.** Bier, wijn en sterke drank maken geen verschil. -/
theorem art45_openbaar (l : Nat) (d : Drank) (h : art1_alcoholhoudend d = true) :
    art45_lid1_verboden l ⟨true, false⟩ d = decide (l < 18) ∧
    art45a_lid1_verboden 18 l true false d = decide (l < 18) := by
  simp [art45_lid1_verboden, art45a_lid1_verboden, h]

/-- Geeft een zeventienjarige aan een vriend van zeventien, dan is de ontvanger strafbaar en de gever niet op grond van art. 45a. De
gever had de drank wel zelf bij zich en overtreedt dus art. 45. -/
theorem art45a_jongeGever (g l : Nat) (h : g < 18) (d : Drank) (hd : art1_alcoholhoudend d = true) :
    art45a_lid1_verboden g l true false d = false ∧ art45_lid1_verboden g ⟨true, false⟩ d = true := by
  have : ¬ 18 ≤ g := by omega
  simp [art45_lid1_verboden, art45a_lid1_verboden, h, hd, this]

end Wetgeving.Alcoholwet
