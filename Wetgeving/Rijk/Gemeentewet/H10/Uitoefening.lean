import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H10.College
import Wetgeving.Rijk.Gemeentewet.H09.Raad

/-!
# Gemeentewet, hoofdstuk X: deelneming, overdracht en verantwoording van het college (art. 160 lid 2 en 3, 165, 166, 168 lid 3 en 169)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Art. 160 lid 1 en 168 lid 1 en 2 staan in `H10/College.lean`, art. 167 naast art. 157 in `H09/Voorstel.lean`.
-/

namespace Wetgeving.Gemeentewet

/-- Art. 160 lid 2, 165 lid 3, 169 lid 4 en 178 lid 4: de raad kreeg een ontwerp en kon wensen en bedenkingen geven. Bindend zijn die
niet. -/
@[artikel "160" 2, artikel "165" 3, artikel "178" 4]
def raadVoorgehangen (ontwerpToegezonden gelegenheidWensenEnBedenkingen : Bool) : Bool :=
  ontwerpToegezonden && gelegenheidWensenEnBedenkingen

/-- Art. 160 lid 2: mag het college een stichting, vennootschap, vereniging of ander privaatrechtelijk lichaam oprichten of erin
deelnemen? Alleen als dat voor het openbaar belang bijzonder aangewezen is, en na voorhang bij de raad. -/
@[artikel "160" 2]
def art160_lid2_magDeelnemen (bijzonderAangewezen ontwerpToegezonden gelegenheidRaad : Bool) : Bool :=
  bijzonderAangewezen && raadVoorgehangen ontwerpToegezonden gelegenheidRaad

/-- Wat het college doet om rechten van de gemeente te bewaren (art. 160 lid 3). -/
@[artikel "160" 3]
inductive Bewaring where
  /-- Een conservatoire maatregel, zoals conservatoir beslag. -/
  | conservatoir
  /-- Wat nodig is om verjaring of verlies van recht of bezit te voorkomen. -/
  | voorkomenVerlies
  deriving DecidableEq, Repr

/-- Art. 160 lid 3: dat doet het college ook voordat over een rechtsgeding is besloten. De raad kan dit niet tegenhouden, anders dan het
geding zelf (lid 1 onder e). -/
@[artikel "160" 3]
def Bewaring.zonderProcesbesluit (_ : Bewaring) : Bool := true

/-- Art. 160 lid 1 onder e: het college besluit te procederen, ook namens de raad; in zaken die de raad aangaan, kan die anders
beslissen. -/
@[artikel "160" 1]
def art160_lid1_e_magProcederen (gaatRaadAan raadBeslistAnders : Bool) : Bool := !(gaatRaadAan && raadBeslistAnders)

/-- Een overdracht aan een bestuurscommissie door college (art. 165) of burgemeester (art. 178). -/
@[artikel "165" 1, artikel "178" 1]
structure Overdracht where
  /-- De commissie is door hetzelfde orgaan ingesteld. -/
  eigenCommissie : Bool
  aardVerzetZich : Bool
  /-- De raad kreeg het ontwerp en kon reageren. -/
  voorgehangen : Bool
  deriving DecidableEq, Repr

/-- Art. 165 lid 1 en 3: mag het college overdragen? Alleen aan een eigen bestuurscommissie; de raad kan daarnaast aan het college
overdragen (art. 156 lid 1). -/
@[artikel "165" 1, artikel "165" 3]
def Overdracht.doorCollege (o : Overdracht) : Bool := o.eigenCommissie && !o.aardVerzetZich && o.voorgehangen

/-- Art. 166: het college kan een in de gemeente dienstdoende ambtenaar van politie machtigen. Anders dan bij de burgemeester (art. 177
lid 2) zijn er geen besluiten uitgezonderd. -/
@[artikel "166"]
def art166_magMachtigen (ambtenaarVanPolitieInGemeente : Bool) : Bool := ambtenaarVanPolitieInGemeente

/-- Art. 168 lid 3: het college kan een gemachtigd lid alle aanwijzingen geven die het nodig vindt. -/
@[artikel "168" 3]
def art168_lid3_magAanwijzen (collegeAchtNodig : Bool) : Bool := collegeAchtNodig

/-! ## Art. 169: verantwoording aan de raad -/

/-- Een vraag om inlichtingen aan het college (art. 169 lid 2 en 3) of de burgemeester (art. 180 lid 2 en 3). -/
@[artikel "169" 2, artikel "169" 3, artikel "180" 2, artikel "180" 3]
inductive Inlichtingenvraag where
  /-- Lid 2: inlichtingen die de raad voor zijn taak nodig heeft. -/
  | nodigVoorTaakRaad
  /-- Lid 3: gevraagd door een of meer leden. -/
  | doorLeden
  deriving DecidableEq, Repr

/-- Art. 169 lid 2 en 3 en 180 lid 2 en 3: moet het worden verstrekt? Op vragen van leden kan het openbaar belang een weigering dragen.
Lid 2 noemt die uitzondering niet. -/
@[artikel "169" 2, artikel "169" 3, artikel "180" 2, artikel "180" 3]
def Inlichtingenvraag.moetVerstrekken (strijdMetOpenbaarBelang : Bool) : Inlichtingenvraag → Bool
  | .nodigVoorTaakRaad => true
  | .doorLeden => !strijdMetOpenbaarBelang

/-- Art. 169 lid 1 en 180 lid 1: wie over welk bestuur verantwoording aflegt aan de raad. Het college als geheel en ieder lid
afzonderlijk, ook de burgemeester; over zijn eigen bestuur alleen de burgemeester. -/
@[artikel "169" 1, artikel "180" 1]
def verantwoordingSchuldig {P : Type} [DecidableEq P] (c : Art34_College P) (overBestuurVanBurgemeester : Bool) (p : P) : Bool :=
  if overBestuurVanBurgemeester then p == c.burgemeester else c.leden.contains p

/-- Het gebruik van een bevoegdheid waarover de raad vooraf moet horen (art. 169 lid 4 en 5). -/
@[artikel "169" 4, artikel "169" 5]
structure Voorgenomen where
  bevoegdheid : Art160_Onderdeel
  /-- De raad vraagt erom. -/
  raadVraagt : Bool
  /-- De uitoefening kan ingrijpende gevolgen hebben voor de gemeente. -/
  ingrijpend : Bool
  /-- Lid 5: er is geen uitstel mogelijk. -/
  geenUitstel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 169 lid 4 en 5: moet de raad vooraf worden ingelicht? Bij onderdeel d, e, f en g, als de raad het vraagt of de gevolgen
ingrijpend zijn. Bij rechtsgedingen en bezwaar- en beroepsprocedures (e) mag dat bij spoed achteraf. Tot 12 februari 2025 noemde lid 5 onderdeel f, de
civiele verdediging. -/
@[artikel "169" 4, artikel "169" 5]
def Voorgenomen.vooraf (v : Voorgenomen) : Bool :=
  v.bevoegdheid ∈ [.d, .e, .f, .g] && (v.raadVraagt || v.ingrijpend) && !(v.bevoegdheid == .e && v.geenUitstel)

/-- Art. 169 lid 4, tweede zin: bij ingrijpende gevolgen wacht het college ook op de wensen en bedenkingen van de raad. -/
@[artikel "169" 4]
def Voorgenomen.magBesluiten (v : Voorgenomen) (ingelicht wensenGevraagd : Bool) : Bool :=
  !v.vooraf || (ingelicht && (!v.ingrijpend || wensenGevraagd))

/-- **Spoed telt alleen bij procederen.** Zo kan een beroepstermijn worden gehaald. Bij elke andere bevoegdheid verandert spoed niets. -/
theorem Voorgenomen.spoedAlleenProcederen (v : Voorgenomen) (h : v.bevoegdheid ≠ .e) :
    { v with geenUitstel := true }.vooraf = v.vooraf ∧ ({ v with bevoegdheid := .e, geenUitstel := true } : Voorgenomen).vooraf = false := by
  have h' : (v.bevoegdheid == .e) = false := by simpa using h
  simp [vooraf, h']

/-- Bij een ingrijpende aankoop helpt spoed niet: de raad gaat voor. -/
example : ({ bevoegdheid := .d, raadVraagt := false, ingrijpend := true, geenUitstel := true } : Voorgenomen).magBesluiten true false =
      false ∧
    ({ bevoegdheid := .e, raadVraagt := false, ingrijpend := true, geenUitstel := true } : Voorgenomen).magBesluiten false false =
      true := by decide

end Wetgeving.Gemeentewet
