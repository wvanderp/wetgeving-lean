import Basis.Verwijzing
import Wetgeving.Rijk.Alcoholwet.H01.Begrippen
import Basis.Tijd
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.Alcoholbesluit.H03.ZedelijkGedrag

/-!
# Alcoholwet, art. 3, 4, 8 en 35: vergunning, paracommercie en ontheffing

Bron en peildatum: zie `Begrippen`. "In enig opzicht van slecht levensgedrag" is een open norm en
dus invoer.
-/

namespace Wetgeving.Alcoholwet

/-! ## Art. 35: ontheffing voor zwak-alcoholhoudende drank -/

/-- Degene onder wiens onmiddellijke leiding wordt verstrekt. -/
structure Leider where
  leeftijd : Nat
  slechtLevensgedrag : Bool := false
  deriving DecidableEq, Repr

/-- Art. 35 lid 1: een ontheffing voor een bijzondere gelegenheid van zeer tijdelijke aard. De
periode loopt van `van` tot en met `totEnMet`. -/
@[artikel "35" 1]
structure Art35_Ontheffing where
  van : Dag
  totEnMet : Dag
  /-- "bijzondere gelegenheid van zeer tijdelijke aard", aangewezen in de beschikking. -/
  bijzondereGelegenheid : Bool := true
  leider : Leider
  deriving DecidableEq, Repr

/-- Art. 35 lid 1: "een aaneengesloten periode van ten hoogste twaalf dagen", onder leiding van
iemand van ten minste 21 jaar die niet van slecht levensgedrag is. -/
@[artikel "35" 1]
def art35_lid1_kanWorden (o : Art35_Ontheffing) : Bool :=
  o.bijzondereGelegenheid && decide (o.van ≤ o.totEnMet) && decide (o.totEnMet < o.van + 12) &&
    decide (21 ≤ o.leider.leeftijd) && !o.leider.slechtLevensgedrag

/-- Art. 35 lid 1: de ontheffing dekt op dag `t` deze verstrekking: alleen zwak-alcoholhoudende
drank. -/
@[artikel "35" 1]
def art35_dekt (o : Art35_Ontheffing) (t : Dag) (v : Verstrekking) : Bool :=
  decide (o.van ≤ t) && decide (t ≤ o.totEnMet) && art1_zwakAlcoholhoudend v.drank

/-- **Koppelpunt APV 2:48 lid 2 onder b**: op dag `t` geldt voor de plaats een ontheffing krachtens
art. 35. -/
@[artikel "35"]
def art35_geldt (o : Option Art35_Ontheffing) (t : Dag) : Bool :=
  o.any fun o => decide (o.van ≤ t) && decide (t ≤ o.totEnMet)

/-- Sterke drank valt nooit onder een ontheffing van art. 35. -/
theorem art35_geenSterkeDrank (o : Art35_Ontheffing) (t : Dag) (v : Verstrekking)
    (h : art1_sterkeDrank v.drank = true) : art35_dekt o t v = false := by
  simp [art35_dekt, art1_zwakAlcoholhoudend, h]

example : art35_lid1_kanWorden ⟨100, 111, true, ⟨21, false⟩⟩ = true ∧
    art35_lid1_kanWorden ⟨100, 112, true, ⟨21, false⟩⟩ = false := by decide

/-! ## Art. 3: vergunningplicht -/

/-- Art. 3 lid 1: de burgemeester verleent de vergunning. -/
@[artikel "3" 1]
def art3_lid1_bevoegd : Gemeentewet.Orgaan := .burgemeester

/-- **Koppelpunt APV 2:38a lid 1 onder c en 2:34c**: voor deze activiteit is een vergunning op grond
van art. 3 vereist: horecabedrijf of slijtersbedrijf, binnen de werkingssfeer van art. 1 lid 3. -/
@[artikel "3"]
def art3_vergunningplichtig (p : Art1_Lid3_Plaats) (vs : List Verstrekking) : Bool :=
  art1_lid3_wetGeldt p && (art1_horecabedrijf vs || art1_slijtersbedrijf vs)

/-- Art. 3 lid 1 met art. 35: verboden zonder vergunning. De ontheffing heft alleen het verbod op
het horecabedrijf op, voor de verstrekkingen die zij dekt. -/
@[artikel "3" 1]
def art3_lid1_overtreding (p : Art1_Lid3_Plaats) (vs : List Verstrekking) (vergunning : Bool)
    (ontheffing : Option Art35_Ontheffing) (t : Dag) : Bool :=
  !vergunning && art3_vergunningplichtig p
    (vs.filter fun v => !(v.terPlaatse && ontheffing.any (art35_dekt · t v)))

/-- Bier schenken tegen betaling op een buurtfeest: verboden zonder ontheffing, toegestaan met. -/
example :
    let bier : Verstrekking := ⟨{ promille := 50 }, false, false, true, true⟩
    art3_lid1_overtreding .elders [bier] false none 100 = true ∧
    art3_lid1_overtreding .elders [bier] false (some ⟨100, 100, true, ⟨30, false⟩⟩) 100 = false := by
  decide

/-- Art. 3 lid 2, 4 lid 6 en 35 lid 6: geen positieve fictieve beschikking. -/
@[artikel "3" 2]
def art3_lid2_lexSilentioPositivo : Bool := false

/-! ## Art. 4: regels voor paracommerciële rechtspersonen -/

/-- Art. 4 lid 3: onderwerpen die de gemeentelijke verordening in elk geval regelt. -/
@[artikel "4" 3]
inductive Art4_Lid3_Onderwerp where
  | schenktijden | persoonlijkeBijeenkomsten | bijeenkomstenVoorBuitenstaanders
  deriving DecidableEq, Repr

@[artikel "4" 3]
def art4_lid3_volledig (geregeld : List Art4_Lid3_Onderwerp) : Bool :=
  [.schenktijden, .persoonlijkeBijeenkomsten, .bijeenkomstenVoorBuitenstaanders].all
    geregeld.contains

/-- Art. 4 lid 4: ontheffing van de regels van APV 2:34b door de burgemeester, voor een bijzondere
gelegenheid van zeer tijdelijke aard en ten hoogste twaalf aaneengesloten dagen. De APV noemt deze
ontheffing niet; zij volgt rechtstreeks uit de wet. -/
@[artikel "4" 4]
def art4_lid4_kanOntheffen (o : Gemeentewet.Orgaan) (bijzondereGelegenheid : Bool)
    (aaneengeslotenDagen : Nat) : Bool :=
  o == .burgemeester && bijzondereGelegenheid && decide (1 ≤ aaneengeslotenDagen) &&
    decide (aaneengeslotenDagen ≤ 12)

/-! ## Art. 8 lid 1 en 2: eisen aan leidinggevenden -/

/-- Art. 8 lid 1: ten minste 21 jaar, niet in enig opzicht van slecht levensgedrag, niet onder
curatele. Bepaal de curatele met `BurgerlijkWetboek.staatOnderCuratele`. Lid 2 staat in
`art8_lid2_voldoet`; lid 3 (sociale hygiëne) is niet uitgewerkt. -/
@[artikel "8" 1]
def art8_lid1_voldoet (l : Leider) (onderCuratele : Bool) : Bool :=
  decide (21 ≤ l.leeftijd) && !l.slechtLevensgedrag && !onderCuratele

/-- Art. 8 lid 6 (sinds 12 februari 2025): wie onmiddellijk leiding geeft in de zaak, is geen "leidinggevende" meer in art. 1. Voor
zo iemand gelden alleen de leeftijd van lid 1 onder a en de sociale hygiëne van lid 3, met inschrijving in het register. -/
@[artikel "8" 6]
def art8_lid6_voldoet (l : Leider) (socialeHygiene : Bool) : Bool := decide (21 ≤ l.leeftijd) && socialeHygiene

/-- **Een bedrijfsleider op de vloer wordt niet meer op levensgedrag getoetst.** Dezelfde persoon kan volgens lid 6 de avond leiden en
volgens lid 1 geen leidinggevende op de vergunning zijn. -/
theorem art8_lid6_levensgedrag (leeftijd : Nat) (c : Bool) (h : 21 ≤ leeftijd) :
    art8_lid6_voldoet ⟨leeftijd, true⟩ true = true ∧ art8_lid1_voldoet ⟨leeftijd, true⟩ c = false := by
  simp [art8_lid6_voldoet, art8_lid1_voldoet, h]

/-- APV 2:28d vraagt 18 jaar; voor een horecabedrijf met alcohol geldt daarnaast 21 jaar. -/
example : art8_lid1_voldoet ⟨19, false⟩ false = false := by decide

/-- Art. 8 lid 2: de verdere eisen aan het zedelijk gedrag, uit hoofdstuk 3 van het Alcoholbesluit. -/
@[artikel "8" 2]
def art8_lid2_voldoet (v : Alcoholbesluit.Verleden) (b : Alcoholbesluit.Art3_3_Besluit) : Bool :=
  Alcoholbesluit.art3_1_voldoet v b

/-- Art. 8 lid 1 en 2 samen, op het moment van het besluit over de vergunning. -/
@[artikel "8"]
def art8_lid1_2_voldoet (l : Leider) (onderCuratele : Bool) (v : Alcoholbesluit.Verleden)
    (b : Alcoholbesluit.Art3_3_Besluit) : Bool :=
  art8_lid1_voldoet l onderCuratele && art8_lid2_voldoet v b

/-- Wie ter beschikking is gesteld, kan geen leidinggevende zijn, ook niet als de burgemeester het
levensgedrag verder niet slecht vindt. -/
example : art8_lid1_2_voldoet ⟨30, false⟩ false { terBeschikkingGesteld := true }
    (.weigering ⟨2024, 2, 9⟩) = false := by decide

/-- **Tbs sluit iemand uit als leidinggevende**, hoe oud die ook is en wat de burgemeester verder van het levensgedrag vindt. Alleen wie aan
gelijkwaardige eisen van een andere staat voldoet, ontkomt eraan (art. 3.1 lid 2 Alcoholbesluit). -/
theorem art8_tbs (l : Leider) (c : Bool) (v : Alcoholbesluit.Verleden) (b : Alcoholbesluit.Art3_3_Besluit)
    (h : v.terBeschikkingGesteld = true) (e : v.gelijkwaardigeEisenElders = false) :
    art8_lid1_2_voldoet l c v b = false := by
  simp [art8_lid1_2_voldoet, art8_lid2_voldoet, Alcoholbesluit.art3_1_voldoet, Alcoholbesluit.art3_2_voldoet, h, e]

/-- **Een ontheffing dekt alleen haar eigen dagen.** Valt een dag buiten de periode, dan is schenken tegen betaling verboden als er
geen vergunning is. -/
theorem art35_buitenPeriode (o : Art35_Ontheffing) (t : Dag) (v : Verstrekking) (h : art35_geldt (some o) t = false)
    (hb : art1_horecabedrijf [v] = true) : art3_lid1_overtreding .elders [v] false (some o) t = true := by
  have : art35_dekt o t v = false := by
    simp only [art35_geldt, Option.any_some] at h
    simp [art35_dekt, h]
  simp [art3_lid1_overtreding, this, art3_vergunningplichtig, art1_lid3_wetGeldt, hb]

end Wetgeving.Alcoholwet
