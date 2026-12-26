import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Boete
import Wetgeving.Rijk.Wegenverkeerswet1994.H01ba.Erkenningen

/-!
# Wegenverkeerswet 1994: handhaving bij erkenningen (art. 169a lid 2, 174d en 177 lid 3)

Bron: BWBR0006622, toestand 1 september 2026. Deze bepalingen gelden sinds 1 januari 2026 (Stb. 2023, 195).
<https://wetten.overheid.nl/BWBR0006622/2026-09-01>

Wie ten onrechte doet alsof hij een erkenning heeft (art. 4aui), kan een boete van de RDW krijgen of door de strafrechter worden
gestraft. Niet allebei: dat regelt art. 5:44 van de Awb.
-/

namespace Wetgeving.Wegenverkeerswet1994

open WetboekVanStrafrecht (Boetecategorie Strafbedreiging art23_lid4_bedrag art23_lid7_maximum)

/-- Wie de overtreding begaat (art. 174d lid 3 en 4). -/
@[artikel "174d" 3, artikel "174d" 4]
inductive Beboete where
  /-- Lid 3 onder a en lid 4 onder a: een mens zonder onderneming, of een bevoegde persoon zoals een keurmeester. -/
  | mens
  /-- Lid 3 onder b en lid 4 onder b: een mens met een onderneming. -/
  | ondernemer
  /-- Lid 3 onder c en lid 4 onder c. -/
  | rechtspersoon
  deriving DecidableEq, Repr

/-- De overtredingen van art. 174d lid 1 en 2. -/
@[artikel "174d" 1, artikel "174d" 2]
inductive Erkenningsovertreding where
  /-- Lid 1: art. 4aui, doen alsof. -/
  | doenAlsof
  /-- Lid 1: art. 5:20 lid 1 Awb, niet meewerken met de toezichthouder. -/
  | nietMeewerken
  /-- Lid 2: een voorwaarde voor het behoud van een erkenning of bevoegdheid. `beboetbaar`: het voorschrift noemt overtreding
  uitdrukkelijk een beboetbaar feit. -/
  | voorwaarde (beboetbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 174d lid 1 en 2: de RDW kan een boete opleggen. -/
@[artikel "174d" 1, artikel "174d" 2]
def Erkenningsovertreding.beboetbaar : Erkenningsovertreding → Bool
  | .doenAlsof | .nietMeewerken => true
  | .voorwaarde b => b

/-- Doen alsof is altijd beboetbaar. Een voorwaarde overtreden is dat alleen als het voorschrift het zegt; zonder zo'n aanmerking kan
de RDW wel intrekken (art. 4auh lid 6), maar niet beboeten. -/
theorem art174d_lid2_uitdrukkelijk (b : Bool) :
    Erkenningsovertreding.doenAlsof.beboetbaar = true ∧ (Erkenningsovertreding.voorwaarde b).beboetbaar = b ∧
      art4auh_lid6_mogelijk true false true = true := ⟨rfl, rfl, rfl⟩

/-- Art. 174d lid 3–5: de categorie van art. 23 lid 4 Sr die de hoogste boete geeft. -/
@[artikel "174d" 3, artikel "174d" 4, artikel "174d" 5]
def art174d_categorie : Erkenningsovertreding → Beboete → Boetecategorie
  | .nietMeewerken, _ => .tweede
  | _, .mens => .derde
  | _, .ondernemer => .vierde
  | _, .rechtspersoon => .vijfde

/-- Art. 174d lid 6: er is twee keer eerder voor hetzelfde feit een boete opgelegd die onherroepelijk is. Interpretatiekeuze: elk
feit ligt ten hoogste 24 maanden na de boete ervoor, en alles valt binnen 48 maanden. Moesten beide boetes binnen 24 maanden vóór het
nieuwe feit liggen, dan voegden de 48 maanden niets toe. `eerste` en `tweede` zijn de dagen van de onherroepelijke boetes. -/
@[artikel "174d" 6]
def art174d_lid6_herhaling (eerste tweede feit : Dag) : Bool :=
  decide (eerste ≤ tweede) && decide (tweede ≤ Kalender.maandenLater eerste 24) && decide (tweede ≤ feit) &&
    decide (feit ≤ Kalender.maandenLater tweede 24) && decide (feit ≤ Kalender.maandenLater eerste 48)

/-- Art. 174d lid 3–6: de hoogste boete in euro's, bij herhaling "met maximaal 50%" verhoogd. -/
@[artikel "174d" 3, artikel "174d" 4, artikel "174d" 5, artikel "174d" 6]
def art174d_maximum (o : Erkenningsovertreding) (b : Beboete) (herhaling : Bool) : Nat :=
  let m := art23_lid4_bedrag (art174d_categorie o b)
  if herhaling then m + m / 2 else m

/-- De bedragen van 2026 voor wie doet alsof: € 11.000 voor een mens, € 27.500 voor een ondernemer en € 110.000 voor een
rechtspersoon. Bij herhaling is dat voor een rechtspersoon € 165.000. -/
theorem art174d_bedragen :
    art174d_maximum .doenAlsof .mens false = 11000 ∧ art174d_maximum .doenAlsof .ondernemer false = 27500 ∧
      art174d_maximum .doenAlsof .rechtspersoon false = 110000 ∧ art174d_maximum .doenAlsof .rechtspersoon true = 165000 ∧
      art174d_maximum .nietMeewerken .rechtspersoon false = 5500 := by decide

set_option maxRecDepth 8000 in
/-- Boetes in januari 2027 en december 2028 en een nieuw feit in november 2030: de verhoging kan. In februari 2031 is het te laat. -/
theorem art174d_lid6_keten :
    art174d_lid6_herhaling (Datum.nr ⟨2027, 1, 10⟩) (Datum.nr ⟨2028, 12, 10⟩) (Datum.nr ⟨2030, 11, 10⟩) = true ∧
      art174d_lid6_herhaling (Datum.nr ⟨2027, 1, 10⟩) (Datum.nr ⟨2028, 12, 10⟩) (Datum.nr ⟨2031, 2, 10⟩) = false := by decide

/-- Elke boete van art. 174d valt onder de zwaardere procedure van art. 5:53 Awb: met een rapport en een zienswijze. -/
theorem art174d_zwareProcedure (o : Erkenningsovertreding) (b : Beboete) (h : Bool) :
    Awb.art5_53_geldt (art174d_maximum o b h) = true := by
  rcases o with _ | _ | o <;> cases b <;> cases h <;> (try cases o) <;> decide

/-- Art. 177 lid 3: "Overtreding van artikel 4aui wordt gestraft met geldboete van de derde categorie." -/
@[artikel "177" 3]
def art177_lid3_straf : Strafbedreiging := { geldboete := .categorie .derde }

/-- **De RDW kan zwaarder straffen dan de rechter.** De strafrechter kan een rechtspersoon die doet alsof hoogstens de naast hogere
categorie opleggen (art. 23 lid 7 Sr), € 27.500. De RDW kan voor hetzelfde feit tot € 110.000 gaan. -/
theorem art174d_hogerDanStraf (omzet : Nat) :
    art177_lid3_straf.geldboete = .categorie .derde ∧
      art23_lid7_maximum .derde false omzet < art174d_maximum .doenAlsof .rechtspersoon false := by
  constructor
  · rfl
  · simp [art23_lid7_maximum, Boetecategorie.volgende, art23_lid4_bedrag, art174d_maximum, art174d_categorie]

/-- Omdat doen alsof ook een strafbaar feit is, moet de RDW de zaak eerst aan de officier van justitie voorleggen, tenzij is
afgesproken dat dit niet hoeft (art. 5:44 Awb). Zonder voorlegging geen boete. -/
theorem art174d_eerstNaarOfficier (nu : Dag) (s : Awb.Art5_44_Strafrecht)
    (h : s.strafbaarFeit = (art177_lid3_straf.geldboete != .geen)) (hv : s.voorleggingHoeftNiet = false) (hn : s.voorgelegd = none) :
    s.vrij nu = false := by
  have h' : s.strafbaarFeit = true := by rw [h]; rfl
  simp [Awb.Art5_44_Strafrecht.vrij, Awb.Art5_44_Strafrecht.moetVoorleggen, Awb.Art5_44_Strafrecht.bevoegdVanaf, h', hv, hn]

/-- Art. 169a lid 2: de RDW kan een last onder bestuursdwang opleggen tegen wie doet alsof. Voor voorwaarden bij een erkenning of
bevoegdheid kan dat alleen "voor zover dat bij of krachtens algemene maatregel van bestuur is bepaald". -/
@[artikel "169a" 2]
def art169a_lid2_lastMogelijk (o : Erkenningsovertreding) (bijAmvbBepaald : Bool) : Bool :=
  match o with
  | .doenAlsof => true
  | .voorwaarde _ => bijAmvbBepaald
  | .nietMeewerken => false

/-- Wie niet meewerkt, kan toch een last krijgen, maar dan op grond van art. 5:20 lid 3 van de Awb zelf. -/
theorem art169a_nietMeewerken (b : Bool) :
    art169a_lid2_lastMogelijk .nietMeewerken b = false ∧ Awb.art5_20_lid3_lastMogelijk true true false = true := by
  cases b <;> decide

end Wetgeving.Wegenverkeerswet1994
