import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Vergunning
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Slotbepalingen

/-!
# APV 3:12, 3:14 lid 2, 3:19–3:21 en 3:8a leden 4 en 5 — Vergunning, toezicht en bezoekers

Brontekst: `bron/tekst/H3.md`. Of een exploitant of seksinrichting vergund is, volgt uit de verleende
vergunningen (`art3_3_Vergunning`). Wie toezichthouder is, volgt uit APV 6:2.
-/

namespace Wetgeving.APVNissewaard2020.H3

open Wetgeving.APVNissewaard2020
open Wetgeving

/-! Een vergunning van een onbevoegd orgaan telt hier als verleend: 3:14 lid 2, 3:19 en 3:21 vragen alleen of
een vergunning "is verleend". Alleen 3:3 lid 1 eist een vergunning "van het bevoegde bestuursorgaan"; voor
zo'n vergunning regelt 3:9 lid 1 onder b de intrekking. -/

/-- Aan deze exploitant is een vergunning voor een prostitutiebedrijf verleend die op dag `t` van
kracht is. -/
def Vergunningenregister.prostitutiebedrijf (vs : Vergunningenregister) (exploitant : Nat)
    (t : Dag) : Bool :=
  vs.any fun (v, aanvraag, besluit) => v.gegevens.exploitant == exploitant &&
    decide (art3_2_prostitutiebedrijf v.gegevens.activiteit) && v.vanKracht t aanvraag besluit

/-- Voor de seksinrichting op dit adres is een vergunning verleend die op dag `t` van kracht is. -/
def Vergunningenregister.seksinrichting (vs : Vergunningenregister) (adres : Nat) (t : Dag) :
    Bool :=
  vs.any fun (v, aanvraag, besluit) => v.gegevens.inrichting == some adres &&
    v.vanKracht t aanvraag besluit

/-- APV 3:14 lid 2: een prostituee werkt voor of bij een exploitant "aan wie geen vergunning voor een
prostitutiebedrijf is verleend". `exploitant`: voor of bij wie de prostituee werkt; `none`:
zelfstandig. -/
@[artikel "3:14" 2]
def art3_14_lid2_overtreding (vs : Vergunningenregister) (exploitant : Option Nat) (t : Dag) :
    Bool :=
  exploitant.any fun e => !vs.prostitutiebedrijf e t

/-- Een gedraging op, aan of zichtbaar vanaf een openbare plaats, met de feiten voor 3:19. -/
@[artikel "3:19"]
structure art3_19_Gedraging where
  /-- de openbare plaats waarop of waaraan men zich bevindt of vanwaar men zichtbaar is -/
  plaats : H1.Plaats
  /-- het adres van de seksinrichting waarin men zich bevindt -/
  inInrichting : Option Nat := none
  opOfAanPlaats : Bool := false
  zichtbaarVanafPlaats : Bool := false
  houdtZichOpMetKennelijkDoel : Bool := false
  ontuchtKennelijkInKaderVanProstitutie : Bool := false

/-- APV 3:19. -/
@[artikel "3:19"]
def art3_19_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_19_Gedraging) : Bool :=
  decide (H1.art1_1_openbarePlaats g.plaats) &&
    (((g.opOfAanPlaats || g.zichtbaarVanafPlaats) && !g.inInrichting.any (vs.seksinrichting · t) &&
      g.houdtZichOpMetKennelijkDoel) || (g.opOfAanPlaats && g.ontuchtKennelijkInKaderVanProstitutie))

/-- **Achter een raam dat vanaf de straat te zien is, mag het alleen in een vergunde seksinrichting**: in een gewoon huis is het straatprostitutie. -/
theorem art3_19_achterHetRaam (vs : Vergunningenregister) (t : Dag) (p : H1.Plaats) (h : H1.art1_1_openbarePlaats p) (adres : Nat) :
    let g : art3_19_Gedraging := { plaats := p, zichtbaarVanafPlaats := true, houdtZichOpMetKennelijkDoel := true }
    art3_19_overtreding vs t g = true ∧
    art3_19_overtreding vs t { g with inInrichting := some adres } = !vs.seksinrichting adres t := by
  simp [art3_19_overtreding, h]

/-- APV 3:20: een politieambtenaar (art. 2 Politiewet 2012) of een toezichthouder (APV 6:2) mag op dag
`op` bevelen zich onmiddellijk in een bepaalde richting te verwijderen. -/
@[artikel "3:20"]
def art3_20_magVerwijderingsbevelGeven (wie : H6.Persoon) (op : Datum)
    (metOogOpNalevingArt3_19 onmiddellijkInBepaaldeRichting : Bool) : Bool :=
  (Politiewet2012.art2_ambtenaarVanPolitie wie.aanstelling ||
    H6.art6_2_toezichthouder wie ⟨3, 19, .geen⟩ op) &&
    metOogOpNalevingArt3_19 && onmiddellijkInBepaaldeRichting

/-- Het gebruik van de diensten van een prostituee, met de feiten voor 3:21. -/
@[artikel "3:21"]
structure art3_21_Gedraging where
  /-- lid 1: een klant (3:2) verricht seksuele handelingen met de prostituee -/
  seksueleHandelingen : Bool := false
  /-- lid 1: voor of bij wie de prostituee werkt; `none`: zelfstandig -/
  exploitant : Option Nat := none
  /-- lid 1: weet of moet redelijkerwijs vermoeden dat die exploitant geen vergunning heeft -/
  weetOfMoetVermoeden : Bool := false
  /-- lid 2: maakt gebruik van de diensten -/
  gebruiktDiensten : Bool := false
  plaats : H1.Plaats := {}
  opOfAanPlaats : Bool := false
  inAnderePubliekToegankelijkePlaats : Bool := false
  /-- lid 3: het adres van de seksinrichting waarin dat gebeurt -/
  inInrichting : Option Nat := none

/-- APV 3:21 lid 1. -/
@[artikel "3:21" 1]
def art3_21_lid1_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_21_Gedraging) : Bool :=
  g.seksueleHandelingen && art3_14_lid2_overtreding vs g.exploitant t && g.weetOfMoetVermoeden

/-- APV 3:21 leden 2 en 3. De uitzondering voor een vergunde seksinrichting geldt uitsluitend voor het
locatieverbod. -/
@[artikel "3:21" 2]
def art3_21_lid2_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_21_Gedraging) : Bool :=
  g.gebruiktDiensten && !g.inInrichting.any (vs.seksinrichting · t) &&
    ((g.opOfAanPlaats && decide (H1.art1_1_openbarePlaats g.plaats)) ||
      g.inAnderePubliekToegankelijkePlaats)

@[artikel "3:21"]
def art3_21_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_21_Gedraging) : Bool :=
  art3_21_lid1_overtreding vs t g || art3_21_lid2_overtreding vs t g

/-- De klant kan 3:21 lid 1 alleen overtreden als de prostituee 3:14 lid 2 overtreedt. -/
theorem art3_21_lid1_dan_3_14_lid2 (vs : Vergunningenregister) (t : Dag) (g : art3_21_Gedraging)
    (h : art3_21_lid1_overtreding vs t g = true) :
    art3_14_lid2_overtreding vs g.exploitant t = true := by
  simp only [art3_21_lid1_overtreding, Bool.and_eq_true] at h
  exact h.1.2

/-- De escortvergunning van exploitant 1. -/
def voorbeeldRegister : Vergunningenregister :=
  [({ voorbeeldVergunning with
      gegevens := { voorbeeldVergunning.gegevens with activiteit := voorbeeldEscort } }, none, none)]

/-- De vergunning beslist. Werken voor exploitant 1 mag, voor exploitant 2 niet; na het verval op 5
januari 2027, na intrekking, of met alleen een vergunning voor een seksbioscoop ook niet meer voor
exploitant 1. Een vergunning van het onbevoegde college is wel verleend. -/
example :
    let nu := voorbeelddag.nr
    art3_14_lid2_overtreding voorbeeldRegister (some 1) nu = false ∧
    art3_14_lid2_overtreding voorbeeldRegister (some 2) nu = true ∧
    art3_14_lid2_overtreding voorbeeldRegister (some 1) (Datum.nr ⟨2027, 1, 5⟩) = true ∧
    art3_14_lid2_overtreding (voorbeeldRegister.map fun (v, d) =>
      ({ v with ingetrokken := some nu }, d)) (some 1) nu = true ∧
    art3_14_lid2_overtreding (voorbeeldRegister.map fun (v, d) =>
      ({ v with namens := .college }, d)) (some 1) nu = false ∧
    art3_14_lid2_overtreding [(voorbeeldVergunning, none, none)] (some 1) nu = true ∧
    art3_14_lid2_overtreding voorbeeldRegister none nu = false := by decide +kernel

/-- 3:19 en 3:21 lid 3: in de vergunde seksinrichting op adres 0 geldt het verbod niet, in een
onvergunde op adres 5 wel. -/
example :
    let nu := voorbeelddag.nr
    let zichtbaar (i : Nat) :=
      art3_19_overtreding voorbeeldRegister nu { plaats := H1.voorbeeldPlantsoen, inInrichting := some i
                                                 zichtbaarVanafPlaats := true
                                                 houdtZichOpMetKennelijkDoel := true }
    let klant (i : Nat) :=
      art3_21_overtreding voorbeeldRegister nu { gebruiktDiensten := true, inInrichting := some i
                                                 inAnderePubliekToegankelijkePlaats := true }
    zichtbaar 0 = false ∧ zichtbaar 5 = true ∧ klant 0 = false ∧ klant 5 = true := by decide +kernel

/-- 3:20: de politie en een aangewezen ROBT-medewerker mogen het bevel geven, een burger niet en de
ROBT-medewerker niet vóór de aanwijzing van 2 maart 2023. De rijksrecherche is geen toezichthouder
(6:2) maar wel ambtenaar van politie. -/
theorem art3_20_politieOfToezichthouder :
    let mag (p : H6.Persoon) (op : Datum) := art3_20_magVerwijderingsbevelGeven p op true true
    mag { functie := .politie (.politie .politietaak) } voorbeelddag = true ∧
    mag { functie := .politie (.rijksrecherche .politietaak) } voorbeelddag = true ∧
    mag { aanwijzing := some (.bekend .medewerkerROBT) } voorbeelddag = true ∧
    mag { aanwijzing := some (.bekend .medewerkerROBT) } ⟨2023, 3, 1⟩ = false ∧
    mag {} voorbeelddag = false := by decide

/-- APV 3:2 "bezoeker … niet zijnde … de toezichthouders". De APV koppelt die status aan "artikel
Toezichthouders" (6:2) en niet aan een bepaald voorschrift; `voorschrift` is het artikel van
hoofdstuk 3 waarop de aanwezige toeziet. -/
@[artikel "3:2"]
def art3_2_bezoeker (r : Ruimte) (b : Betrokkene) (persoon : H6.Persoon) (voorschrift : H6.ArtId)
    (op : Datum) : Bool :=
  r.seksinrichting && !b.exploitant r.activiteit && !b.beheerder r.activiteit && !b.prostituee &&
    !b.dringendNoodzakelijk && !H6.art6_2_toezichthouder persoon voorschrift op

/-- Wie niets met het bedrijf te maken heeft (een klant) is bezoeker. Een zelfstandig werkende
exploitant, een prostituee en een toezichthouder zijn dat niet. -/
example :
    let bezoeker (b : Betrokkene) (p : H6.Persoon) :=
      art3_2_bezoeker voorbeeldRuimte b p ⟨3, 12, .geen⟩ voorbeelddag
    bezoeker {} {} = true ∧ bezoeker { voorEigenRekeningEnRisico := true } {} = false ∧
    bezoeker {} { functie := .politie (.politie .politietaak) } = false := by decide

theorem art3_2_prostituee_geen_bezoeker (r : Ruimte) (b : Betrokkene) (p : H6.Persoon)
    (v : H6.ArtId) (op : Datum) (h : b.prostituee = true) : art3_2_bezoeker r b p v op = false := by
  simp [art3_2_bezoeker, h]

/-! ## APV 3:12 leden 1 en 2 en 3:8a leden 4 en 5 — Bezoekers in een gesloten seksinrichting -/

/-- Iemand die op moment `op` in een seksinrichting wordt toegelaten of daar verblijft. -/
structure Aanwezige where
  op : Moment
  geboren : Datum
  betrokkene : Betrokkene := {}
  persoon : H6.Persoon := {}

def Aanwezige.bezoeker (a : Aanwezige) (r : Ruimte) (voorschrift : H6.ArtId) : Bool :=
  art3_2_bezoeker r a.betrokkene a.persoon voorschrift a.op.datum

/-- 3:12 lid 1: de exploitant of beheerder heeft de seksinrichting op moment `t` voor bezoekers geopend
terwijl zij gesloten moet zijn. -/
@[artikel "3:12" 1]
def art3_12_lid1_geopend_overtreding (r : Ruimte) (rooster : Option (Moment → Bool)) (t : Moment)
    (openVoorBezoekers : Bool) : Bool :=
  r.seksinrichting && art3_12_gesloten t rooster && openVoorBezoekers

/-- 3:12 lid 1: de exploitant of beheerder laat dan een bezoeker toe of laat die verblijven. -/
@[artikel "3:12" 1]
def art3_12_lid1_overtreding (r : Ruimte) (rooster : Option (Moment → Bool)) (a : Aanwezige)
    (laatToe laatVerblijven : Bool) : Bool :=
  a.bezoeker r ⟨3, 12, .geen⟩ && art3_12_gesloten a.op rooster && (laatToe || laatVerblijven)

/-- 3:12 lid 2: een bezoeker is aanwezig terwijl de seksinrichting gesloten moet zijn. -/
@[artikel "3:12" 2]
def art3_12_lid2_overtreding (r : Ruimte) (rooster : Option (Moment → Bool)) (a : Aanwezige) : Bool :=
  a.bezoeker r ⟨3, 12, .geen⟩ && art3_12_gesloten a.op rooster

/-- Om 2 uur 's nachts mag een klant er niet zijn, om 23 uur wel. De exploitant zelf mag er 's nachts zijn,
en een vergunning met een ander rooster beslist. -/
example :
    let klant (uur : Nat) (h : hm uur 0 < 1440 := by decide) : Aanwezige :=
      { op := ⟨voorbeelddag.nr, hm uur 0, h⟩, geboren := ⟨1990, 1, 1⟩ }
    let mag (a : Aanwezige) (rooster : Option (Moment → Bool)) :=
      !art3_12_lid2_overtreding voorbeeldRuimte rooster a
    mag (klant 2) none = false ∧ mag (klant 23) none = true ∧
    mag { klant 2 with betrokkene := { voorEigenRekeningEnRisico := true } } none = true ∧
    mag (klant 2) (some fun _ => false) = true ∧
    art3_12_lid1_overtreding voorbeeldRuimte none (klant 2) true false = true ∧
    art3_12_lid1_geopend_overtreding voorbeeldRuimte none (klant 2).op true = true := by
  decide +kernel

/-- Een bezoeker die lid 2 overtreedt, maakt dat ook de exploitant die diens verblijf toelaat lid 1
overtreedt. -/
theorem art3_12_lid2_dan_lid1 (r : Ruimte) (rooster : Option (Moment → Bool)) (a : Aanwezige) :
    art3_12_lid1_overtreding r rooster a false true = art3_12_lid2_overtreding r rooster a := by
  simp [art3_12_lid1_overtreding, art3_12_lid2_overtreding]

/-- APV 3:8a lid 4: de exploitant of beheerder laat bezoekers toe of laat ze verblijven terwijl de
sluiting van kracht is. -/
@[artikel "3:8a" 4]
def art3_8a_lid4_overtreding (s : art3_8a_Sluiting) (r : Ruimte) (a : Aanwezige)
    (laatToe laatVerblijven : Bool) : Prop :=
  art3_8a_vanKracht s a.op.tijdstip ∧ a.bezoeker r ⟨3, 8, .a⟩ = true ∧
    (laatToe || laatVerblijven) = true

/-- APV 3:8a lid 5: iemand bezoekt een gesloten seksinrichting of verblijft er als bezoeker. -/
@[artikel "3:8a" 5]
def art3_8a_lid5_overtreding (s : art3_8a_Sluiting) (r : Ruimte) (a : Aanwezige) : Prop :=
  art3_8a_vanKracht s a.op.tijdstip ∧ a.bezoeker r ⟨3, 8, .a⟩ = true

instance (s : art3_8a_Sluiting) (r : Ruimte) (a : Aanwezige) (x y : Bool) :
    Decidable (art3_8a_lid4_overtreding s r a x y) := by
  unfold art3_8a_lid4_overtreding; infer_instance

instance (s : art3_8a_Sluiting) (r : Ruimte) (a : Aanwezige) :
    Decidable (art3_8a_lid5_overtreding s r a) := by
  unfold art3_8a_lid5_overtreding; infer_instance

/-- APV 3:8a lid 2: vóór het aanbrengen van het afschrift is de sluiting niet van kracht, en
dus kan lid 4 of lid 5 dan niet overtreden worden. -/
theorem art3_8a_lid2_niet_voor_aanbrengen (s : art3_8a_Sluiting) (r : Ruimte) (a : Aanwezige)
    (x y : Bool) (h : a.op.tijdstip < s.aangebracht) :
    ¬ art3_8a_lid4_overtreding s r a x y ∧ ¬ art3_8a_lid5_overtreding s r a := by
  constructor <;> (intro ⟨⟨h1, _⟩, _⟩; omega)

/-- Lid 4 en lid 5 gelden in precies dezelfde periode: als een bezoeker lid 5 overtreedt, dan
overtreedt de exploitant die hem binnen laat lid 4. -/
theorem art3_8a_lid5_dan_lid4 (s : art3_8a_Sluiting) (r : Ruimte) (a : Aanwezige) :
    art3_8a_lid5_overtreding s r a ↔ art3_8a_lid4_overtreding s r a true false := by
  simp [art3_8a_lid5_overtreding, art3_8a_lid4_overtreding]

end Wetgeving.APVNissewaard2020.H3
