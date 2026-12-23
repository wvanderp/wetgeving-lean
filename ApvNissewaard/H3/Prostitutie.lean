import ApvNissewaard.H3.Vergunning
import ApvNissewaard.H6.Slotbepalingen

/-!
# APV 3:14 lid 2 en 3:19–3:21 — Regels die van de vergunning afhangen

Brontekst: `bron/tekst/H3.md`. Of een exploitant of seksinrichting vergund is, volgt uit de verleende
vergunningen (`art3_3_Vergunning`). Wie toezichthouder is, volgt uit APV 6:2.
-/

namespace Apv.H3

open Apv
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
def art3_14_lid2_overtreding (vs : Vergunningenregister) (exploitant : Option Nat) (t : Dag) :
    Bool :=
  exploitant.any fun e => !vs.prostitutiebedrijf e t

/-- Een gedraging op, aan of zichtbaar vanaf een openbare plaats, met de feiten voor 3:19. -/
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
def art3_19_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_19_Gedraging) : Bool :=
  decide (H1.art1_1_openbarePlaats g.plaats) &&
    (((g.opOfAanPlaats || g.zichtbaarVanafPlaats) && !g.inInrichting.any (vs.seksinrichting · t) &&
      g.houdtZichOpMetKennelijkDoel) || (g.opOfAanPlaats && g.ontuchtKennelijkInKaderVanProstitutie))

/-- APV 3:20: een politieambtenaar (art. 2 Politiewet 2012) of een toezichthouder (APV 6:2) mag op dag
`op` bevelen zich onmiddellijk in een bepaalde richting te verwijderen. -/
def art3_20_magVerwijderingsbevelGeven (wie : H6.Persoon) (op : Datum)
    (metOogOpNalevingArt3_19 onmiddellijkInBepaaldeRichting : Bool) : Bool :=
  (Politiewet2012.art2_ambtenaarVanPolitie wie.aanstelling ||
    H6.art6_2_toezichthouder wie ⟨3, 19, .geen⟩ op) &&
    metOogOpNalevingArt3_19 && onmiddellijkInBepaaldeRichting

/-- Het gebruik van de diensten van een prostituee, met de feiten voor 3:21. -/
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
def art3_21_lid1_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_21_Gedraging) : Bool :=
  g.seksueleHandelingen && art3_14_lid2_overtreding vs g.exploitant t && g.weetOfMoetVermoeden

/-- APV 3:21 leden 2 en 3. De uitzondering voor een vergunde seksinrichting geldt uitsluitend voor het
locatieverbod. -/
def art3_21_lid2_overtreding (vs : Vergunningenregister) (t : Dag) (g : art3_21_Gedraging) : Bool :=
  g.gebruiktDiensten && !g.inInrichting.any (vs.seksinrichting · t) &&
    ((g.opOfAanPlaats && decide (H1.art1_1_openbarePlaats g.plaats)) ||
      g.inAnderePubliekToegankelijkePlaats)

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
    let nu := peildatum.nr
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
    let nu := peildatum.nr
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
example :
    let mag (p : H6.Persoon) (op : Datum) := art3_20_magVerwijderingsbevelGeven p op true true
    mag { functie := .politie (.politie .politietaak) } peildatum = true ∧
    mag { functie := .politie (.rijksrecherche .politietaak) } peildatum = true ∧
    mag { aanwijzing := some (.bekend .medewerkerROBT) } peildatum = true ∧
    mag { aanwijzing := some (.bekend .medewerkerROBT) } ⟨2023, 3, 1⟩ = false ∧
    mag {} peildatum = false := by decide

/-- APV 3:2 "bezoeker … niet zijnde … de toezichthouders". De APV koppelt die status aan "artikel
Toezichthouders" (6:2) en niet aan een bepaald voorschrift; `voorschrift` is het artikel van
hoofdstuk 3 waarop de aanwezige toeziet. -/
def art3_2_bezoeker (aanwezigInSeksinrichting : Bool) (rollen : List Rol) (persoon : H6.Persoon)
    (voorschrift : H6.ArtId) (op : Datum) : Bool :=
  aanwezigInSeksinrichting && !rollen.any (fun
    | .klant | .overig => false
    | _ => true) && !H6.art6_2_toezichthouder persoon voorschrift op

/-- Rollen kunnen samenvallen, bijvoorbeeld bij een zelfstandig werkende exploitant. Een klant is
bezoeker; een prostituee en een toezichthouder zijn dat niet. -/
example :
    let bezoeker (r : List Rol) (p : H6.Persoon) := art3_2_bezoeker true r p ⟨3, 12, .geen⟩ peildatum
    bezoeker [.klant] {} = true ∧ bezoeker [.exploitant, .klant] {} = false ∧
    bezoeker [.overig] { functie := .politie (.politie .politietaak) } = false := by decide

theorem art3_2_prostituee_geen_bezoeker (a : Bool) (p : H6.Persoon) (v : H6.ArtId) (op : Datum) :
    art3_2_bezoeker a [.prostituee] p v op = false := by simp [art3_2_bezoeker]

end Apv.H3
