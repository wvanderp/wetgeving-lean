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

/-- De verleende vergunningen, elk met de dag van een aanvraag om verlenging en van het besluit daarop
(voor de verlengde werking van 3:11 lid 2). -/
abbrev Vergunningenregister := List (art3_3_Vergunning × Option Dag × Option Dag)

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

/-- APV 3:19. De plaats is de openbare plaats waarop of waaraan men zich bevindt of vanwaar men
zichtbaar is. `inInrichting`: het adres van de seksinrichting waarin men zich bevindt. -/
def art3_19_overtreding (vs : Vergunningenregister) (t : Dag) (plaats : H1.Plaats)
    (inInrichting : Option Nat) (opOfAanPlaats zichtbaarVanafPlaats houdtZichOpMetKennelijkDoel
      ontuchtKennelijkInKaderVanProstitutie : Bool) : Bool :=
  decide (H1.art1_1_openbarePlaats plaats) &&
    (((opOfAanPlaats || zichtbaarVanafPlaats) && !inInrichting.any (vs.seksinrichting · t) &&
      houdtZichOpMetKennelijkDoel) || (opOfAanPlaats && ontuchtKennelijkInKaderVanProstitutie))

/-- APV 3:20: een politieambtenaar (art. 2 Politiewet 2012) of een toezichthouder (APV 6:2) mag op dag
`op` bevelen zich onmiddellijk in een bepaalde richting te verwijderen. -/
def art3_20_magVerwijderingsbevelGeven (wie : H6.Persoon) (op : Datum)
    (metOogOpNalevingArt3_19 onmiddellijkInBepaaldeRichting : Bool) : Bool :=
  (Politiewet2012.art2_ambtenaarVanPolitie wie.aanstelling ||
    H6.art6_2_toezichthouder wie ⟨3, 19, .geen⟩ op) &&
    metOogOpNalevingArt3_19 && onmiddellijkInBepaaldeRichting

/-- APV 3:21 lid 1: de klant weet of moet redelijkerwijs vermoeden dat de prostituee werkt voor of bij
een exploitant zonder vergunning voor een prostitutiebedrijf. -/
def art3_21_lid1_overtreding (vs : Vergunningenregister) (exploitant : Option Nat) (t : Dag)
    (klant seksueleHandelingenMetProstituee weetOfMoetRedelijkerwijsVermoeden : Bool) : Bool :=
  klant && seksueleHandelingenMetProstituee && art3_14_lid2_overtreding vs exploitant t &&
    weetOfMoetRedelijkerwijsVermoeden

/-- APV 3:21 leden 2 en 3. De uitzondering voor een vergunde seksinrichting geldt uitsluitend voor het
locatieverbod. -/
def art3_21_lid2_overtreding (vs : Vergunningenregister) (t : Dag) (plaats : H1.Plaats)
    (inInrichting : Option Nat) (opOfAanPlaats inAnderePubliekToegankelijkePlaats
      gebruiktDienstenProstituee : Bool) : Bool :=
  gebruiktDienstenProstituee && !inInrichting.any (vs.seksinrichting · t) &&
    ((opOfAanPlaats && decide (H1.art1_1_openbarePlaats plaats)) || inAnderePubliekToegankelijkePlaats)

/-- De klant kan 3:21 lid 1 alleen overtreden als de prostituee 3:14 lid 2 overtreedt. -/
theorem art3_21_lid1_dan_3_14_lid2 (vs : Vergunningenregister) (e : Option Nat) (t : Dag)
    (a b c : Bool) (h : art3_21_lid1_overtreding vs e t a b c = true) :
    art3_14_lid2_overtreding vs e t = true := by
  simp only [art3_21_lid1_overtreding, Bool.and_eq_true] at h
  exact h.1.2

/-- De escortvergunning van exploitant 1. -/
def voorbeeldRegister : Vergunningenregister :=
  [({ voorbeeldVergunning with
      gegevens := { voorbeeldVergunning.gegevens with activiteit := voorbeeldEscort } }, none, none)]

/-- De vergunning beslist. Werken voor exploitant 1 mag, voor exploitant 2 niet; na het verval op 5
januari 2027, na intrekking, of met alleen een vergunning voor een seksbioscoop ook niet meer voor
exploitant 1. -/
example :
    let nu := peildatum.nr
    art3_14_lid2_overtreding voorbeeldRegister (some 1) nu = false ∧
    art3_14_lid2_overtreding voorbeeldRegister (some 2) nu = true ∧
    art3_14_lid2_overtreding voorbeeldRegister (some 1) (Datum.nr ⟨2027, 1, 5⟩) = true ∧
    art3_14_lid2_overtreding (voorbeeldRegister.map fun (v, d) =>
      ({ v with ongeschorstEnNietIngetrokken := false }, d)) (some 1) nu = true ∧
    art3_14_lid2_overtreding [(voorbeeldVergunning, none, none)] (some 1) nu = true ∧
    art3_14_lid2_overtreding voorbeeldRegister none nu = false := by decide +kernel

/-- 3:19 en 3:21 lid 3: in de vergunde seksinrichting op adres 0 geldt het verbod niet, in een
onvergunde op adres 5 wel. -/
example :
    let nu := peildatum.nr
    let zichtbaar (i : Nat) :=
      art3_19_overtreding voorbeeldRegister nu H1.voorbeeldPlantsoen (some i) false true true false
    let klant (i : Nat) :=
      art3_21_lid2_overtreding voorbeeldRegister nu H1.voorbeeldPlantsoen (some i) false true true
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
