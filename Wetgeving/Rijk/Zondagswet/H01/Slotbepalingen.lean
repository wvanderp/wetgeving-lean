import Basis.Verwijzing
import Wetgeving.Rijk.Zondagswet.H01.Verboden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Zondagswet, art. 7 lid 1–3, 8–13: grenzen voor de gemeente, straffen en slotbepalingen

Bron en keuzes: zie `Verboden`. Art. 9 en 11 zijn vervallen.
-/

namespace Wetgeving.Zondagswet

/-! ## Art. 7 lid 1–3: sport en ontspanning op zondag -/

/-- Art. 7 lid 1: een plaatselijke verordening over punten waarin de wet niet voorziet, mag geen
verbod bevatten op sport of andere ontspanning op zondag die geen openbare vermakelijkheid is.
De gemeente moet een openbare vermakelijkheid dus via art. 4 lid 2 regelen. -/
@[artikel "7" 1]
def art7_lid1_toegestaan (verbiedtSportOfOntspanningOpZondag openbareVermakelijkheid : Bool) :
    Bool :=
  !(verbiedtSportOfOntspanningOpZondag && !openbareVermakelijkheid)

/-- Art. 7 lid 2 en 3: wie besluiten neemt. -/
@[artikel "7" 2]
inductive Besluitnemer where
  | gemeente (o : Gemeentewet.Orgaan)
  /-- Lid 3 onder a: een orgaan ingesteld tot uitvoering van een gemeenschappelijke regeling. -/
  | gemeenschappelijkeRegeling
  /-- Lid 3 onder b: een natuurlijk persoon of rechtspersoon die een inrichting voor sport of
  ontspanning exploiteert. -/
  | exploitant (gemeenteEigenaar gemeentelijkeBijdrageNa8Mei1974 : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 7 lid 3: wat met een "orgaan van de gemeente" wordt gelijkgesteld. Onder b alleen voor
besluiten over de exploitatie van die inrichting. -/
@[artikel "7" 3]
def art7_lid3_orgaanVanGemeente (b : Besluitnemer) (overExploitatie : Bool) : Bool :=
  match b with
  | .gemeente _ | .gemeenschappelijkeRegeling => true
  | .exploitant eigenaar bijdrage => (eigenaar || bijdrage) && overExploitatie
  | .ander => false

/-- Art. 7 lid 2: zo'n besluit mag geen beletsel bevatten voor sport of ontspanning op zondag die
geen openbare vermakelijkheid is. -/
@[artikel "7" 2]
def art7_lid2_toegestaan (b : Besluitnemer) (overExploitatie beletselOpZondag
    openbareVermakelijkheid : Bool) : Bool :=
  !(art7_lid3_orgaanVanGemeente b overExploitatie && beletselOpZondag && !openbareVermakelijkheid)

/-- Art. 7 leden 2 en 3: een sportclub mag haar eigen veld op zondag sluiten, maar niet als de gemeente eigenaar is of na 8 mei 1974
heeft meebetaald. Een besluit dat niet over de exploitatie gaat, blijft vrij, en openbare vermakelijkheden vallen erbuiten. -/
theorem art7_lid2_gemeentelijkeSteun (eigenaar bijdrage : Bool) :
    (art7_lid2_toegestaan (.exploitant eigenaar bijdrage) true true false = true ↔ eigenaar = false ∧ bijdrage = false) ∧
      art7_lid2_toegestaan (.exploitant eigenaar bijdrage) false true false = true ∧
      art7_lid2_toegestaan (.exploitant eigenaar bijdrage) true true true = true ∧
      art7_lid2_toegestaan .gemeenschappelijkeRegeling false true false = false := by
  revert eigenaar bijdrage
  decide

/-- Een sportvereniging zonder gemeentelijke steun valt niet onder art. 7 lid 2. -/
example : art7_lid2_toegestaan (.exploitant false false) true true false = true := rfl

/-- Art. 7 lid 4 (in `Verboden`: `Tijdstip.aangewezenArt7Lid4`): de raad kan art. 2 laten
gelden op kerkelijke rust- of feestdagen. -/
@[artikel "7" 4]
def art7_lid4_regelgever : Gemeentewet.Orgaan := .raad

/-! ## Art. 8 en 10: strafbepalingen -/

/-- De strafbare feiten van art. 8. -/
inductive Strafbaar where
  /-- Lid 1: overtreding van art. 2 lid 1, 3 lid 1, 4 lid 1, 5 lid 1 of 6. -/
  | art2_lid1
  | art3_lid1
  | art4_lid1
  | art5_lid1
  | art6
  /-- Lid 2: handelen in strijd met een verbod of bevel van art. 2 lid 2. -/
  | art2_lid2_verbodOfBevel
  /-- Lid 2: een voorschrift of beperking van art. 3 lid 2 of art. 5 lid 3. -/
  | art3_lid2_voorschrift
  | art5_lid3_voorschrift
  /-- Lid 2: een aanwijzing van art. 3 lid 2 of art. 5 lid 3. -/
  | art3_lid2_aanwijzing
  | art5_lid3_aanwijzing
  deriving DecidableEq, Repr

/-- Art. 8 lid 1 en 2: hechtenis van ten hoogste twee maanden of geldboete van de tweede
categorie, voor elk feit. -/
@[artikel "8"]
def art8_straf (_ : Strafbaar) : WetboekVanStrafrecht.Strafbedreiging :=
  { hechtenis := some (.maanden 2), geldboete := .categorie .tweede }

/-- Art. 10: de strafbare feiten zijn overtredingen. -/
@[artikel "10"]
def art10_feitsoort (_ : Strafbaar) : WetboekVanStrafrecht.Feitsoort := .overtreding

/-- De maximale geldboete is die van de tweede categorie (Sr art. 23 lid 4). -/
theorem art8_maximumGeldboete (s : Strafbaar) :
    (art8_straf s).maximumGeldboete (art10_feitsoort s) =
      WetboekVanStrafrecht.art23_lid4_bedrag .tweede := rfl

/-- De verboden uit `Verboden`, ook het verbod dat de raad krachtens art. 4 lid 2 stelt. -/
inductive Verbod where
  | art2_lid1
  | art3_lid1
  | art4_lid1
  | art4_lid2
  | art5_lid1
  | art6
  deriving DecidableEq, Repr

/-- Art. 8 lid 1: het strafbare feit bij overtreding van een verbod. -/
@[artikel "8" 1]
def art8_lid1_strafbaar : Verbod → Option Strafbaar
  | .art2_lid1 => some .art2_lid1
  | .art3_lid1 => some .art3_lid1
  | .art4_lid1 => some .art4_lid1
  | .art5_lid1 => some .art5_lid1
  | .art6 => some .art6
  | .art4_lid2 => none

/-- Het verbod krachtens art. 4 lid 2 staat niet in art. 8: de straf moet uit de verordening
zelf komen (art. 154 Gemeentewet). -/
theorem art8_art4_lid2_nietStrafbaar : art8_lid1_strafbaar .art4_lid2 = none := rfl

/-! ## Art. 12 en 13 -/

/-- Art. 12: de wet van 1 maart 1815 (Stb. 21) en het Besluit van 1 oktober 1814, no. 68 zijn
vervallen. -/
@[artikel "12"]
def art12_ingetrokken : List String :=
  ["Wet van 1 maart 1815, Stb. 21", "Besluit van de Souvereine Vorst van 1 oktober 1814, no. 68"]

/-- Art. 13: citeertitel. -/
@[artikel "13"]
def art13_citeertitel : String := "Zondagswet"

end Wetgeving.Zondagswet
