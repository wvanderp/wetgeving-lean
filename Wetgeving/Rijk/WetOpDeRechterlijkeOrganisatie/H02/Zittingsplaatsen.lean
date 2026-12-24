import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Gerechten
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Vervolging

/-!
# Wet op de rechterlijke organisatie, art. 21b, 21c en 139b: waar een zaak dient

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open Wetgeving.WetOpDeRechterlijkeIndeling (Rechtbank)

/-- Hoe een plaats zittingsplaats wordt (art. 21b). -/
@[artikel "21b" 1, artikel "21b" 2, artikel "21b" 3]
inductive Aanwijzingswijze where
  /-- Lid 1: algemene maatregel van bestuur, na vier weken voorhang bij beide kamers. -/
  | maatregelVanBestuur (weekVoorhang : Nat)
  /-- Lid 2: overige zittingsplaats, door de minister, gehoord de Raad en het College van procureurs-generaal. -/
  | ministerOverig (gehoord : Bool)
  /-- Lid 3: één terechtzitting op een andere locatie, na overleg met beide, wegens veiligheid of andere zwaarwegende omstandigheden. -/
  | ministerEenZaak (overleg noodzakelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 21b: is de aanwijzing geldig? Buiten het eigen rechtsgebied kan alleen voor één zaak. -/
@[artikel "21b" 1, artikel "21b" 2, artikel "21b" 3]
def Aanwijzingswijze.geldig (a : Aanwijzingswijze) (binnenRechtsgebied : Bool) : Bool :=
  match a with
  | .maatregelVanBestuur w => binnenRechtsgebied && decide (4 ≤ w)
  | .ministerOverig gehoord => binnenRechtsgebied && gehoord
  | .ministerEenZaak overleg noodzakelijk => overleg && noodzakelijk

/-- **De minister kan een grote strafzaak buiten het arrondissement laten dienen**, bijvoorbeeld in een beveiligde zittingszaal; een vaste zittingsplaats
kan daar niet komen. -/
theorem buitenRechtsgebied (a : Aanwijzingswijze) (h : a.geldig false = true) : a = .ministerEenZaak true true := by
  cases a with
  | maatregelVanBestuur w => simp [Aanwijzingswijze.geldig] at h
  | ministerOverig g => simp [Aanwijzingswijze.geldig] at h
  | ministerEenZaak o n => cases o <;> cases n <;> simp_all [Aanwijzingswijze.geldig]

/-- Art. 21c: de vier rechtbanken die elkaars zittingsplaatsen delen. -/
@[artikel "21c"]
def art21c_rechtbanken : List Rechtbank := [.amsterdam, .oostBrabant, .overijssel, .rotterdam]

/-- Het zijn dezelfde vier als in art. 2 lid 1 Wetboek van Strafvordering. -/
theorem art21c_overeen : art21c_rechtbanken = WetboekVanStrafvordering.concentratierechtbanken := rfl

/-- Wie de zaak vervolgt. Art. 21c noemt alleen de bevoegdheid van art. 2 lid 1 Wetboek van Strafvordering (landelijk en functioneel parket). -/
@[artikel "21c"]
inductive Concentratiezaak where
  | landelijkParket | functioneelParket
  /-- Art. 2 lid 3 Wetboek van Strafvordering: vervolging door het Europees Openbaar Ministerie. -/
  | europeesOpenbaarMinisterie
  | gewoon
  deriving DecidableEq, Repr

/-- Art. 21c: mag rechtbank `r` zitting houden op een zittingsplaats van rechtbank `s`? Op haar eigen plaatsen altijd. -/
@[artikel "21c"]
def magZittenBij (z : Concentratiezaak) (r s : Rechtbank) : Bool :=
  r == s || ((z == .landelijkParket || z == .functioneelParket) && art21c_rechtbanken.contains r && art21c_rechtbanken.contains s)

/-- **Voor het Europees Openbaar Ministerie is art. 21c niet aangepast.** Dezelfde vier rechtbanken zijn dan bevoegd, maar zij kunnen niet bij elkaar
zitten: art. 21c noemt lid 1 van art. 2 Wetboek van Strafvordering en niet lid 3. -/
theorem art21c_zonderEOM (z : WetboekVanStrafvordering.Zaakligging) (zee : Rechtbank → Bool) :
    z.bevoegd zee .europeesOpenbaarMinisterie .rotterdam = true ∧ magZittenBij .europeesOpenbaarMinisterie .rotterdam .amsterdam = false ∧
    magZittenBij .landelijkParket .rotterdam .amsterdam = true := ⟨rfl, by decide, by decide⟩

/-- Art. 139b: het reglement van het College dat strafbare feiten over de vier rechtbanken verdeelt. `F` zijn de feiten. -/
@[artikel "139b" 1, artikel "139b" 2]
structure Verdelingsreglement (F : Type) where
  rechtbankVoor : F → Rechtbank
  /-- Lid 2: de Raad kon zijn zienswijze over het ontwerp geven. -/
  raadGehoord : Bool

/-- Art. 139b lid 1 en 2: een rechtbank buiten de vier kan het reglement voor deze feiten niet aanwijzen. -/
@[artikel "139b" 1, artikel "139b" 2]
def Verdelingsreglement.geldigVoor {F : Type} (r : Verdelingsreglement F) (f : F) : Bool :=
  r.raadGehoord && art21c_rechtbanken.contains (r.rechtbankVoor f)

/-- Wat het reglement geldig aanwijst, is volgens het Wetboek van Strafvordering ook bevoegd. -/
theorem verdeling_bevoegd {F : Type} (r : Verdelingsreglement F) (f : F) (h : r.geldigVoor f = true)
    (z : WetboekVanStrafvordering.Zaakligging) (hz : z.landelijkParket = true) (zee : Rechtbank → Bool) :
    z.bevoegdOp zee (r.rechtbankVoor f) .landelijkParket = true := by
  simp only [Verdelingsreglement.geldigVoor, Bool.and_eq_true] at h
  simp only [WetboekVanStrafvordering.Zaakligging.bevoegdOp, hz, Bool.true_and]
  exact h.2

end Wetgeving.WetOpDeRechterlijkeOrganisatie
