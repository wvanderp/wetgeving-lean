import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H05.Voorschriften
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H06.Rechtsopvolging
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Zittingsduur
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen

/-!
# Wet herindeling gemeenten Hilversum en Wijdemeren, art. 1–3 en 7

Bron: BWBR0052931, toestand 11 september 2026.
<https://wetten.overheid.nl/BWBR0052931/2026-09-11>

De wet is kort, want bijna alles volgt uit de Wet algemene regels herindeling. Dit bestand rekent dat uit.
-/

namespace Wetgeving.WetHerindelingHilversumWijdemeren

open Wetgeving.Kalender
open WetAlgemeneRegelsHerindeling

/-- De betrokken gemeenten. -/
@[artikel "1", artikel "2"]
inductive Gemeente where
  | hilversum | wijdemeren
  deriving DecidableEq, Repr

/-- Art. 7: de inwerkingtreding bij koninklijk besluit. De dag komt uit het Basiswettenbestand; het besluit zelf is niet gelezen. -/
@[artikel "7"]
def art7_inwerkingtreding : Datum := ⟨2026, 9, 11⟩

/-- Art. 1 en 2: de datum van herindeling, volgens art. 1 van de Wet algemene regels herindeling. -/
@[artikel "1", artikel "2"]
def herindeling : Datum := datumVanHerindeling art7_inwerkingtreding

/-- Art. 1 en 2: Wijdemeren wordt opgeheven en komt in haar geheel bij Hilversum. -/
@[artikel "1", artikel "2"]
def toegevoegdAan : List Gemeente := [.hilversum]

/-- Art. 1 en 2: de opheffing van Wijdemeren. Dat zij meedoet aan regelingen die blijven bestaan, volgt uit art. 3 onder b. Over een wegenuitkering
(art. 74 lid 4 Wet algemene regels herindeling) zegt de wet niets. -/
@[artikel "1", artikel "2"]
def opheffing : Opheffing where
  inNieuweGemeente := false
  ontvangers := toegevoegdAan.length
  inBlijvendeRegelingen := true
  verstrektWegenuitkering := false

/-- Art. 3: waarvoor Hilversum wordt aangewezen: belastingen (a), gemeenschappelijke regelingen (b) en nutsvoorzieningen (c). -/
@[artikel "3"]
def art3_aanwijzing : Aanwijzing → Option Gemeente
  | .belastingen | .gemeenschappelijkeRegelingen | .nutsvoorzieningen => some .hilversum
  | _ => none

/-- **De wet wijst precies aan wat nodig is, niet meer en niet minder.** Alles wat hier ontbreekt, zoals rechten, archief en persoonsregister, gaat vanzelf
naar Hilversum. -/
theorem art3_volledig (a : Aanwijzing) : (art3_aanwijzing a).isSome = opheffing.nodig a := by cases a <;> decide

/-- **Hilversum wordt voor alles de opvolger**, ook zonder aanwijzing in art. 3, en heft de oude belastingen van Wijdemeren. -/
theorem hilversumVolgtOp (b : Datum) (hb : b.nr < herindeling.nr) :
    art44_lid1_opvolger toegevoegdAan (art3_aanwijzing .rechtenEnVerplichtingen) = some .hilversum ∧
      art39_heffer herindeling b .wijdemeren .hilversum (art3_aanwijzing .belastingen) = .hilversum := by
  refine ⟨rfl, ?_⟩
  simp [art39_heffer, hb, art3_aanwijzing]

/-- **De kalender.** Wijdemeren verdwijnt op 1 januari 2027. De kandidaatstelling was op 5 oktober en de stemming op 18 november 2026; de nieuwe raad van
Hilversum komt op maandag 4 januari voor het eerst bijeen en treedt gewoon in 2030 af. De verordeningen van Wijdemeren gelden daar tot en met 31 december
2028. Gedeputeerde staten kunnen de kandidaatstelling hebben verplaatst (art. 55 lid 2); dat is niet nagegaan. -/
theorem kalender :
    herindeling = ⟨2027, 1, 1⟩ ∧
    datumVan (art55_lid2_kandidaatstelling herindeling.jaar) = ⟨2026, 10, 5⟩ ∧
    datumVan (art55_lid2_stemming (art55_lid2_kandidaatstelling herindeling.jaar)) = ⟨2026, 11, 18⟩ ∧
    datumVan (art56_lid3_eersteVergadering herindeling.nr none) = ⟨2027, 1, 4⟩ ∧
    aftreedjaar herindeling.jaar = 2030 ∧
    art28_oudGeldt herindeling ⟨2028, 12, 31⟩ none = true ∧ art28_oudGeldt herindeling ⟨2029, 1, 1⟩ none = false := by
  decide +kernel

/-- **Voor de rechter verandert er niets**: Wijdemeren en Hilversum vallen allebei onder de rechtbank Midden-Nederland en hetzelfde gerechtshof. -/
theorem zelfdeRechtbank :
    (⟨"Wijdemeren", .noordHolland⟩ : WetOpDeRechterlijkeIndeling.Gemeente).arrondissement = some .middenNederland ∧
      (⟨"Hilversum", .noordHolland⟩ : WetOpDeRechterlijkeIndeling.Gemeente).arrondissement = some .middenNederland ∧
      (⟨"Wijdemeren", .noordHolland⟩ : WetOpDeRechterlijkeIndeling.Gemeente).ressort =
        (⟨"Hilversum", .noordHolland⟩ : WetOpDeRechterlijkeIndeling.Gemeente).ressort := by decide +kernel

end Wetgeving.WetHerindelingHilversumWijdemeren
