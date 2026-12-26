import Wetgeving.Gemeente.Nissewaard.FietsenstallingStationNissewaard.H01.Stalling
import Wetgeving.Gemeente.Nissewaard.ParkeerexcessenGroteVoertuigenNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.NadereRegelsStandplaatsenNissewaard.H01.Standplaatsen

/-!
# Uitvoeringsbesluiten bij APV-hoofdstuk 5: stand op 9 februari 2024

Gezocht in CVDR en in het Gemeenteblad van Nissewaard. Waar een besluit bestaat, staat de inhoud
in de eigen module; deze lijst zegt alleen of er een geldend besluit bekend is.
-/

namespace Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk5

/-- De grondslagen in hoofdstuk 5 en wat ervoor is gevonden. -/
def grondslagen : List Grondslagonderzoek := [
  ⟨"5:3", [1], "wegen waar voertuigen niet te koop mogen staan", .nietGevonden⟩,
  ⟨"5:6", [1], "plaatsen waar kampeermiddelen het aanzien schaden", .nietGevonden⟩,
  ⟨"5:8", [1], "grote voertuigen, uiterlijk aanzien",
    ParkeerexcessenGroteVoertuigenNissewaard.lid1_aanwijzing⟩,
  ⟨"5:8", [2], "grote voertuigen, parkeerruimte", .geldend "CVDR404478/1"⟩,
  ⟨"5:8a", [], "slapen in een vrachtauto", .geldend "CVDR404478/1"⟩,
  ⟨"5:10", [1], "weggedeelten buiten de rijbaan", .nietGevonden⟩,
  ⟨"5:12", [1, 2], "stallen van fietsen en bromfietsen",
    .pasLater "CVDR746224/1" FietsenstallingStationNissewaard.art4_looptijd.van⟩,
  ⟨"5:18", [2], "aanvraagformulier standplaats", NadereRegelsStandplaatsenNissewaard.formulier⟩,
  ⟨"5:18", [5], "nadere regels standplaatsen", .geldend "CVDR701460/2"⟩,
  ⟨"5:25", [1], "openbaar water met ligplaatsverbod", .nietGevonden⟩,
  ⟨"5:25", [2], "nadere regels voor ligplaatsen", .nietGevonden⟩,
  ⟨"5:32", [2], "crossterreinen", .nietGevonden⟩,
  ⟨"5:33", [2], "natuurgebieden waar rijden is toegestaan", .nietGevonden⟩,
  ⟨"5:36", [2], "tijdelijk verbod op asverstrooiing", .nietGevonden⟩]

/-- Op de peildatum zijn er drie bekend. -/
theorem bekend : metBesluit grondslagen = [("5:8", [2]), ("5:8a", []), ("5:18", [5])] := by decide

theorem grondslagen_kloppen : grondslagen.all (·.status.klopt) = true := by decide

/-- De besluiten die "geldend" heten, gelden ook volgens hun eigen module op de peildatum. -/
theorem bekend_gelden :
    ParkeerexcessenGroteVoertuigenNissewaard.art6_looptijd.geldtOp peildatum = true ∧
      NadereRegelsStandplaatsenNissewaard.art14_looptijdVersie2.geldtOp peildatum = true := by
  decide

/-- Verboden die pas werken als er een plaats is aangewezen (5:3, 5:6 b, 5:10, 5:12, 5:25 lid 1),
en vrijstellingen die van een aanwijzing afhangen (5:32, 5:33). -/
inductive Werking where
  | verbodNaAanwijzing
  | vrijstellingNaAanwijzing
  deriving DecidableEq, Repr

/-- Is de gedraging verboden, gegeven of de plaats is aangewezen? -/
def verboden (w : Werking) (aangewezen : Bool) : Bool :=
  match w with
  | .verbodNaAanwijzing => aangewezen
  | .vrijstellingNaAanwijzing => !aangewezen

/-- Zonder aanwijzing is het gevolg tegengesteld: 5:3 verbiedt dan niets, 5:32 en 5:33 verbieden
overal. Een niet gevonden besluit kan de uitkomst dus twee kanten op veranderen. -/
theorem zonderAanwijzing : verboden .verbodNaAanwijzing false = false ∧
    verboden .vrijstellingNaAanwijzing false = true := by decide

end Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk5
