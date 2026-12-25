import Wetgeving.Gemeente.Nissewaard.ToezichthoudersNissewaard.H01.Aanwijzing

/-!
# Uitvoeringsbesluiten bij APV-hoofdstuk 3 (seksbedrijven): stand op 9 februari 2024

Gezocht in CVDR en in het Gemeenteblad van Nissewaard. "Niet gevonden" betekent niet dat het
besluit niet bestaat: de APV-norm houdt het besluit als parameter.
-/

namespace Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3

/-- De grondslagen in hoofdstuk 3 en wat ervoor is gevonden. -/
def grondslagen : List Grondslagonderzoek := [
  ⟨"3:2", [], "mandaat van het bevoegde bestuursorgaan", .geldend "CVDR655428/6"⟩,
  ⟨"3:2a", [], "nadere regels over de bevoegdheden in hoofdstuk 3", .nietGevonden⟩,
  ⟨"3:3", [2], "beleid voor een transparante verdeling van vergunningen", .nietGevonden⟩,
  ⟨"3:4", [], "delen van de gemeente voor seksinrichtingen", .nietGevonden⟩,
  ⟨"3:5", [1], "maximum aantal seksinrichtingen", .nietGevonden⟩,
  ⟨"3:5", [2], "maximum aantal prostitutiebedrijven", .nietGevonden⟩,
  ⟨"3:6", [1], "aanvraagformulier", .nietGevonden⟩,
  ⟨"3:6", [4], "aanvullende gegevens en bescheiden", .nietGevonden⟩,
  ⟨"3:12", [1], "afwijkende sluitingstijden in de vergunning", .nietGevonden⟩,
  ⟨"3:17", [2], "aangewezen instellingen voor voorlichting en preventie", .nietGevonden⟩,
  ⟨"6:2", [2], "toezichthouders", .geldend "CVDR639300/1, CVDR657814/1 en CVDR692941/1"⟩]

/-- Alleen voor mandaat en toezicht is een geldend besluit bekend. -/
theorem alleenMandaatEnToezichtBekend :
    metBesluit grondslagen = [("3:2", []), ("6:2", [2])] := by decide

/-- De vindplaatsen kloppen met de onderzoeksdatum. -/
theorem grondslagen_kloppen : grondslagen.all (·.status.klopt) = true := by decide

/-! ## Mandaatbesluit gemeente Nissewaard 2021 (CVDR655428/6)

Geldt in deze versie sinds 1 januari 2024. Het college en de burgemeester mandateren besluiten
ter uitvoering van de hele APV; hoofdstuk 3 is niet uitgezonderd. -/

/-- Functionarissen met mandaat voor besluiten ter uitvoering van de APV. -/
inductive Gemandateerde where
  /-- Art. 2 lid 1: gemeentesecretaris en directeuren, voor alles in het besluit. -/
  | secretarisOfDirecteur
  /-- Teamleider Vergunningen, Toezicht en Handhaving. -/
  | teamleiderVTH
  /-- Par. 10.4: directeur DCMR Milieudienst Rijnmond. -/
  | directeurDCMR
  /-- Par. 10.5: algemeen directeur Veiligheidsregio, alleen voor brandveiligheid. -/
  | directeurVRR
  deriving DecidableEq, Repr

/-- Mag deze functionaris namens het bevoegde orgaan (3:2) een besluit op grond van de APV nemen?
`voorleggen`: art. 3 lid 2 eist dat het besluit eerst aan het orgaan wordt voorgelegd. -/
def mandaatApv (g : Gemandateerde) (brandveiligheid voorleggen : Bool) : Bool :=
  !voorleggen && (g != .directeurVRR || brandveiligheid)

def mandaat_looptijd : Looptijd := ⟨⟨2024, 1, 1⟩, some ⟨2024, 12, 31⟩⟩

/-- Versie 6 van het mandaatbesluit geldt op de peildatum niet meer; versie 8 geldt sinds 11 april 2026. -/
theorem mandaat_verouderd : mandaat_looptijd.geldtOp peildatum = false := by decide

/-- Op 9 februari 2024 mocht de teamleider VTH beslissen op een aanvraag van een seksbedrijf. -/
example : mandaat_looptijd.geldtOp onderzoeksdatum = true ∧
    mandaatApv .teamleiderVTH false false = true ∧ mandaatApv .directeurVRR false false = false := by
  decide

/-! ## Maximumstelsel -/

/-- APV 3:5 leden 1 en 2: het vastgestelde maximum, als dat er is. Zonder bekend besluit zegt
dit model niet of een extra vergunning mogelijk is (`none`). -/
@[artikel "3:5" 1, artikel "3:5" 2]
def art3_5_binnenMaximum (maximum : Option Nat) (reedsVerleend : Nat) : Option Bool :=
  maximum.map fun m => decide (reedsVerleend < m)

theorem art3_5_onbekend (n : Nat) : art3_5_binnenMaximum none n = none := rfl

end Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3
