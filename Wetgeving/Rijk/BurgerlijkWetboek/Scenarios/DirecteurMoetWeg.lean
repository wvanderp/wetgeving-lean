import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvStructuur

/-!
# Scenario: de directeur moet weg

Belegger Noor heeft vijf procent van beursfonds Haven N.V. Zij wil directeur Teun weg hebben en vraagt op 1 februari 2027 om dat op de agenda te zetten van de jaarvergadering van 20 mei 2027. Het bestuur vindt dat slecht voor het bedrijf en neemt met goedkeuring van de
commissarissen bedenktijd. De nv roept op 1 april op en zet het punt alleen ter bespreking op de agenda. Een grote maar kritische belegger stelt voor om dan maar dezelfde dag te stemmen: zestig procent is voor.

Moet het punt op de agenda? Is Teun na de stemming ontslagen? Tot wanneer kan het bestuur dit volhouden? En heeft Teun een arbeidscontract om op terug te vallen? De personen en het bedrijf zijn verzonnen; Haven valt niet onder het structuurregime. Het scenario loopt door art. 2:114a, 2:114b,
2:115, 2:132 en 2:134 BW.
-/

namespace Wetgeving.BurgerlijkWetboek.Scenarios.DirecteurMoetWeg

def vergadering : Dag := Datum.nr ⟨2027, 5, 20⟩

def verzoekNoor : Agendaverzoek := { kapitaal := 5, geplaatst := 100, ontvangen := Datum.nr ⟨2027, 2, 1⟩ }

def rem : Bedenktijdbesluit := { notering := .gereglementeerdeMarkt, grond := .personeelsvoorstel (.agenda verzoekNoor vergadering) }

/-- De laatste dag voor een agendaverzoek is de zestigste dag voor de vergadering. -/
def start : Bedenkbegin := .uiterlijkeIndiening (vergadering - 60)

def stemming : Stemming := { voor := 60, uitgebracht := 100, kapitaalVoor := 60, vertegenwoordigd := 100, geplaatst := 100 }

/-- De vergadering kon op 20 mei over het ontslag besluiten: zij is bevoegd, op tijd opgeroepen, met een meerderheid, en haar bevoegdheid is niet opgeschort. -/
def ontslagen : Bool :=
  art2_134_mag .algemeneVergadering .algemeneVergadering true false false &&
    Vergaderbesluit.wettig { opgeroepen := some (Datum.nr ⟨2027, 4, 1⟩), vergadering := vergadering, notering := .gereglementeerdeMarkt, stemming := stemming } && stemming.volstrekt &&
    !Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort (rem.geldig && start.eersteDag.any (· ≤ vergadering) && (start.laatsteDag 250 none none).any (vergadering ≤ ·)) false

/-- **Noors punt moet op de agenda, maar Teun blijft zitten.** De stemming telt niet, omdat de bedenktijd de bevoegdheid opschort; zonder bedenktijd was hij weg geweest. Het bestuur kan dit volhouden tot en met 26 november 2027. Noor kan de ondernemingskamer vragen eerder een einde te maken, als het bestuur in
redelijkheid niet tot zijn oordeel kon komen. Een arbeidsovereenkomst heeft Teun als bestuurder van een beursfonds niet. -/
theorem uitkomst : verzoekNoor.moetOpAgenda vergadering = true ∧ rem.geldig = true ∧ ontslagen = false ∧ Vergaderbevoegdheid.benoemenSchorsenOntslaan.opgeschort false false = false ∧ start.laatsteDag 250 none none = some (Datum.nr ⟨2027, 11, 26⟩) ∧
    Bedenktijdeinde.oordeelOnredelijk.toewijzen verzoekNoor = true ∧ art2_132_arbeidsovereenkomst true .gereglementeerdeMarkt = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek.Scenarios.DirecteurMoetWeg
