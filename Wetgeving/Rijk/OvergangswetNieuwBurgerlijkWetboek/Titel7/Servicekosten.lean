import Basis.Kalender
import Basis.Verwijzing

/-!
# Overgangswet nieuw Burgerlijk Wetboek, art. 208ga: servicekosten bij huurcontracten van vóór 2027

Bron: BWBR0002565, toestand 1 januari 2027, en Stb. 2025, 156, art. V en VI (in werking door Stb. 2026, 82).
<https://wetten.overheid.nl/BWBR0002565/2027-01-01>
-/

namespace Wetgeving.OvergangswetNieuwBurgerlijkWetboek

/-- Stb. 2026, 82: de eerste dag van de nieuwe regels over servicekosten. -/
@[artikel "208ga"]
def servicekostenrechtVanaf : Dag := Datum.nr ⟨2027, 1, 1⟩

/-- De bepalingen van Boek 7 die Stb. 2025, 156 heeft veranderd. -/
@[artikel "208ga"]
inductive Servicekostenbepaling where
  /-- Art. 7:237 lid 3. -/ | begrip
  /-- Art. 7:258 lid 1 en 2. -/ | splitsingsvoorstel
  /-- Art. 7:258 lid 3. -/ | splitsingDoorHuurcommissie
  /-- Art. 7:259 lid 1 en 2. -/ | betalingEnOverzicht
  /-- Art. 7:260 lid 1. -/ | geschil
  /-- Art. 7:261 lid 1. -/ | voorschotVerhogen
  /-- Art. 7:261 lid 3. -/ | voorschotVerlagen
  deriving DecidableEq, Repr

/-- Art. 208ga: wordt deze bepaling genoemd? Art. 7:258 lid 3 en 7:261 lid 3 staan er niet bij. -/
@[artikel "208ga"]
def Servicekostenbepaling.genoemd (b : Servicekostenbepaling) : Bool := b != .splitsingDoorHuurcommissie && b != .voorschotVerlagen

/-- Art. 208ga: geldt de nieuwe tekst voor een huurovereenkomst van deze dag? De genoemde bepalingen "zijn niet van toepassing op huurovereenkomsten die voor het in werking treden van die artikelen zijn gesloten"; voor de andere werkt de nieuwe tekst meteen. -/
@[artikel "208ga"]
def art208ga_nieuwRecht (gesloten : Dag) (b : Servicekostenbepaling := .begrip) : Bool := !b.genoemd || decide (servicekostenrechtVanaf ≤ gesloten)

/-- **Wie in 2026 huurde, houdt de oude regels voor servicekosten zolang het contract loopt**; wie op 1 januari 2027 tekent, krijgt de nieuwe. Alleen het splitsen door de huurcommissie en het verlagen van een te hoog voorschot zijn vergeten. -/
theorem art208ga_grens (gesloten : Dag) : art208ga_nieuwRecht (Datum.nr ⟨2026, 12, 31⟩) = false ∧ art208ga_nieuwRecht (Datum.nr ⟨2027, 1, 1⟩) = true ∧
    art208ga_nieuwRecht gesloten .splitsingDoorHuurcommissie = true ∧ art208ga_nieuwRecht gesloten .voorschotVerlagen = true ∧
    ([.begrip, .splitsingsvoorstel, .betalingEnOverzicht, .geschil, .voorschotVerhogen].all fun b => !art208ga_nieuwRecht (Datum.nr ⟨2026, 12, 31⟩) b) = true := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel⟩

/-- Stb. 2025, 156, art. V: behandelt de huurcommissie dit verzoek nog volgens het oude recht? Lid 1: zij had het al vóór 2027. Lid 2: het gaat over kosten waarvan de verhuurder het overzicht vóór 2027 gaf, binnen de zes maanden van art. 7:259 lid 2 BW (`overzichtOpTijd`). -/
def servicekostenverzoekOudRecht (verzocht : Dag) (overzicht : Option Dag) (overzichtOpTijd : Bool) : Bool :=
  decide (verzocht < servicekostenrechtVanaf) || (overzichtOpTijd && overzicht.any (· < servicekostenrechtVanaf))

/-- **De afrekening over 2025 van juni 2026 wordt ook in 2027 volgens het oude recht getoetst**, een die te laat of pas in 2027 kwam niet op deze grond. -/
theorem servicekostenverzoekOudRecht_2025 : let juni := Datum.nr ⟨2026, 6, 15⟩; let feb := Datum.nr ⟨2027, 2, 1⟩
    servicekostenverzoekOudRecht feb (some juni) true = true ∧ servicekostenverzoekOudRecht feb (some juni) false = false ∧ servicekostenverzoekOudRecht feb (some servicekostenrechtVanaf) true = false ∧
    servicekostenverzoekOudRecht feb none true = false ∧ servicekostenverzoekOudRecht (servicekostenrechtVanaf - 1) none false = true ∧ servicekostenverzoekOudRecht servicekostenrechtVanaf none false = false := by decide +kernel

end Wetgeving.OvergangswetNieuwBurgerlijkWetboek
