import Basis.Verwijzing

/-!
# Nadere regels jeugdhulp Nissewaard 2027

Bron: CVDR775695, versie 1, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR775695/1>

Bedragen zijn centen. De Verordening jeugdhulp Nissewaard 2026, waarop de regels berusten, staat niet in Lean.
-/

namespace Wetgeving.NadereRegelsJeugdhulpNissewaard

/-- Art. 1: het vervoer naar jeugdhulp. -/
@[artikel "1"]
inductive Vervoer where
  /-- Onder a: medisch noodzakelijk. -/
  | groepstaxi | individueleTaxi
  /-- Onder b: wegens een beperking in de zelfredzaamheid. -/
  | teVoetFietsBrommer
  | openbaarVervoer (kosten : Nat)
  | auto
  deriving DecidableEq, Repr

vereist Jeugdwet voor Vervoer omdat "vervoersvoorziening bij jeugdhulp"

/-- Art. 1: de vergoeding voor zoveel kilometers. Openbaar vervoer wordt geheel vergoed, los van de afstand. -/
@[artikel "1"]
def art1_vergoeding (v : Vervoer) (km : Nat) : Nat :=
  match v with
  | .groepstaxi => 86 * km
  | .individueleTaxi => 266 * km
  | .teVoetFietsBrommer => 0
  | .openbaarVervoer kosten => kosten
  | .auto => 23 * km

/-- **Een ouder die zelf rijdt, krijgt nog geen elfde van wat een taxi kost.** Wie met de brommer gaat, krijgt niets. -/
theorem art1_zelfRijden (km : Nat) (h : 0 < km) :
    11 * art1_vergoeding .auto km < art1_vergoeding .individueleTaxi km ∧ art1_vergoeding .teVoetFietsBrommer km = 0 := by
  simp only [art1_vergoeding, and_true]; omega

/-- Per hoeveel een tarief geldt. -/
inductive Eenheid where
  | minuut | uur | dagdeel | etmaal | retourrit
  deriving DecidableEq, Repr

/-- Art. 2: de voorzieningen waarvoor een pgb kan worden gegeven. -/
@[artikel "2"]
inductive Voorziening where
  | begeleidingBasis | begeleidingComplex | daghulp | basisGGZ | laagcomplexeGGZ | hoogcomplexeGGZ | hboPlusBehandeling
  | groepsbehandeling | behandelingBeperking | medicatiecontrole | verblijfBasis | verblijfIntensief | persoonlijkeVerzorging
  | vervoerLaag | vervoerHoog
  deriving DecidableEq, Repr

/-- Art. 2: het tarief met zijn eenheid. -/
@[artikel "2"]
def art2_tarief : Voorziening → Nat × Eenheid
  | .begeleidingBasis => (157, .minuut)
  | .begeleidingComplex => (192, .minuut)
  | .daghulp => (7049, .dagdeel)
  | .basisGGZ => (214, .minuut)
  | .laagcomplexeGGZ => (223, .minuut)
  | .hoogcomplexeGGZ => (245, .minuut)
  | .hboPlusBehandeling => (192, .minuut)
  | .groepsbehandeling => (70, .minuut)
  | .behandelingBeperking => (210, .minuut)
  | .medicatiecontrole => (351, .minuut)
  | .verblijfBasis => (21985, .etmaal)
  | .verblijfIntensief => (32474, .etmaal)
  | .persoonlijkeVerzorging => (7054, .uur)
  | .vervoerLaag => (1245, .retourrit)
  | .vervoerHoog => (2984, .retourrit)

/-- Het tarief per uur, voor wat per minuut of per uur gaat. -/
def uurtarief (v : Voorziening) : Option Nat :=
  match art2_tarief v with
  | (t, .minuut) => some (60 * t)
  | (t, .uur) => some t
  | _ => none

/-- **Medicatiecontrole is per uur het duurst: € 210,60.** Alleen groepsbehandeling is per uur goedkoper dan persoonlijke verzorging. -/
theorem art2_uurtarieven (v : Voorziening) (t : Nat) (h : uurtarief v = some t) :
    t ≤ 21060 ∧ (t < 7054 ↔ v = .groepsbehandeling) := by
  cases v <;> simp [uurtarief, art2_tarief] at h <;> subst h <;> decide

end Wetgeving.NadereRegelsJeugdhulpNissewaard
