import Wetgeving.Rijk.WetNationaleOmbudsman.H02b.Veteranenombudsman

/-!
# Een meisje van vijftien belt over de leerplichtambtenaar

Noor is vijftien en woont in een gemeente met een eigen ombudsman. De leerplichtambtenaar, die ook buitengewoon opsporingsambtenaar is, stond volgens haar te schreeuwen aan de deur. Zij klaagde bij de gemeente en kreeg op
1 oktober 2026 antwoord. Op 1 december 2026 belt zij de Kinderombudsman; op papier zet zij niets. Zij klaagt ook over haar school, die niet luisterde, en over de sportclub die haar wegstuurde. Er loopt geen rechtszaak.

Bij wie kan Noor terecht, en moet er iets met haar klacht gebeuren?

Artikelen: 1a, 11a, 11c en 11d Wet Nationale ombudsman; 9:18, 9:23, 9:24 en 9:28 Awb.
-/

namespace Wetgeving.WetNationaleOmbudsman.Scenarios.MeisjeBeltOverLeerplichtambtenaar

def geboren : Datum := ⟨2011, 5, 20⟩
def belt : Datum := ⟨2026, 12, 1⟩

/-- De leerplichtambtenaar trad op als buitengewoon opsporingsambtenaar, in een gemeente met een eigen ombudsman. -/
def aanDeDeur : Gedraging := { orgaan := .decentraal .gemeente, instantie := .decentraal, doorBoa := true }

/-- Een gewone gemeenteambtenaar in dezelfde gemeente. -/
def aanHetLoket : Gedraging := { aanDeDeur with doorBoa := false }

def termijn : Awb.Verzoektermijn := { klachtbehandelingGeeindigd := some (Datum.nr ⟨2026, 10, 1⟩), gedraging := Datum.nr ⟨2026, 9, 1⟩ }

/-- Wat Noor aan de telefoon zegt, voldoet niet aan de vormeisen van art. 9:28 Awb. -/
def klachtOver (b : BeklaagdeJeugd) : Kinderklacht :=
  { over := b, mondeling := true, gronden := [.verzoekschriftVoldoetNiet], termijn := termijn, ingediend := belt.nr }

/-- **De Kinderombudsman moet de klacht over de gemeente onderzoeken, hoewel zij niets heeft opgeschreven; die over de school mag hij laten liggen, en over de sportclub gaat hij niet.** Omdat het om een boa gaat, is ook de Nationale
ombudsman zelf bevoegd; bij een gewone ambtenaar zou dat niet zo zijn. -/
theorem uitkomst : jeugdige geboren belt = true ∧ (klachtOver (.bestuursorgaan aanDeDeur)).onderzoeksplicht = .verplicht ∧ (klachtOver (.bestuursorgaan aanHetLoket)).onderzoeksplicht = .verplicht ∧
    (klachtOver (.rechtspersoon false .onderwijs)).onderzoeksplicht = .vrij ∧ (klachtOver (.rechtspersoon false .ander)).onderzoeksplicht = .onbevoegd ∧
      aanDeDeur.onderDeWet = true ∧ aanHetLoket.onderDeWet = false := by decide +kernel

end Wetgeving.WetNationaleOmbudsman.Scenarios.MeisjeBeltOverLeerplichtambtenaar
