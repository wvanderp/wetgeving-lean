import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk

/-!
# Hoofdstuk 2 — aangewezen plaatsen

Veel verboden in hoofdstuk 2 gelden alleen op plaatsen die het college of de burgemeester heeft
aangewezen. Is een besluit van Nissewaard bekend, dan gebruikt het artikel dat besluit zelf. Voor de
andere artikelen is geen besluit gevonden; de besluiten zijn dan invoer en `[]` betekent dat er geen
is. Het type is dat van hoofdstuk 5.
-/

namespace Wetgeving.APVNissewaard2020.H2

open H5 (Aanwijzingsbesluit Locatie)

/-- De locatie is op dag `d` aangewezen door orgaan `o`: het bevoegde orgaan nam het besluit, het geldt
op die dag en noemt de locatie. -/
def aangewezenDoor (o : Bestuursorgaan) (besluiten : List Aanwijzingsbesluit) (l : Locatie) (d : Dag) :
    Bool :=
  besluiten.any fun b =>
    b.orgaan == o && b.looptijd.geldtOp (Wetgeving.Kalender.datumVan d) && b.locaties.contains l

/-- Zonder besluit is er geen aangewezen plaats. -/
@[simp] theorem aangewezenDoor_nil (o : Bestuursorgaan) (l : Locatie) (d : Dag) :
    aangewezenDoor o [] l d = false := rfl

/-- Voor het college is dit hetzelfde als in hoofdstuk 5. -/
theorem aangewezenDoor_college (bs : List Aanwijzingsbesluit) (l : Locatie) (d : Dag) :
    aangewezenDoor .college bs l d = H5.aangewezenOp bs l d := rfl

/-- Een verzonnen besluit van de burgemeester vanaf 1 januari 2024, voor voorbeelden. -/
def voorbeeldAanwijzing : Aanwijzingsbesluit :=
  { orgaan := .burgemeester, looptijd := ⟨⟨2024, 1, 1⟩, none⟩, locaties := ["Raadhuislaan"] }

/-- Het geldt op 9 februari 2024 voor de genoemde plaats, niet voor een andere plaats, niet eerder en
niet als het college bevoegd is. -/
example :
    aangewezenDoor .burgemeester [voorbeeldAanwijzing] "Raadhuislaan" voorbeelddag.nr = true ∧
    aangewezenDoor .burgemeester [voorbeeldAanwijzing] "Elders" voorbeelddag.nr = false ∧
    aangewezenDoor .burgemeester [voorbeeldAanwijzing] "Raadhuislaan" (⟨2023, 12, 31⟩ : Datum).nr
      = false ∧
    aangewezenDoor .college [voorbeeldAanwijzing] "Raadhuislaan" voorbeelddag.nr = false := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H2
