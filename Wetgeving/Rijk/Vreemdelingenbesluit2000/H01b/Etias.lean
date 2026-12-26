import Wetgeving.Rijk.Vreemdelingenwet2000.H01b.Etias

/-!
# Vreemdelingenbesluit 2000, art. 1.33: waar de Etias-eenheid zit (nog niet in werking)

Bron: BWBR0011825, toestand 17 december 2026; de bron geeft het artikel de status "nog niet", zonder datum (Stb. 2025, 317).
<https://wetten.overheid.nl/BWBR0011825/2026-12-17>
-/

namespace Wetgeving.Vreemdelingenbesluit2000

/-- Art. 1.33: de eenheid komt bij de Koninklijke marechaussee, zodra het artikel geldt. -/
@[artikel "1.33"]
def art1_33_bijMarechaussee (inWerking : Bool) : Bool := inWerking

/-- Zolang ook dit artikel niet geldt, is er geen eenheid aangewezen en kan er geen autorisatie worden gegeven (art. 2ee van de wet). -/
theorem art1_33_nogNiet (op : Datum) :
    Vreemdelingenwet2000.art2ee_magVerlenen (art1_33_bijMarechaussee false) op = false := rfl

end Wetgeving.Vreemdelingenbesluit2000
