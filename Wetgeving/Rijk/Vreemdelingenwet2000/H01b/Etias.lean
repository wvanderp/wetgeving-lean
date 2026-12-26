import Basis.Looptijd
import Basis.Verwijzing

/-!
# Vreemdelingenwet 2000, art. 2dd en 2ee: de nationale Etias-eenheid (nog niet in werking)

Bron: BWBR0011823, toestand 17 december 2026; de bron geeft deze artikelen de status "nog niet", zonder datum (Stb. 2023, 115).
<https://wetten.overheid.nl/BWBR0011823/2026-12-17>

De begripsbepaling van de Etias-verordening in art. 1 geldt al wel. Art. 1.33 Vreemdelingenbesluit 2000, dat de eenheid bij de Koninklijke marechaussee onderbrengt, geldt
evenmin. Lees dit bestand opnieuw als er een ingangsdatum is.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De dag waarop art. 2dd en 2ee in werking treden; `none`: nog niet bepaald. -/
@[artikel "2dd", artikel "2ee"]
def etiasInwerking : Option Datum := none

/-- Art. 2dd lid 2 en 2ee lid 1: de eenheid kan een reisautorisatie met beperkte territoriale geldigheid geven, zodra zij er is. -/
@[artikel "2ee" 1]
def art2ee_magVerlenen (aangewezen : Bool) (op : Datum) : Bool := aangewezen && etiasInwerking.any (·.nr ≤ op.nr)

/-- Vandaag kan er nog geen Nederlandse Etias-autorisatie worden gegeven. -/
theorem art2ee_nogNiet (a : Bool) : art2ee_magVerlenen a peildatum = false := by cases a <;> rfl

end Wetgeving.Vreemdelingenwet2000
