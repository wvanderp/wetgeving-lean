import Wetgeving.Europa.Procedureverordening.H03.VeiligLand
import Wetgeving.Europa.Procedureverordening.H01.Autoriteiten

/-!
# Vreemdelingenwet 2000, art. 27a en 32a: wie de Procedureverordening uitvoert, en veilige landen

Bron: BWBR0011823, toestand 17 december 2026 (Stb. 2026, 127). <https://wetten.overheid.nl/BWBR0011823/2026-12-17>
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Art. 27a: de organen die taken uit de verordening krijgen. -/
@[artikel "27a"]
inductive Asielorgaan where
  /-- Onze Minister: die van Asiel en Migratie (art. 1). -/
  | ministerAsielEnMigratie
  | ministerJustitieEnVeiligheid
  | korpschef
  | coa
  /-- De ambtenaren van art. 46 lid 1. Volgens lid 3 van dat artikel zijn zij de grenswachters van de Schengengrenscode. -/
  | grensbewaking
  /-- De ambtenaren van art. 47 lid 1. -/
  | vreemdelingentoezicht
  deriving DecidableEq, Repr

/-- Art. 27a lid 1: alleen de minister beslist op een asielaanvraag. -/
@[artikel "27a" 1]
def art27a_lid1_beslist (o : Asielorgaan) : Bool := o == .ministerAsielEnMigratie

/-- Art. 27a lid 2: wie een verzoek kan ontvangen en vertelt waar het moet worden ingediend. -/
@[artikel "27a" 2]
def art27a_lid2_ontvangt : List Asielorgaan :=
  [.ministerAsielEnMigratie, .ministerJustitieEnVeiligheid, .korpschef, .coa, .grensbewaking, .vreemdelingentoezicht]

/-- Interpretatiekeuze: wat dit orgaan is in de woorden van art. 4 lid 2 van de verordening. De minister van Justitie en Veiligheid gaat over de
detentiecentra. -/
def Asielorgaan.soort : Asielorgaan → Procedureverordening.Ontvanger
  | .ministerAsielEnMigratie | .vreemdelingentoezicht => .immigratiedienst
  | .ministerJustitieEnVeiligheid => .detentiecentrum
  | .korpschef => .politie
  | .coa => .opvangfaciliteit
  | .grensbewaking => .grenswachter

/-- **De lijst van art. 27a is volledig**: elke soort autoriteit die art. 4 lid 2 van de verordening ten minste eist, zit erin. -/
theorem art27a_lid2_volledig : Procedureverordening.art4_lid2_tenMinste.all (art27a_lid2_ontvangt.map (·.soort)).contains = true := by decide

/-- Een verzoek kan op zes plaatsen binnenkomen, maar er is er maar één die beslist, zoals art. 4 lid 1 van de verordening wil. -/
theorem art27a_eenBeslisser : (art27a_lid2_ontvangt.filter art27a_lid1_beslist).length = 1 := by decide

/-- Art. 32a: de minister kan een land als veilig aanwijzen, "overeenkomstig artikel 64, eerste lid, van de Procedureverordening" en alleen als de Unie dat
niet al heeft gedaan. -/
@[artikel "32a"]
def art32a_magAanwijzen (s : Procedureverordening.Uniestatus) (bezwaarCommissie : Bool) : Bool := Procedureverordening.art64_magNationaal s bezwaarCommissie

/-- De status van een veilig land van herkomst zolang niets is geschorst of verwijderd: aangewezen als het in bijlage II staat. -/
def uniestatusVolgensBijlage (land : String) : Procedureverordening.Uniestatus :=
  if Procedureverordening.bijlageII.contains land then .aangewezen else .nooitAangewezen

/-- **Voor Marokko en Tunesië is een Nederlandse aanwijzing niet meer mogelijk**: zij staan al op de lijst van de Unie. Voor een land dat daar niet op staat
kan het nog wel. Art. 32a noemt alleen lid 1 van art. 64, maar een geschorst land mag de minister door lid 2 evenmin aanwijzen. -/
theorem art32a_bijlageII :
    (∀ l ∈ ["Marokko", "Tunesië"], ∀ b, art32a_magAanwijzen (uniestatusVolgensBijlage l) b = false) ∧
    (∀ b, art32a_magAanwijzen (uniestatusVolgensBijlage "Ghana") b = true) ∧ ∀ b, art32a_magAanwijzen .geschorst b = false := by decide

end Wetgeving.Vreemdelingenwet2000
