import Basis.Verwijzing
import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking

/-!
# Gemeentewet: bekendmaking van verordeningen op 28 april 2020

Bron: BWBR0005416, toestand 2020-01-01_0, geldend op 28 april 2020. Art. 139 leden 1 en 3 en 142.

Dit is **historisch recht**. De APV Nissewaard is op 28 april 2020 bekendgemaakt (Gemeenteblad 2020,
107666). Of zij door APV 6:6 op 29 april in werking trad, volgt uit deze tekst. Voor latere
wijzigingen geldt de Bekendmakingswet.
-/

namespace Wetgeving.Gemeentewet

open Wetgeving.Bekendmakingswet (Plaatsing)

/-- Art. 139 lid 1 (2020): een algemeen verbindend voorschrift verbindt pas na bekendmaking in het
gemeenteblad. -/
@[artikel "139" 1]
def art139_2020_bekendgemaakt (p : Plaatsing) : Bool := p.blad == .gemeenteblad

/-- Art. 142 (2020): inwerkingtreding op de achtste dag na die van de bekendmaking, "tenzij in deze
besluiten daarvoor een ander tijdstip is aangewezen". `none` zonder bekendmaking. Een aangewezen dag
vóór de bekendmaking kan niet vóór die dag verbinden (art. 139 lid 1). -/
@[artikel "142"]
def art142_2020_inwerkingtreding (p : Plaatsing) (aangewezen : Option Dag) : Option Dag :=
  if art139_2020_bekendgemaakt p then some (max p.datum (aangewezen.getD (p.datum + 8))) else none

/-- APV 6:6 wijst "de dag na de dag van bekendmaking" aan. Art. 142 staat dat toe. -/
theorem art142_2020_dagNaBekendmaking (d : Dag) :
    art142_2020_inwerkingtreding ⟨.gemeenteblad, d⟩ (some (d + 1)) = some (d + 1) := by
  have h : max d (d + 1) = d + 1 := Nat.max_eq_right (Nat.le_succ d)
  simp [art142_2020_inwerkingtreding, art139_2020_bekendgemaakt, h]

/-- Het oude recht en de Bekendmakingswet geven voor een verordening in het gemeenteblad dezelfde dag. -/
theorem art142_2020_gelijkAanBekendmakingswet (d : Dag) (a : Option Dag) :
    art142_2020_inwerkingtreding ⟨.gemeenteblad, d⟩ a =
      Bekendmakingswet.verordening_inwerkingtreding ⟨.gemeenteblad, d⟩ a := by
  cases a <;>
    simp [art142_2020_inwerkingtreding, art139_2020_bekendgemaakt,
      Bekendmakingswet.verordening_inwerkingtreding, Bekendmakingswet.art6_bekendgemaakt,
      Bekendmakingswet.art4_5_6_voorgeschrevenBlad, Bekendmakingswet.art2_blad,
      Bekendmakingswet.art10_lid2_inwerkingtreding, Nat.max_comm, Nat.max_eq_right]

set_option maxRecDepth 8000 in
/-- Bekendgemaakt op 28 april 2020: in werking op 29 april 2020. -/
example : art142_2020_inwerkingtreding ⟨.gemeenteblad, Datum.nr ⟨2020, 4, 28⟩⟩
    (some (Datum.nr ⟨2020, 4, 28⟩ + 1)) = some (Datum.nr ⟨2020, 4, 29⟩) := by decide

end Wetgeving.Gemeentewet
