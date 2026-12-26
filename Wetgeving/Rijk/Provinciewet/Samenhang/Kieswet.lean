import Wetgeving.Rijk.Kieswet.HC.Zittingsduur
import Wetgeving.Rijk.Kieswet.HV.Opvolging
import Wetgeving.Rijk.Provinciewet.H02.DigitaalVergaderen

/-!
# Provinciale staten in de Kieswet en de Provinciewet

De Kieswet zegt wie mag kiezen, wie opvolgt en wanneer de leden aftreden; de Provinciewet wie lid kan zijn, met hoeveel zij zijn en wanneer de nieuwe staten beginnen.
-/

namespace Wetgeving.Provinciewet

/-- **Wie voor provinciale staten mag kiezen, mag er ook in, en omgekeerd**, gerekend op dezelfde dag: art. 10 is gelijk aan art. B 2 Kieswet. -/
theorem art10_kieswetB2 {G : Type} (p : Kieswet.Persoon G) (provincie : G → Bool) (d : Datum) : art10_vereisten p provincie d = Kieswet.art_B2_kiesgerechtigd provincie p ⟨d, d⟩ := by
  simp only [art10_vereisten, Kieswet.art_B2_kiesgerechtigd, Kieswet.Persoon.achttien]
  cases p.nederlander <;> cases p.woontIn provincie <;> rfl

/-- **Een zetel in provinciale staten blijft leeg als de lijst is uitgeput.** Bij minder dan negentien leden gaat hij naar een andere lijst (art. W 4 Kieswet), maar provinciale staten hebben er altijd minstens 39. -/
theorem art8_kieswetW4 (inwoners : Nat) (u : Bool) : Kieswet.art_W4_lid1_andereLijst .provincialeStaten (art8_lid1_statenleden inwoners) u = false := by
  have h := art8_lid1_uitkomst inwoners
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  have h2 : ¬ art8_lid1_statenleden inwoners < 19 := by omega
  simp [Kieswet.art_W4_lid1_andereLijst, h2]

/-- **Een statenlid dat zijn zetel verloor door een verboden handeling, kan hem niet als opvolger terugkrijgen**: art. W 2 lid 1 onder h Kieswet leest art. 12. Bij de volgende gewone verkiezing is hij weer benoembaar. -/
theorem art12_kieswetW2 (f : Kieswet.Opvolgingsfeiten) (vervallenVerklaard : Bool) (h : f.h_nietBenoembaar = !art12_benoembaar true vervallenVerklaard) :
    (Kieswet.art_W2_inAanmerking f = true → vervallenVerklaard = false) ∧ art12_benoembaar false vervallenVerklaard = true := by
  cases vervallenVerklaard
  · simp [art12_benoembaar]
  · simp [art12_benoembaar] at h
    simp [Kieswet.art_W2_inAanmerking, h, art12_benoembaar]

/-- Art. X 7 Kieswet: vervallenverklaring van een statenlid na een handeling die art. 15 lid 1 verbiedt en waarvoor geen ontheffing is. -/
@[artikel "15" 1]
def lidmaatschapVervalt (h : Gemeentewet.Art15_Handeling) (ontheffing gelegenheidVerdediging beroepAfgelopen : Bool) : Bool :=
  Kieswet.art_X8_vervallenWerkt (art15_verboden h ontheffing) gelegenheidVerdediging beroepAfgelopen

/-- Zaken doen met de provincie kost de zetel, tenzij de minister ontheffing gaf; een geschil voeren tegen de provincie altijd. Steeds pas na een kans op verdediging en als het beroep voorbij is. -/
theorem lidmaatschapVervalt_wanneer (o v b : Bool) : lidmaatschapVervalt (.gaatAan .aannemenVanWerk) o v b = (!o && v && b) ∧ lidmaatschapVervalt .advocaatOfAdviseurInGeschil o v b = (v && b) ∧
    lidmaatschapVervalt (.gemachtigdeInGeschil false) o v b = false := by cases o <;> cases v <;> cases b <;> decide

/-- **De staten van 2027**: zij beginnen op woensdag 31 maart 2027, de dag waarop de oude leden aftreden (art. C 4 Kieswet). Hun aantal volgt uit het inwonertal van 1 januari 2026. Digitaal beginnen kan niet, hoewel art. 19a
dan geldt. -/
theorem staten2027 : Kieswet.statenjaar 2027 = true ∧ art18_eersteVergadering (Kieswet.art_C1_lid2_aftreden 2027) = Datum.nr ⟨2027, 3, 31⟩ ∧ art1_lid2_peildatum ⟨2027, 3, 17⟩ = ⟨2026, 1, 1⟩ ∧
    (DigitaleVergadering.mk true true 0 24 true [.eersteVergadering]).toegestaan ⟨2027, 3, 31⟩ = false ∧ (DigitaleVergadering.mk true true 0 24 true [.ander]).toegestaan ⟨2027, 3, 31⟩ = true := by decide +kernel

end Wetgeving.Provinciewet
