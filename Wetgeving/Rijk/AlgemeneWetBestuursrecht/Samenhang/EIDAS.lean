import Wetgeving.Europa.VerordeningEIDAS.H01.Handtekening
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H02.ElektronischVerkeer

/-!
# De Awb en de eIDAS-verordening: welke handtekening telt

Art. 2:18 lid 2 Awb gebruikt de drie soorten van art. 3 onder 10, 11 en 12 van de verordening.
-/

namespace Wetgeving.Awb

open VerordeningEIDAS (Handtekening geavanceerdMet)

/-- De hoogste soort van art. 2:18 lid 2 waar een handtekening volgens de verordening op een dag onder valt; `none`: geen handtekening. -/
def soortVolgensEIDAS (h : Handtekening) (op : Datum) : Option Handtekeningsoort :=
  if h.gekwalificeerd op then some .gekwalificeerd
  else if h.geavanceerd then some .geavanceerd
  else if h.elektronisch then some .elektronisch
  else none

/-- **De ladder van de Awb is die van de verordening.** Een handtekening voldoet aan een geëiste soort precies als zij die soort heeft
volgens art. 3 van de verordening. -/
theorem soort_eidas (h : Handtekening) (op : Datum) (eis : Handtekeningsoort) :
    (soortVolgensEIDAS h op).any (·.voldoetAan eis) = match eis with
      | .elektronisch => h.elektronisch
      | .geavanceerd => h.geavanceerd
      | .gekwalificeerd => h.gekwalificeerd op := by
  have h1 := (h.oplopend op).1
  have h2 := (h.oplopend op).2
  unfold soortVolgensEIDAS
  cases hg : h.gekwalificeerd op <;> cases ha : h.geavanceerd <;> cases he : h.elektronisch <;> cases eis <;> simp_all <;> decide

/-- Een voorschrift dat de Awb toestaat, eist nooit meer dan art. 27 lid 3 van de verordening toelaat. -/
theorem art2_18_art27 (v : Handtekeningvoorschrift) (h : art2_18_lid2_toegestaan v = true) :
    VerordeningEIDAS.art27_lid3_toegestaan (v.soort == .gekwalificeerd) v.aanvullendeEisen = true := by
  obtain ⟨s, n, a⟩ := v
  cases s <;> cases n <;> cases a <;> simp_all [art2_18_lid2_toegestaan, VerordeningEIDAS.art27_lid3_toegestaan]

/-- **Een aanvraag met een oud certificaat zakt sinds 22 mei 2026 een trede**: zij is niet meer gekwalificeerd, maar nog wel geavanceerd. -/
theorem oudCertificaat_trede :
    soortVolgensEIDAS (geavanceerdMet .richtlijn1999 .richtlijn1999) ⟨2026, 5, 21⟩ = some .gekwalificeerd ∧
    soortVolgensEIDAS (geavanceerdMet .richtlijn1999 .richtlijn1999) ⟨2026, 5, 22⟩ = some .geavanceerd := by decide

end Wetgeving.Awb
