import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Bevelen
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H06.Geschillen

/-!
# Samenhang: een eis tot naleving en het instemmingsrecht van de ondernemingsraad

Voor een regeling over arbeidsomstandigheden heeft de werkgever instemming nodig (art. 27 lid 1 onder d Wet op de ondernemingsraden). Stelt de toezichthouder over hetzelfde onderwerp een eis (art. 27 van deze wet), dan
sluit art. 36 lid 4 Wet op de ondernemingsraden de weg naar de kantonrechter af.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open WetOpDeOndernemingsraden (Kantonverzoek Regelingsbesluit Orgaan)

/-- Is er over dezelfde aangelegenheid een geldige eis gesteld over een bepaling waarover dat kan? -/
def eisGesteld (e : Option Eis) (artikel : WetEconomischeDelicten.Nummer) (lid : Option Nat) : Bool := e.any (·.geldig) && eisMogelijk artikel lid

/-- **Een eis van de inspectie gaat boven het overleg.** Weigert de raad in te stemmen met een maatregel die de toezichthouder eist, dan kan geen van beiden nog naar de kantonrechter; zonder eis kan dat wel. De instemming
zelf blijft volgens de tekst nodig. -/
theorem eis_sluitKantonrechter (e : Eis) (h : e.geldig = true) : (Kantonverzoek.toestemming27 (eisGesteld (some e) nr!"3" (some 1))).ontvankelijk = false ∧
    (Kantonverzoek.nietigheid27 (eisGesteld (some e) nr!"3" (some 1))).ontvankelijk = false ∧ (Kantonverzoek.toestemming27 (eisGesteld none nr!"3" (some 1))).ontvankelijk = true ∧
      (Regelingsbesluit.mk .arbeidsomstandigheden true false false).instemmingNodig = true := by
  have : eisMogelijk nr!"3" (some 1) = true := by decide
  simp [eisGesteld, h, this, Kantonverzoek.ontvankelijk, Regelingsbesluit.instemmingNodig]

/-- Over de meldplicht bij ongevallen (art. 9) kan geen eis worden gesteld. Daar blijft de weg naar de kantonrechter dus altijd open. -/
theorem melden_geenEis (e : Option Eis) (l : Fin 6) : (Kantonverzoek.toestemming27 (eisGesteld e nr!"9" (some l.1))).ontvankelijk = true := by
  have : ∀ l : Fin 6, eisMogelijk nr!"9" (some l.1) = false := by decide
  simp [eisGesteld, this l, Kantonverzoek.ontvankelijk]

/-- **Ook de kleinste personeelsvertegenwoordiging beslist mee over arbeidsomstandigheden.** Waar art. 13 lid 1 haar instemming vraagt voor de preventiemedewerker, geeft art. 35d lid 2 Wet op de ondernemingsraden haar dat recht ook voor elke
regeling over arbeidsomstandigheden. -/
theorem vertegenwoordiging_arbo (n : Nat) (t : WetOpDeOndernemingsraden.Instemmingstraject) (ht : t.gedekt = false) (b : WetOpDeOndernemingsraden.Nietigheidsberoep) (hb : b.tijdig = true) :
    Orgaan.kleinePersoneelsvertegenwoordiging.instemmingOver .arbeidsomstandigheden = true ∧ keuzePreventiemedewerker ⟨true, n⟩ false t (some b) = .nietig :=
  ⟨by decide +kernel, (preventiemedewerker_instemming n t ht b hb).1⟩

end Wetgeving.Arbeidsomstandighedenwet
