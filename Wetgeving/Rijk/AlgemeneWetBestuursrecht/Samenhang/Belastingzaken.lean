import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.HogerBeroep
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.BezwaarEnBeroep
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.HogerBeroep

/-!
# De Algemene wet bestuursrecht en de Algemene wet inzake rijksbelastingen: hoger beroep

Bij het gerechtshof geldt naast de Awb ook hoofdstuk V van de Algemene wet inzake rijksbelastingen (art. 8:108 lid 3). De twee regelen
soms hetzelfde, met een ander einde.
-/

namespace Wetgeving.Awb

open AlgemeneWetInzakeRijksbelastingen (Procesfase art26c_beginpunt art27h_lid2_geldt art27h_lid3_opgeschort)

/-- Art. 8:106 lid 1, op dezelfde fasen toegepast als art. 27h: de termijn loopt nog, of op het hoger beroep "is beslist". -/
def art8_106_inFase (g : Besluitgrondslag) (naarGerechtshof nietTijdigBeroep : Bool) (f : Procesfase) : Bool :=
  art8_106_opgeschort g naarGerechtshof nietTijdigBeroep ([.termijnLoopt, .hogerBeroepLoopt].contains f)

/-- **In belastingzaken duurt de schorsing langer dan de Awb zegt.** Beide wetten schorsen de uitspraak van de rechtbank. Volgens de Awb
stopt dat als het hof beslist, volgens art. 27h lid 3 pas als de zaak onherroepelijk is. Alleen zolang cassatie nog kan, lopen zij uiteen. -/
theorem schorsing_tijdensCassatie (g : Besluitgrondslag) (n : Bool) (f : Procesfase) :
    (art8_106_inFase g true n f = art27h_lid3_opgeschort n f ↔ (f ≠ .cassatieOpen ∨ n = true)) ∧
    art8_106_inFase g true false .cassatieOpen = false ∧ art27h_lid3_opgeschort false .cassatieOpen = true := by
  cases n <;> cases f <;> simp [art8_106_inFase, art8_106_opgeschort, art27h_lid3_opgeschort]

/-- De dag waarna de termijn voor hoger beroep loopt: die van toezending (art. 6:8 en 8:79), tenzij het fiscale begin van art. 26c ook in
hoger beroep geldt. -/
@[artikel "8:108" 3]
def hogerBeroepBegint (r : Bestuursrechter) (dagtekening toegezonden : Dag) : Dag :=
  if art8_108_awrGeldt r && art27h_lid2_geldt "26c" 1 then art26c_beginpunt dagtekening toegezonden else toegezonden

/-- **De dagtekening telt in belastingzaken maar één keer.** Bij de rechtbank begint de termijn na de dagtekening van de uitspraak op bezwaar,
ook als die later is dan de toezending. In hoger beroep telt bij elke rechter de toezending, want art. 27h lid 2 noemt art. 26c niet.
Andere bepalingen uit de fiscale wet gaan wel mee, maar alleen bij het gerechtshof. -/
theorem hogerBeroep_vanafToezending (r : Bestuursrechter) (dagtekening toegezonden : Dag) (h : toegezonden < dagtekening) :
    hogerBeroepBegint r dagtekening toegezonden = toegezonden ∧ art26c_beginpunt dagtekening toegezonden = dagtekening ∧
    (art8_108_awrGeldt r && art27h_lid2_geldt "27e" 1) = (r == .gerechtshof) := by
  refine ⟨by simp [hogerBeroepBegint, art27h_lid2_geldt], ?_, by simp [art8_108_awrGeldt, art27h_lid2_geldt]⟩
  have : ¬ dagtekening < toegezonden := Nat.not_lt.mpr (Nat.le_of_lt h)
  simp [art26c_beginpunt, AlgemeneWetInzakeRijksbelastingen.beginpunt, this]

end Wetgeving.Awb
