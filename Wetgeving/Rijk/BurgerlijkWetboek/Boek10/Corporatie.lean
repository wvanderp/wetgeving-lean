import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.VerbodenRechtspersoon

/-!
# Burgerlijk Wetboek Boek 10, art. 10:122: een buitenlandse organisatie in strijd met de openbare orde

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:122 lid 1: de rechtbank Midden-Nederland verklaart op verzoek van het openbaar ministerie voor recht dat een corporatie "die niet is een
Nederlandse rechtspersoon" in strijd is met de openbare orde "als bedoeld in artikel 20 van Boek 2". -/
@[artikel "10:122" 1, artikel "10:122" 3]
def art10_122_verklaring (verzoekOM nederlandseRechtspersoon : Bool) (w : Werkzaamheid) : Bool :=
  verzoekOM && !nederlandseRechtspersoon && w.inStrijdMetOpenbareOrde

/-- Art. 10:122 lid 2: de verklaring werkt tegen iedereen "met ingang van de eerste dag na de dag van de uitspraak". -/
@[artikel "10:122" 2]
def art10_122_lid2_werkt (uitspraak op : Dag) : Bool := decide (uitspraak < op)

/-- Op de dag van de uitspraak zelf werkt de verklaring nog niet, de dag erna wel. -/
theorem art10_122_lid2_dagErna (u : Dag) : art10_122_lid2_werkt u u = false ∧ art10_122_lid2_werkt u (u + 1) = true := by simp [art10_122_lid2_werkt]

/-- **Dezelfde maatstaf, een andere weg.** Een Nederlandse vereniging wordt verboden (art. 2:20), over een buitenlandse organisatie volgt een verklaring. -/
theorem art10_122_naastArt2_20 (om : Bool) (w : Werkzaamheid) : art10_122_verklaring om false w = art2_20_lid1_verbieden om w ∧
    art10_122_verklaring om true w = false := by simp [art10_122_verklaring, art2_20_lid1_verbieden]

end Wetgeving.BurgerlijkWetboek
