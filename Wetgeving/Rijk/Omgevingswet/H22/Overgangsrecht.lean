import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H05.Vergunning

namespace Wetgeving.Omgevingswet

/-- Art. 22.8: een vergunning- of ontheffingsplicht uit een gemeentelijke verordening
werkt door als verbod in de zin van art. 5.1 lid 1 onder a voor zover art. 2.7 lid 1
de regels over het geval voorbehoudt aan het omgevingsplan. De kwalificatie onder
art. 2.7 lid 1 en de uitvoeringsregels is invoer. -/
@[artikel "22.8"]
def art22_8_geldtAlsVerbod (lokaleVergunningOfOntheffingVereist alleenInOmgevingsplan : Prop) : Prop :=
  lokaleVergunningOfOntheffingVereist ∧ alleenInOmgevingsplan

/-- Art. 22.8 en art. 5.1 lid 1 onder a: toets het voortgezette verbod met de
vergunningvrijstelling bij AMvB en een eventuele verleende omgevingsvergunning. -/
@[artikel "22.8"]
def art22_8_verboden (lokaleVergunningOfOntheffingVereist alleenInOmgevingsplan
    vergunningvrijBijAMvB vergunningVerleend : Prop) : Prop :=
  art5_1_lid1a_verboden (art22_8_geldtAlsVerbod lokaleVergunningOfOntheffingVereist
    alleenInOmgevingsplan) vergunningvrijBijAMvB vergunningVerleend

/-- Een vergunningplicht uit een verordening werkt alleen als verbod door als alles klopt: de regel hoort in het omgevingsplan, het geval is niet
vergunningvrij en er is geen vergunning. -/
theorem art22_8_verboden_iff (v a vrij verleend : Prop) :
    art22_8_verboden v a vrij verleend ↔ v ∧ a ∧ ¬ vrij ∧ ¬ verleend := by
  simp [art22_8_verboden, art5_1_lid1a_verboden, art5_1_lid1a_vergunningplicht, art22_8_geldtAlsVerbod, and_assoc]

/-- Inwerkingtreding van de wet (jaar, maand, dag; Stb. 2023, 89 en 113). De APV verwijst in 4:1,
4:5, 4:6a, 4:13, 5:5 en 5:34 naar wetten "zoals die luidden direct voorafgaand aan de
inwerkingtreding van de Omgevingswet": dat is de tekst van 31 december 2023. -/
def inwerkingtreding : Nat × Nat × Nat := (2024, 1, 1)

/-- Laatste dag van het oude recht. -/
def laatsteDagOudRecht : Nat × Nat × Nat := (2023, 12, 31)

/-- Art. 22.8, als berekening: de bepaling uit de gemeentelijke verordening eist een vergunning of
ontheffing voor een geval dat volgens art. 2.7 lid 1 alleen in het omgevingsplan mag staan. Welke
gevallen dat in de overgangsfase zijn, bepaalt art. 2.1a Omgevingsbesluit. -/
@[artikel "22.8"]
def art22_8_isOmgevingsvergunning (lokaleVergunningOfOntheffingVereist alleenInOmgevingsplan : Bool) :
    Bool :=
  lokaleVergunningOfOntheffingVereist && alleenInOmgevingsplan

theorem art22_8_isOmgevingsvergunning_iff (v a : Bool) :
    art22_8_isOmgevingsvergunning v a = true ↔ art22_8_geldtAlsVerbod (v = true) (a = true) := by
  simp [art22_8_isOmgevingsvergunning, art22_8_geldtAlsVerbod]

end Wetgeving.Omgevingswet
