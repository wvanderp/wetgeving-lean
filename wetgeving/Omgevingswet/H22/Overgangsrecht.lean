import wetgeving.Omgevingswet.H05.Vergunning

namespace Wetgeving.Omgevingswet

/-- Art. 22.8: een vergunning- of ontheffingsplicht uit een gemeentelijke verordening
werkt door als verbod in de zin van art. 5.1 lid 1 onder a voor zover art. 2.7 lid 1
de regels over het geval voorbehoudt aan het omgevingsplan. De kwalificatie onder
art. 2.7 lid 1 en de uitvoeringsregels is invoer. -/
def art22_8_geldtAlsVerbod (lokaleVergunningOfOntheffingVereist alleenInOmgevingsplan : Prop) : Prop :=
  lokaleVergunningOfOntheffingVereist ∧ alleenInOmgevingsplan

/-- Art. 22.8 en art. 5.1 lid 1 onder a: toets het voortgezette verbod met de
vergunningvrijstelling bij AMvB en een eventuele verleende omgevingsvergunning. -/
def art22_8_verboden (lokaleVergunningOfOntheffingVereist alleenInOmgevingsplan
    vergunningvrijBijAMvB vergunningVerleend : Prop) : Prop :=
  art5_1_lid1a_verboden (art22_8_geldtAlsVerbod lokaleVergunningOfOntheffingVereist
    alleenInOmgevingsplan) vergunningvrijBijAMvB vergunningVerleend

end Wetgeving.Omgevingswet
