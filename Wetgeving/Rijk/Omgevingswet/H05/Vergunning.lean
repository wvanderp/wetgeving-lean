import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

namespace Wetgeving.Omgevingswet

/-- Art. 5.1 lid 1 onder a: voor een omgevingsplanactiviteit is een omgevingsvergunning
vereist, behoudens een bij AMvB aangewezen vergunningvrij geval. -/
@[artikel "5.1" 1]
def art5_1_lid1a_vergunningplicht (omgevingsplanactiviteit vergunningvrijBijAMvB : Prop) : Prop :=
  omgevingsplanactiviteit ∧ ¬ vergunningvrijBijAMvB

/-- Art. 5.1 lid 1 onder a: overtreding van het verbod voor een omgevingsplanactiviteit
waarvoor de vereiste vergunning ontbreekt. -/
@[artikel "5.1" 1]
def art5_1_lid1a_verboden (omgevingsplanactiviteit vergunningvrijBijAMvB vergunningVerleend : Prop) : Prop :=
  art5_1_lid1a_vergunningplicht omgevingsplanactiviteit vergunningvrijBijAMvB ∧ ¬ vergunningVerleend

/-- Art. 5.1 lid 2: een activiteit uit dit lid, zoals een bouwactiviteit (a) of een milieubelastende activiteit (b), is alleen vergunningplichtig in
een geval dat bij algemene maatregel van bestuur is aangewezen; bij lid 1 is het andersom. -/
@[artikel "5.1" 2]
def art5_1_lid2_vergunningplicht (activiteitUitLid2 aangewezenBijAMvB : Bool) : Bool := activiteitUitLid2 && aangewezenBijAMvB

/-- Art. 5.8: bij een aanvraag voor één activiteit beslist het college, tenzij een ander
bestuursorgaan is aangewezen op grond van art. 5.9, 5.9a, 5.10, 5.11 of 5.13.
Het resultaat van die aanwijzingsregels is invoer. -/
@[artikel "5.8"]
def art5_8_bevoegdGezag {Orgaan : Type} (college : Orgaan) (anderAangewezen : Option Orgaan) : Orgaan :=
  anderAangewezen.getD college

end Wetgeving.Omgevingswet
