import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Rechtshandelingen
import Wetgeving.Rijk.Kieswet.HA.Kiesraad

/-!
# De Kiesraad als college van de Comptabiliteitswet 2016

De Kiesraad is een van de elf colleges van art. 1.1 van die wet. Hij heeft een eigen begroting en handelt voor zijn taak zelf namens de Staat.
-/

namespace Wetgeving.Kieswet

/-- Wie volgens de Kieswet tekent, in de woorden van de Comptabiliteitswet. De voorzitter tekent als onderdeel van het college. -/
def VertegenwoordigerStaat.alsHandelaar : VertegenwoordigerStaat → Comptabiliteitswet2016.Handelaar
  | .voorzitterKiesraad | .kiesraad => .college .kiesraad
  | .minister => .minister

/-- **De Kiesraad koopt zelf zijn software, en zijn voorzitter neemt het personeel aan.** Voor zijn taak volgt dat al uit art. 4.6 lid 2 Comptabiliteitswet; art. A 8 lid 3 wijst voor arbeidsovereenkomsten binnen het college de voorzitter aan. Voor wat buiten de taak van de Kiesraad valt, tekent de minister. -/
theorem kiesraad_handeltZelf : (art_A8_lid3_vertegenwoordiger false true).alsHandelaar = Comptabiliteitswet2016.handeltNamensStaat (.college .kiesraad) false ∧ (art_A8_lid3_vertegenwoordiger true true).alsHandelaar = Comptabiliteitswet2016.handeltNamensStaat (.college .kiesraad) false ∧
    (art_A8_lid3_vertegenwoordiger false false).alsHandelaar = Comptabiliteitswet2016.handeltNamensStaat .ministerie false ∧ (Comptabiliteitswet2016.Begroting.college .kiesraad).beheerder .vakminister = .binnenlandseZaken := by decide

end Wetgeving.Kieswet
