import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Rechtshandelingen
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H04.Overige
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies

/-!
# De inlichtingendiensten en de Comptabiliteitswet 2016: dekmantelbedrijven en contracten van de toezichthouders
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- **Een gewone stichting van de Staat gaat langs de Kamers en de Rekenkamer, een dekmantelbedrijf van de AIVD langs geen van beide.** Art. 72 lid 4 zet voor het oprichten zowel art. 4.7 lid 1 onder a als lid 4 opzij. Voor een ander doel blijft alles gelden. -/
theorem dekmantel_zonderVoorhang (doel : Rechtspersoondoel) : (art72_lid4_voorhangNodig doel = Comptabiliteitswet2016.Deelneming.oprichten.voorhangNodig [] ↔ doel = .ander) ∧ Comptabiliteitswet2016.Deelneming.oprichten.voorhangNodig [] = true ∧ Comptabiliteitswet2016.Deelneming.oprichten.overlegRekenkamer = true ∧ art72_lid4_voorhangNodig .ondersteuningOperatie = false ∧
    Comptabiliteitswet2016.Deelneming.eigenVermogen.voorhangNodig [] = true := by cases doel <;> decide

/-- Het onderdeel van het Rijk waar een commissie onder valt: de commissie van toezicht is een college van de Comptabiliteitswet, de toetsingscommissie niet. -/
def College.rijksonderdeel (c : College) : Comptabiliteitswet2016.Rijksonderdeel := if c.commissieVanToezicht then .college .commissieVanToezicht else .ministerie

/-- **Waarom alleen de toetsingscommissie een eigen regel over contracten heeft.** Zij is geen college van de Comptabiliteitswet, dus zonder art. 34 lid 4 zou de minister tekenen voor het personeel van zijn eigen toetser. De commissie van toezicht handelt al zelf (art. 4.6 lid 2). -/
theorem voorzitter_waarNodig (c : College) : c.voorzitterVertegenwoordigtStaat = true ↔ Comptabiliteitswet2016.handeltNamensStaat c.rijksonderdeel false = .minister := by cases c <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
