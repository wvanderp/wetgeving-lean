import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Europa.AVG.H03.Informatie
import Wetgeving.Europa.AVG.H08.Rechtsmiddelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen

/-!
# Scenario: een camera in de kleedkamer

In een zwembad verstopt iemand een kleine camera in een sporttas en filmt mensen die zich omkleden. Wat staat daarop, en wat als de film wordt doorgestuurd?

Een kleedhokje ligt in een openbaar gebouw, maar is besloten zolang iemand het gebruikt (memorie van toelichting bij art. 139f Sr, over pashokjes). Of een beeld van iemand die zich
omkleedt "van seksuele aard" is, is een oordeel; het scenario gaat daarvan uit en laat ook zien wat er anders is als het niet zo is.

Artikelen: 139f, 139g, 252, 254ba en 441b Sr, 6, 17 en 82 AVG, 6:106 en 6:162 BW. De personen zijn verzonnen.
-/

namespace Wetgeving.WetboekVanStrafrecht.Scenarios.CameraInDeKleedkamer

/-- De verborgen camera in de sporttas. -/
def film : Beeld where
  plaats := .kleedhok true
  camera := .zelfVerstopt
  seksueel := true

/-- Twee misdrijven tegelijk: heimelijk filmen op een besloten plaats, en een seksueel beeld maken zonder recht. Op elk staat een jaar. -/
theorem uitkomst (l : Lezing441b) : film.strafbaar l = [art139f, art254ba_lid1] ∧ art139f.gevangenis = jaar 1 ∧ art254ba_lid1.gevangenis = jaar 1 := by
  cases l <;> decide

/-- **Variatie: kinderen in beeld.** Dan komt daar art. 252 bij, met zes jaar. -/
theorem kinderen (l : Lezing441b) : ({ film with kennelijkOnder18 := true }).strafbaar l = [art139f, art254ba_lid1, art252] ∧ art252.gevangenis = jaar 6 := by
  cases l <;> decide

/-- **Variatie: het hokje is niet in gebruik.** Iemand loopt er aangekleed langs: dan is het een openbare plaats, en is het een overtreding. -/
theorem hokjeLeeg (l : Lezing441b) : ({ film with plaats := .kleedhok false, seksueel := false }).strafbaar l = [art441b] := by cases l <;> decide

/-- **Variatie: de selfie van het winnende elftal.** Een speler houdt zijn telefoon zichtbaar omhoog; op de achtergrond staat een ploeggenoot in een handdoek. Niet heimelijk en niet seksueel, dus
niet strafbaar. Richt hij de telefoon openlijk op een naakte ploeggenoot die dat niet wil, dan wel. -/
theorem selfie (l : Lezing441b) : let telefoon := { film with plaats := .besloten, camera := .inDeHand, kenbaar := true }
    ({ telefoon with seksueel := false }).strafbaar l = [] ∧ telefoon.strafbaar l = [art254ba_lid1] := by cases l <;> decide

/-- **Variatie: het zwembad hangt zelf een camera op, met een bord.** Strafbaar is dat niet, toegestaan ook niet: tegen diefstal kan het anders, en de bezoeker weegt hier zwaarder. De beelden moeten weg. -/
theorem zwembadMetBord (l : Lezing441b) : ({ film with camera := .vast, kenbaar := true, seksueel := false }).strafbaar l = [] ∧
    AVG.rechtmatig (some (.gerechtvaardigdBelang false true false)) = false ∧ AVG.art17_wissen .onrechtmatigVerwerkt = true := by cases l <;> decide

/-- **Variatie: een vriend krijgt de film.** Hij maakte niets, maar wie weet waar zij vandaan komt en haar bewaart, is strafbaar. Zet hij haar online, dan verdubbelt de straf. Weet hij van niets, dan is
bewaren niet strafbaar. -/
theorem doorgestuurd : let vriend (weet deelt : Bool) := ({ inBezit := true, kentStrafbareHerkomst := weet, openbaarGemaakt := deelt } : Beeldmisbruik).toepasselijk
    vriend true false = some art254ba_lid1 ∧ vriend true true = some art254ba_lid2 ∧ vriend false false = none ∧
    art254ba_lid2.gevangenis = 2 * art254ba_lid1.gevangenis := by decide

/-- **Variatie: de film is niet seksueel.** Dan geldt art. 254ba niet, maar doorsturen en bewaren kan nog steeds strafbaar zijn: de film komt uit een misdrijf (art. 139f), en dus geldt art. 139g. Dat vraagt dat de vriend de
herkomst al bij het krijgen kende. Filmde iemand op straat, dan is het een overtreding en geen misdrijf: zo'n film houden of doorsturen valt buiten art. 139g. -/
theorem nietSeksueel (l : Lezing441b) : ({ film with seksueel := false }).strafbaar l = [art139f] ∧
    (let vriend (uitMisdrijf wistVooraf : Bool) := art139g_vervuld uitMisdrijf true wistVooraf false true false
     vriend (boek2.bevat art139f.plaats.artikel) true = true ∧ vriend (boek2.bevat art139f.plaats.artikel) false = false ∧
     vriend (boek2.bevat art441b.plaats.artikel) true = false) := by cases l <;> decide

/-- **Wat het slachtoffer kan.** De film is onrechtmatig, dus er is recht op schadevergoeding, ook voor het leed zelf. Dat leed moet er wel zijn. -/
theorem slachtoffer (l : Lezing441b) (leed : Bool) :
    BurgerlijkWetboek.art6_162_lid1_schadevergoeding (({ beeld := some film } : Opname).gedraging l true false) true leed = leed ∧
    (BurgerlijkWetboek.Smartengeldgrond.aantastingPersoon false false leed).recht = leed := by cases l <;> cases leed <;> decide

end Wetgeving.WetboekVanStrafrecht.Scenarios.CameraInDeKleedkamer
