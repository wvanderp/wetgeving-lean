import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Europa.AVG.H03.Informatie
import Wetgeving.Rijk.Auteurswet.H02.Straf
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen

/-!
# Scenario: met een pencamera over straat

Iemand koopt een pen met een ingebouwde camera, steekt hem in de borstzak en loopt filmend door de winkelstraat. Niemand ziet dat hij filmt. Mag dat?

Het antwoord hangt af van wat hij wil filmen. Gaat het om de straat, dan is er niets strafbaars. Volgt hij iemand, dan komt art. 441b Sr in beeld, en is de vraag of een camera die in de
fabriek in een pen is gebouwd, "aangebracht" is. De variaties veranderen telkens één ding: de camera, de plek, het doel, het geluid of wat er daarna met de film gebeurt.

Artikelen: 139b, 139f, 254ba, 441a en 441b Sr, 2, 6 en 13 AVG, 21 en 35 Auteurswet. De persoon is verzonnen.
-/

namespace Wetgeving.WetboekVanStrafrecht.Scenarios.PencameraOpStraat

/-- De film van de winkelstraat: voorbijgangers komen toevallig in beeld. -/
def straat : Beeld where
  plaats := .publiek
  camera := .ingebouwd
  gerichtOpPersonen := false

/-- Dezelfde pen, maar nu loopt hij achter één vrouw aan om haar te filmen. -/
def achtervolging : Beeld := { straat with gerichtOpPersonen := true }

/-- De straat filmen is niet strafbaar. Iemand volgen wel, als een camera in een pen "aangebracht" is; moet de filmer daar zelf iets voor hebben gedaan, dan niet. -/
theorem uitkomst : (∀ l, straat.strafbaar l = []) ∧ achtervolging.strafbaar .inVoorwerp = [art441b] ∧ achtervolging.strafbaar .eigenHandeling = [] := by
  refine ⟨fun l => straatbeeld_vrij l _ rfl, by decide, by decide⟩

/-- **Variatie: een andere camera.** Met de telefoon openlijk of half verstopt in de hand is het geen overtreding. Snijdt hij een gat in zijn tas voor de lens, dan is het dat zeker. -/
theorem andereCamera (l : Lezing441b) : ({ achtervolging with camera := .inDeHand }).strafbaar l = [] ∧
    ({ achtervolging with camera := .zelfVerstopt }).strafbaar l = [art441b] := by cases l <;> decide

/-- **Variatie: onder een rok.** Dan maakt de lezing niet meer uit: het is een misdrijf, ook op straat en ook met een telefoon. -/
theorem onderEenRok (l : Lezing441b) (c : Cameraplaats) : art254ba_lid1 ∈ ({ achtervolging with seksueel := true, camera := c }).strafbaar l :=
  seksueel_ookOpenlijk l _ rfl rfl rfl

/-- **Variatie: door het raam.** Hij staat op de stoep, maar filmt iemand in de huiskamer. Waar de gefilmde is, telt: dus een misdrijf met een jaar cel, in elke lezing. -/
theorem doorHetRaam (l : Lezing441b) : ({ achtervolging with plaats := .woning }).strafbaar l = [art139f] := by cases l <;> decide

/-- **Variatie: een bord om zijn nek.** Wie duidelijk laat zien dat hij filmt, pleegt geen heimelijk filmen. -/
theorem metBord (l : Lezing441b) : ({ achtervolging with kenbaar := true }).strafbaar l = [] := kenbaar_nietHeimelijk l _ rfl rfl

/-- **Variatie: een journalist.** Hij filmt een straatroof waarover hij bericht. Kon het alleen zo, dan is het niet wederrechtelijk; had hij ook openlijk kunnen filmen, dan blijft het een
overtreding. -/
theorem journalist : let met (geenAndereWeg : Bool) := { achtervolging with wederrechtelijk := !nieuwsgaring_rechtmatig true geenAndereWeg true }
    (met true).strafbaar .inVoorwerp = [] ∧ (met false).strafbaar .inVoorwerp = [art441b] := by decide

/-- **Variatie: de pen neemt ook geluid op.** Filmen van de straat is vrij, maar het gesprek van twee voorbijgangers opnemen is een misdrijf. Zijn eigen praatje met de bakker mag hij opnemen. -/
theorem metGeluid (l : Lezing441b) :
    ({ beeld := some straat, geluid := some { rol := .buitenstaander, besloten := false } } : Opname).strafbaar l = [art139b] ∧
    ({ beeld := some straat, geluid := some { rol := .deelnemer, besloten := false } } : Opname).strafbaar l = [] := by cases l <;> decide

/-- **Variatie: de film gaat online.** Thuis bekijken valt buiten de AVG, als het zuiver persoonlijk is. Op een openbaar account geldt zij wel: dan is een grondslag nodig, en had hij de mensen
bij het filmen moeten inlichten. Dat dat op straat niet kan, is geen excuus. Verzet iemand zich met een redelijk belang, dan kost het tonen van zijn portret ook een boete. -/
theorem online : ({ buitengebied := some (.huishoudelijk true true) } : AVG.Verwerking).avgGeldt = false ∧
    ({ buitengebied := some (.huishoudelijk true false) } : AVG.Verwerking).avgGeldt = true ∧ AVG.rechtmatig none = false ∧
    ({ onmogelijkOfOnevenredig := true, openbaarGemaakt := true } : AVG.Inlichting).voldaan = false ∧
    (Auteurswet.art35_straf (.zonderOpdracht true) true).isSome = true ∧ (Auteurswet.art35_straf (.zonderOpdracht true) false).isSome = false := by decide

/-- **Variatie: de verkoper.** De pen verkopen mag. Ongevraagd adverteren dat je er stiekem gesprekken mee kunt opnemen is een overtreding. Prijst de advertentie alleen het stiekem *filmen* aan, dan
staat daar niets op: art. 441a noemt gesprekken en gegevens, geen beeld. -/
theorem verkoper : let advertentie (gesprekken : Bool) := art441a_vervuld true true true gesprekken
    advertentie true = true ∧ advertentie false = false ∧ art441a.hechtenis = art441b.hechtenis := by decide

end Wetgeving.WetboekVanStrafrecht.Scenarios.PencameraOpStraat
