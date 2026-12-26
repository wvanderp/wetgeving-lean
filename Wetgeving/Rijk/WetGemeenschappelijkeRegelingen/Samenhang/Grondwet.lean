import Wetgeving.Rijk.Grondwet.H07.Decentraal
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vergadering
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vernietiging

/-!
# Hoe de Wet gemeenschappelijke regelingen de Grondwet uitvoert (art. 134 en 135)

Art. 135 Grondwet laat de wet regelen hoe openbare lichamen samenwerken, "waarbij in de instelling van een nieuw openbaar lichaam kan worden voorzien". Op dat lichaam is art. 134 lid 2 en 3 van toepassing.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- De grondslag van een samenwerking: deze wet, als zij er een hoofdstuk voor heeft. -/
@[artikel "1" 1]
def Deelnemers.grondslag (d : Deelnemers) : Option Grondwet.Grondslag := d.hoofdstuk.map fun _ => .wet

/-- **Voor elke samenwerking van twee gemeenten, provincies of waterschappen, of van een mengvorm, geeft de wet de regels die art. 135 Grondwet vraagt.** Voor een eiland met een gemeente doet zij dat niet. -/
theorem art135_uitgevoerd (d : Deelnemers) : Grondwet.art135_samenwerking.nageleefd d.grondslag = d.hoofdstuk.isSome ∧ Grondwet.art135_samenwerking.nageleefd (Deelnemers.grondslag { gemeenten := 1, caribisch := 1 }) = false := by
  constructor
  · unfold Deelnemers.grondslag; cases d.hoofdstuk <;> rfl
  · decide

/-- **Twee gemeenten kunnen samen een nieuw openbaar lichaam oprichten, maar geen nieuwe gemeente.** Art. 134 Grondwet laat het eerste aan een regeling krachtens de wet over; voor het tweede is een wet nodig. -/
theorem nieuwLichaam (k : Vormkeuze) (h : Hoofdstuk) : k.mogelijk h .openbaarLichaam = true ∧ Vorm.openbaarLichaam.rechtspersoon = true ∧ (Grondwet.instelling .ander).toegestaan .krachtensWet = true ∧
    (Grondwet.instelling .gemeente).toegestaan .krachtensWet = false := ⟨rfl, rfl, by decide, by decide⟩

/-- De gronden van de Awb als gronden van de Grondwet. -/
def grondwettelijkeGrond : Awb.Vernietigingsgrond → Grondwet.Vernietigingsgrond
  | .recht _ => .strijdMetRecht
  | .algemeenBelang => .strijdMetAlgemeenBelang

/-- **Elke vernietiging die deze wet toelaat, mag van de Grondwet**, ook die door gedeputeerde staten: art. 134 lid 3 vraagt voor zo'n lichaam geen koninklijk besluit, anders dan art. 132 lid 4 voor een gemeente. -/
theorem vernietiging_grondwettig (h : Hoofdstuk) (o : Overdragers) (v : Vernietiger) (s : Gemeentewet.Beslissingssoort) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (d : Dag)
    (_ : kanVernietigen h o v s b g d = true) : Grondwet.vernietigingToegestaan .ander (v == .kroon) (grondwettelijkeGrond g) = true ∧ Grondwet.vernietigingToegestaan .gemeente false (grondwettelijkeGrond g) = false := by
  cases g <;> exact ⟨rfl, rfl⟩

/-- De openbaarheid van vergaderingen regelt de wet zelf voor het openbaar lichaam, zoals art. 134 lid 2 Grondwet vraagt. Een gemeenschappelijk orgaan is geen openbaar lichaam, dus daar hoeft het niet. -/
theorem openbaarheid_geregeld (g : Getroffen) : Grondwet.art133_134_regeling.nageleefd (if inBeginselOpenbaar .openbaarLichaam g then some .wet else none) = true ∧ Grondwet.art135_art134Lid 2 = true ∧ Grondwet.art135_art134Lid 1 = false ∧
    Vorm.gemeenschappelijkOrgaan.rechtspersoon = false := by cases g <;> decide

end Wetgeving.WetGemeenschappelijkeRegelingen
