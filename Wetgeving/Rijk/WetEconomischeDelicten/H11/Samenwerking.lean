import Basis.Verwijzing

/-!
# Wet op de economische delicten, titel XI en XIA: contactambtenaren en samenwerking

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 58 en 58a. Van titel X (art. 56 en
57) is niets over.
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Art. 58: een lichaam met een publieke taak kan contactambtenaren benoemen als een minister het bevoegd
heeft verklaard en er overleg is met de Minister van Justitie. -/
@[artikel "58"]
def art58_magBenoemen (publiekeTaak bevoegdVerklaard overlegJustitie : Bool) : Bool :=
  publiekeTaak && bevoegdVerklaard && overlegJustitie

/-- Art. 58a leden 1 en 3: wie samenwerkt. -/
@[artikel "58a"]
inductive Art58a_Deelnemer where
  | opsporingsinstantie
  /-- Belast met bestuursrechtelijke handhaving van de wetten uit art. 1 en 1a. -/
  | bestuursorgaan
  | openbaarMinisterie
  deriving DecidableEq, Repr

/-- Art. 58a lid 1: voor wie de regels over samenwerking kunnen gelden. Het openbaar ministerie noemt lid 1
niet; dat overlegt mee (lid 3). -/
@[artikel "58a" 1]
def art58a_lid1_regelsVoor : Art58a_Deelnemer → Bool
  | .opsporingsinstantie | .bestuursorgaan => true
  | .openbaarMinisterie => false

/-- Art. 58a lid 1: de regels staan in of berusten op een AMvB en dienen een doelmatige handhaving. -/
@[artikel "58a" 1]
def art58a_lid1_grondslag (bijOfKrachtensAmvb doelmatigeHandhaving : Bool) : Bool :=
  bijOfKrachtensAmvb && doelmatigeHandhaving

/-- Art. 58a lid 2: waarover de regels "onder meer" kunnen gaan. -/
@[artikel "58a" 2]
inductive Art58a_Onderwerp where
  | strategieEnProgramma
  | afstemmingMetBestuursrechtelijkeHandhaving
  /-- De opsomming is niet uitputtend. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 58a lid 3: met wie de Minister van Justitie en Veiligheid regelmatig overlegt, naast de ministers die
het aangaat. -/
@[artikel "58a" 3]
def art58a_lid3_overlegMet : Art58a_Deelnemer → Bool
  | .bestuursorgaan | .openbaarMinisterie => true
  | .opsporingsinstantie => false

end Wetgeving.WetEconomischeDelicten
