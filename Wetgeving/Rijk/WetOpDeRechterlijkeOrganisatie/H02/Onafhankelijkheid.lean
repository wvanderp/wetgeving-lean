import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Wet op de rechterlijke organisatie: afblijven van zaken (art. 23 lid 2–3, 24 lid 2, 96 en 109)

Vijf bepalingen zeggen in dezelfde woorden dat een bestuurder "niet treedt in de procesrechtelijke behandeling van, de inhoudelijke beoordeling van
alsmede de beslissing in een concrete zaak", soms met de toevoeging "of in categorieën van zaken".

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Wie iets met de rechtspraak te maken heeft zonder recht te spreken, en bij welke taak. -/
@[artikel "23" 2, artikel "23" 3, artikel "24" 2, artikel "96" 1, artikel "96" 2, artikel "109"]
inductive Bestuurshandeling where
  /-- Art. 23 lid 2: leiding, organisatie en bedrijfsvoering door het gerechtsbestuur. -/
  | bestuurBedrijfsvoering
  /-- Art. 23 lid 3: juridische kwaliteit en uniforme rechtstoepassing. -/
  | bestuurJuridischeKwaliteit
  /-- Art. 24: aanwijzingen aan ambtenaren van het gerecht. -/
  | bestuurAanwijzing
  /-- Art. 94, 95 en 96 lid 1: de Raad ondersteunt uniforme rechtstoepassing en adviseert over wetgeving. -/
  | raadKwaliteitOfAdvies
  /-- Art. 96 lid 2: al het andere wat de Raad doet. -/
  | raadOverig
  /-- Art. 109: elke bevoegdheid van Onze Minister uit deze wet. -/
  | minister
  deriving DecidableEq, Repr

/-- Waarop iemand invloed wil uitoefenen. -/
inductive Bemoeienis where
  | concreteZaak | categorieVanZaken
  /-- Iets anders, zoals huisvesting. -/
  | geenZaken
  deriving DecidableEq, Repr

/-- **Mag het?** Alleen bij juridische kwaliteit ontbreken de categorieën van zaken in het verbod. -/
@[artikel "23" 2, artikel "23" 3, artikel "24" 2, artikel "94", artikel "96" 1, artikel "96" 2, artikel "109"]
def Bestuurshandeling.toegestaan (h : Bestuurshandeling) : Bemoeienis → Bool
  | .geenZaken => true
  | .concreteZaak => false
  | .categorieVanZaken => h == .bestuurJuridischeKwaliteit || h == .raadKwaliteitOfAdvies

/-- **In een zaak die loopt, mengt niemand zich**: niet het bestuur, niet de Raad en niet de minister. -/
theorem concreteZaak_nooit (h : Bestuurshandeling) : h.toegestaan .concreteZaak = false := rfl

/-- **Afspraken over soorten zaken mogen wel gemaakt, maar niet opgelegd worden.** Zo mag een bestuur landelijke uitgangspunten voor straffen
bespreken, maar geen aanwijzing geven om die te volgen. -/
theorem categorie_welBesproken (h : Bestuurshandeling) :
    h.toegestaan .categorieVanZaken = true ↔ h = .bestuurJuridischeKwaliteit ∨ h = .raadKwaliteitOfAdvies := by cases h <;> decide

/-- Aan wie Onze Minister iets opdraagt op grond van deze wet. -/
@[artikel "109", artikel "127"]
inductive Aanwijzingsontvanger where
  /-- Art. 93: aan de Raad, over de gerechten. -/
  | raadVoorDeRechtspraak
  /-- Art. 127: aan het openbaar ministerie. -/
  | openbaarMinisterie
  deriving DecidableEq, Repr

/-- Mag de minister zich met een concrete zaak bemoeien? Interpretatiekeuze: art. 109 staat bij de Raad voor de rechtspraak en beschermt het werk van de
rechter; de "bijzondere aanwijzingen" van art. 127 aan het openbaar ministerie blijven mogelijk. -/
@[artikel "109", artikel "127"]
def ministerInConcreteZaak : Aanwijzingsontvanger → Bool
  | .raadVoorDeRechtspraak => Bestuurshandeling.minister.toegestaan .concreteZaak
  | .openbaarMinisterie => true

/-- Naar de letter geldt art. 109 voor alle "bevoegdheden, toegedeeld bij of krachtens deze wet", dus ook voor die van art. 127. -/
@[artikel "109"]
def ministerInConcreteZaakLetterlijk (_ : Aanwijzingsontvanger) : Bool := Bestuurshandeling.minister.toegestaan .concreteZaak

/-- **Letterlijk gelezen maakt art. 109 een aanwijzing om (niet) te vervolgen onmogelijk**, terwijl art. 128 haar uitvoerig regelt. Alleen daar verschillen
de lezingen. -/
theorem art109_letterlijk (o : Aanwijzingsontvanger) : ministerInConcreteZaak o ≠ ministerInConcreteZaakLetterlijk o ↔ o = .openbaarMinisterie := by
  cases o <;> decide

end Wetgeving.WetOpDeRechterlijkeOrganisatie
