import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bekendmaking

/-!
# Wet gemeenschappelijke regelingen, hoofdstuk XII (art. 136, 137 en 139): register en slotbepalingen

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- Wat het openbare register over elke regeling vermeldt (art. 136 lid 2). -/
@[artikel "136" 2]
inductive Registergegeven where
  /-- a: de deelnemende bestuursorganen en wanneer zij toetraden. -/
  | bestuursorganen
  /-- b: de lichamen waar zij bij horen. -/
  | lichamen
  /-- c: wie het register bijhoudt (art. 26 lid 2). -/
  | registrant
  /-- d: de wetten die de bevoegdheden beheersen. -/
  | voorschriften
  /-- e: de overgedragen bevoegdheden. -/
  | bevoegdheden
  /-- f: adres, bereikbaarheid en plaats van vestiging. -/
  | adres
  /-- g: de vorm, de naam en sinds wanneer. -/
  | vorm
  /-- h: een verwijzing naar de geldende tekst. -/
  | tekst
  /-- i: een overzicht van de wijzigingen, met verwijzingen. -/
  | wijzigingen
  deriving DecidableEq, Repr

/-- Art. 136 lid 2, a tot en met i. -/
@[artikel "136" 2]
def Registergegeven.alle : List Registergegeven := [.bestuursorganen, .lichamen, .registrant, .voorschriften, .bevoegdheden, .adres, .vorm, .tekst, .wijzigingen]

/-- Art. 136 lid 2: wat er in het register nog ontbreekt. -/
@[artikel "136" 2]
def ontbreektInRegister (vermeld : List Registergegeven) : List Registergegeven := Registergegeven.alle.filter (!vermeld.contains ·)

/-- Negen gegevens, en geen ervan kan worden gemist. -/
theorem register_compleet : Registergegeven.alle.length = 9 ∧ ontbreektInRegister Registergegeven.alle = [] ∧ ∀ g : Registergegeven, ontbreektInRegister (Registergegeven.alle.erase g) = [g] := by
  refine ⟨by decide, by decide, fun g => by cases g <;> decide⟩

/-- Art. 136 lid 1 en 4: wie iets in het register kan zetten: wie art. 26 lid 2 aanwijst, en de minister ambtshalve, maar die alleen uit openbare bron. -/
@[artikel "136" 1, artikel "136" 4]
inductive Invoer where
  | doorRegistrant (r : Registrant)
  | doorMinister (uitOpenbareBron : Bool)
  deriving DecidableEq, Repr

@[inherit_doc Invoer, artikel "136" 1, artikel "136" 4]
def Invoer.mag (i : Invoer) (v : Vorm) : Bool :=
  match i with
  | .doorRegistrant r => r == v.registrant
  | .doorMinister openbaar => openbaar

/-- **De minister kan gaten in het register vullen, maar niet met wat hij alleen intern weet.** -/
theorem register_invoer (v : Vorm) : (Invoer.doorRegistrant v.registrant).mag v = true ∧ (Invoer.doorMinister true).mag v = true ∧ (Invoer.doorMinister false).mag v = false ∧
    ∀ r : Registrant, (Invoer.doorRegistrant r).mag v = true ↔ r = v.registrant := by
  refine ⟨by cases v <;> decide, by cases v <;> decide, by cases v <;> decide, fun r => by cases r <;> cases v <;> decide⟩

/-- Art. 136 lid 3: regels over de inrichting van het register staan in een algemene maatregel van bestuur, niet in een ministeriële regeling. -/
@[artikel "136" 3]
def registerregelMag (bijAmvb : Bool) : Bool := bijAmvb

/-- De Wet gemeenschappelijke regelingen waar een ander voorschrift naar verwijst (art. 137). -/
@[artikel "137"]
inductive BedoeldeWet where
  /-- De wet van 1950, die deze heeft vervangen. -/
  | wet1950
  | dezeWet
  deriving DecidableEq, Repr

/-- Art. 137: een verwijzing "in algemene zin" naar de Wet gemeenschappelijke regelingen geldt als verwijzing naar deze wet. Noemt een voorschrift een artikel van de oude wet, dan helpt dit artikel niet. -/
@[artikel "137"]
def verwijzingGeldtVoor (geschrevenVoor : BedoeldeWet) (inAlgemeneZin : Bool) : BedoeldeWet := if inAlgemeneZin then .dezeWet else geschrevenVoor

/-- Een minister bij de uitvoering van deze wet (art. 139). -/
@[artikel "139" 1, artikel "139" 2]
def uitvoeringInOrde (doorBZK belangAndereMinister overeenstemming : Bool) : Bool := doorBZK && (!belangAndereMinister || overeenstemming)

/-- De slotregels: een oude algemene verwijzing leeft voort, het register krijgt zijn regels bij AMvB, en BZK voert de wet uit, zo nodig in overeenstemming met een ander. -/
theorem slotregels (w : BedoeldeWet) (o : Bool) : verwijzingGeldtVoor w true = .dezeWet ∧ verwijzingGeldtVoor w false = w ∧ registerregelMag false = false ∧ registerregelMag true = true ∧ uitvoeringInOrde true true o = o ∧
    uitvoeringInOrde true false o = true ∧ uitvoeringInOrde false false o = false := by cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
