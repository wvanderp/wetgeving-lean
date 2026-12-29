import Wetgeving.Rijk.WetNationaleOmbudsman.H01.EigenVoorziening
import Wetgeving.Rijk.WetNationaleOmbudsman.H02b.Veteranenombudsman

/-!
# Besluit bestuursorganen WNo: over wie de ombudsman niet gaat (art. 1 en 1b)

Bron: BWBR0009896, toestand 2022-05-01. Art. 1a en 2 zijn vervallen.
<https://wetten.overheid.nl/BWBR0009896/2022-05-01>
-/

namespace Wetgeving.BesluitBestuursorganenWNo

open WetNationaleOmbudsman (Gedraging BeklaagdeJeugd)

/-- De bestuursorganen die het besluit voor een deel van hun werk uitzondert. -/
@[artikel "1", artikel "1b"]
inductive Instelling where
  /-- Art. 1 onder a: de Nederlandse Omroep Stichting. `coordinatie`: het werk vloeit voort uit of houdt verband met de coördinatie van programma's of het indelen van zendtijd van de landelijke omroepen. -/
  | nos (coordinatie : Bool)
  /-- Art. 1 onder b: De Nederlandsche Bank. `toezichtstaak`: een taak op grond van een van de genoemde bepalingen, zoals de Wet op het financieel toezicht of de Pensioenwet. -/
  | dnb (toezichtstaak : Bool)
  /-- Art. 1 onder c: de Autoriteit Financiële Markten, op dezelfde manier. -/
  | afm (toezichtstaak : Bool)
  /-- Art. 1b: een regionale toetsingscommissie euthanasie. `beoordeling`: een beoordeling op grond van art. 8 lid 1 van de Wet toetsing levensbeëindiging op verzoek en hulp bij zelfdoding. -/
  | toetsingscommissieEuthanasie (beoordeling : Bool)
  | andere
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht voor Instelling omdat "art. 1 onder b en c: de taken van DNB en AFM"
vereist WetToetsingLevensbeeindiging art "8" lid 1 voor Instelling omdat "art. 1b: de beoordeling door een regionale toetsingscommissie"
vereist Pensioenwet voor Instelling omdat "art. 1 onder b en c: de taken van DNB en AFM"

/-- Art. 1 en 1b: uitgezonderd als bestuursorgaan van art. 1a lid 1 onder e van de wet. Bij de NOS is het omgekeerd geschreven: al het "andere" werk dan de coördinatie is uitgezonderd. -/
@[artikel "1", artikel "1b"]
def Instelling.uitgezonderd : Instelling → Bool
  | .nos coordinatie => !coordinatie
  | .dnb t | .afm t => t
  | .toetsingscommissieEuthanasie beoordeling => beoordeling
  | .andere => false

/-- De gedraging van de instelling, voor de wet. -/
@[artikel "1", artikel "1b"]
def Instelling.gedraging (i : Instelling) : Gedraging := { orgaan := .ander, uitgezonderd := i.uitgezonderd }

/-- **Over het Journaal kun je niet bij de ombudsman klagen, en ook niet over het toezicht op je bank of over een euthanasieoordeel.** Over hoe dezelfde instanties je verder behandelden, kan het wel. -/
theorem onderDeWet_iff (i : Instelling) : i.gedraging.onderDeWet = false ↔ i ∈ [.nos false, .dnb true, .afm true, .toetsingscommissieEuthanasie true] := by
  rcases i with (_ | _) | (_ | _) | (_ | _) | (_ | _) | _ <;> decide

/-- **De uitzondering werkt door naar de Kinder- en de Veteranenombudsman.** Voor een bestuursorgaan verwijzen art. 11c en 11h van de wet naar art. 1a. -/
theorem ookVoorKinderombudsman (i : Instelling) : (BeklaagdeJeugd.bestuursorgaan i.gedraging).klachtMogelijk = i.gedraging.onderDeWet ∧
    (WetNationaleOmbudsman.BeklaagdeVeteraan.bestuursorgaan i.gedraging).klachtMogelijk = !i.uitgezonderd := by
  rcases i with (_ | _) | (_ | _) | (_ | _) | (_ | _) | _ <;> decide

/-- Art. 4: de citeertitel. -/
@[artikel "4"]
def citeertitel : String := "Besluit bestuursorganen WNo"

/-- Tot 1 mei 2022 ging het besluit ook over de Wet openbaarheid van bestuur. Die is weg uit de naam, maar het opschrift noemt haar nog. -/
theorem citeertitel_zonderWob : citeertitel ++ " en Wob" = "Besluit bestuursorganen WNo en Wob" := by decide

/-- Art. 3: de dag van inwerkingtreding, de dag na de uitgifte van het Staatsblad op 13 oktober 1998. -/
@[artikel "3"]
def inwerkingtreding : Datum := ⟨1998, 10, 14⟩

/-- Art. 3: het besluit werkt terug tot en met deze dag. -/
@[artikel "3"]
def werktTerugTot : Datum := ⟨1998, 6, 30⟩

/-- **Het klachtjaar van art. 19 van de wet telt vanaf de inwerkingtreding, niet vanaf de dag waartoe het besluit terugwerkt.** Over de zomer van 1998 kon men dus klagen tot en met 13 oktober 1999, ook al was het orgaan achteraf
sinds 30 juni 1998 uitgezonderd. Latere wijzigingen van het besluit hebben elk hun eigen jaar; die zijn niet nagelopen. -/
theorem overgangsjaar : werktTerugTot.nr < inwerkingtreding.nr ∧ WetNationaleOmbudsman.verzoekMogelijk (some inwerkingtreding.nr) werktTerugTot.nr (Datum.nr ⟨1999, 10, 13⟩) = true ∧
    WetNationaleOmbudsman.verzoekMogelijk (some inwerkingtreding.nr) werktTerugTot.nr (Datum.nr ⟨1999, 10, 14⟩) = false := by decide +kernel

end Wetgeving.BesluitBestuursorganenWNo
