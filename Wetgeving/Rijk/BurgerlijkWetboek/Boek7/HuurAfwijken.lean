import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurOvergang

/-!
# Burgerlijk Wetboek Boek 7, titel 4: wat partijen niet mogen afspreken

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Titel 4 is voor een deel regelend recht en voor een deel dwingend, telkens in een ander artikel. Hier staan die bepalingen bij elkaar. Zegt de wet dat niet "ten nadele van de huurder" kan worden afgeweken, dan beschermt zij één partij en is het beding vernietigbaar (art. 3:40 lid 2);
kan er helemaal niet van worden afgeweken, dan is het nietig.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe dwingend een bepaling is. -/
@[artikel "7:209", artikel "7:226" 4]
inductive Huurdwang where
  /-- Partijen mogen iets anders afspreken. -/
  | regelend
  /-- Niet ten nadele van de huurder (of van wie het artikel verder noemt). -/
  | halfdwingend
  | dwingend
  deriving DecidableEq, Repr

/-- Het gevolg voor een afwijkend beding. -/
@[artikel "7:209", artikel "7:226" 4]
def Huurdwang.beding (h : Huurdwang) (tenNadeleHuurder : Bool) : Geldigheid := match h with
  | .regelend => .geldig
  | .halfdwingend => if tenNadeleHuurder then ({ beschermtEenPartij := true } : Wetsstrijd).gevolg .meerzijdig else .geldig
  | .dwingend => ({} : Wetsstrijd).gevolg .meerzijdig

/-- De bepalingen van afdeling 2–4 waarvan afwijken ergens aan een grens is gebonden. -/
@[artikel "7:209", artikel "7:215" 6, artikel "7:226" 4, artikel "7:230a" 9, artikel "7:231" 3, artikel "7:242" 1, artikel "7:242" 2]
inductive Huurbepaling where
  /-- Art. 7:204: wat een gebrek is. -/
  | gebrek
  /-- Art. 7:206 lid 1 en 2: herstel door de verhuurder. -/
  | herstel
  /-- Art. 7:206 lid 3: zelf herstellen op kosten van de verhuurder. -/
  | zelfHerstellen
  /-- Art. 7:207. -/
  | huurvermindering
  /-- Art. 7:208. -/
  | schadevergoeding
  /-- Art. 7:215: veranderingen. `buitenzijde`: aan de buitenkant van gehuurde woonruimte. -/
  | veranderen (buitenzijde : Bool)
  /-- Art. 7:216 lid 3: vergoeding voor wat blijft zitten. -/
  | vergoedingVerandering
  /-- Art. 7:217. -/
  | kleineHerstellingen
  /-- Art. 7:221: aan een ander in gebruik geven. -/
  | ingebruikgeving
  /-- Art. 7:224 lid 2: de staat bij het einde. -/
  | oplevering
  /-- Art. 7:226 lid 1–3: koop breekt geen huur. -/
  | overgang
  /-- Art. 7:230: doorgaan na afloop. -/
  | doorgaan
  /-- Art. 7:230a: uitstel van ontruiming. -/
  | uitstelOntruiming
  /-- Art. 7:231 lid 1: ontbinding alleen door de rechter. -/
  | ontbindingDoorRechter
  deriving DecidableEq, Repr

/-- De omstandigheden van het beding (art. 7:209 en 7:242). -/
@[artikel "7:209", artikel "7:242" 1]
structure Huurafwijking where
  bepaling : Huurbepaling
  object : Verhuurobject
  /-- Art. 7:209: het gaat om gebreken die de verhuurder bij het aangaan kende of had behoren te kennen. -/
  gebrekBekend : Bool := false
  /-- Art. 7:242 lid 1: het beding staat in een standaardregeling (art. 6:214). -/
  standaardregeling : Bool := false
  /-- Art. 7:242 lid 1: het gaat om herstel of gebreken van wat de huurder zelf aanbracht. -/
  eigenVerandering : Bool := false
  deriving DecidableEq, Repr

namespace Huurafwijking

/-- Art. 7:209: van herstel, huurvermindering en schadevergoeding kan bij bekende gebreken nooit ten nadele van de huurder worden afgeweken. -/
@[artikel "7:209"]
def door209 (b : Huurafwijking) : Bool := b.gebrekBekend && (b.bepaling == .herstel || b.bepaling == .huurvermindering || b.bepaling == .schadevergoeding)

/-- Art. 7:242: wat bij woonruimte daar nog bij komt. De uitzonderingen van lid 1 gelden niet voor lid 2. -/
@[artikel "7:242" 1, artikel "7:242" 2]
def door242 (b : Huurafwijking) : Bool := b.object.woonruimte && match b.bepaling with
  | .gebrek | .herstel | .huurvermindering | .schadevergoeding | .kleineHerstellingen => !b.standaardregeling && !b.eigenVerandering
  | .vergoedingVerandering | .oplevering | .doorgaan => true
  | _ => false

/-- Hoe dwingend de bepaling voor dit beding is. -/
@[artikel "7:206" 3, artikel "7:209", artikel "7:215" 6, artikel "7:226" 4, artikel "7:230a" 9, artikel "7:231" 3, artikel "7:242" 1, artikel "7:242" 2]
def dwang (b : Huurafwijking) : Huurdwang := match b.bepaling with
  | .overgang => if b.object.gebouwOfWoonplek then .dwingend else .regelend
  | .zelfHerstellen | .uitstelOntruiming | .ontbindingDoorRechter => .halfdwingend
  | .veranderen buitenzijde => if b.object.woonruimte && buitenzijde then .regelend else .halfdwingend
  | _ => if b.door209 || b.door242 then .halfdwingend else .regelend

/-- Wat er van een beding ten nadele van de huurder overblijft. -/
def nadelig (b : Huurafwijking) : Geldigheid := b.dwang.beding true

end Huurafwijking

/-- **"De huurder herstelt alles zelf" kan in een kantoorcontract, maar niet voor een gebrek dat de verhuurder al kende, en in een woning nooit.** Alleen voor de keuken die de huurder zelf plaatste, mag het ook in een woning. -/
theorem art7_242_allesZelf : let woning : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false
    Huurafwijking.nadelig { bepaling := .herstel, object := voorbeeldKantoor } = .geldig ∧ Huurafwijking.nadelig { bepaling := .herstel, object := voorbeeldKantoor, gebrekBekend := true } = .vernietigbaar ∧
    Huurafwijking.nadelig { bepaling := .herstel, object := woning } = .vernietigbaar ∧ Huurafwijking.nadelig { bepaling := .herstel, object := woning, eigenVerandering := true } = .geldig ∧
    Huurafwijking.nadelig { bepaling := .kleineHerstellingen, object := woning, standaardregeling := true } = .geldig ∧ Huurafwijking.nadelig { bepaling := .kleineHerstellingen, object := voorbeeldKantoor, gebrekBekend := true } = .geldig := by decide

/-- **Koop breekt geen huur, en dat kan niemand wegcontracteren, ook niet in het voordeel van de huurder.** Bij een gehuurde machine mag het wel. -/
theorem art7_226_lid4 (n : Bool) : (Huurafwijking.dwang { bepaling := .overgang, object := voorbeeldKantoor }).beding n = .nietig ∧ (Huurafwijking.dwang { bepaling := .overgang, object := .woonwagen }).beding n = .nietig ∧
    (Huurafwijking.dwang { bepaling := .overgang, object := .zaak {} .anders false }).beding n = .geldig := by cases n <;> decide

/-- **De huurder van een woning mag zijn gevel niet verven als dat zo is afgesproken; zijn muren binnen wel.** Een winkelier houdt ook voor de buitenkant de regels van de wet. -/
theorem art7_215_lid6_gevel : let woning : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false
    Huurafwijking.nadelig { bepaling := .veranderen true, object := woning } = .geldig ∧ Huurafwijking.nadelig { bepaling := .veranderen false, object := woning } = .vernietigbaar ∧ Huurafwijking.nadelig { bepaling := .veranderen true, object := voorbeeldKantoor } = .vernietigbaar := by decide

/-- **De verhuurder kan zich niet laten beloven dat hij zonder rechter mag ontbinden, dat de huurder na het einde meteen vertrekt of dat hij nooit zelf mag herstellen.** Dat geldt voor elke huur; een beding dat de huurder méér geeft, is geldig. -/
theorem art7_231_lid3 (v : Verhuurobject) (x y z : Bool) : ({ bepaling := .ontbindingDoorRechter, object := v, gebrekBekend := x, standaardregeling := y, eigenVerandering := z } : Huurafwijking).nadelig = .vernietigbaar ∧
    ({ bepaling := .uitstelOntruiming, object := v, gebrekBekend := x, standaardregeling := y, eigenVerandering := z } : Huurafwijking).nadelig = .vernietigbaar ∧
    ({ bepaling := .zelfHerstellen, object := v, gebrekBekend := x, standaardregeling := y, eigenVerandering := z } : Huurafwijking).nadelig = .vernietigbaar ∧ Huurdwang.halfdwingend.beding false = .geldig := ⟨rfl, rfl, rfl, rfl⟩

/-- **Bij woonruimte beschermt art. 7:242 lid 2 ook tegen een standaardregeling, lid 1 niet.** Onderverhuur verbieden mag altijd; buiten woonruimte zijn ook oplevering en doorgaan vrij. -/
theorem art7_242_lid2 (s e : Bool) (v : Verhuurobject) : ({ bepaling := .oplevering, object := .ligplaats, standaardregeling := s, eigenVerandering := e } : Huurafwijking).nadelig = .vernietigbaar ∧
    ({ bepaling := .doorgaan, object := .ligplaats, standaardregeling := s, eigenVerandering := e } : Huurafwijking).nadelig = .vernietigbaar ∧ ({ bepaling := .vergoedingVerandering, object := .ligplaats, standaardregeling := s, eigenVerandering := e } : Huurafwijking).nadelig = .vernietigbaar ∧
    ({ bepaling := .oplevering, object := voorbeeldKantoor, gebrekBekend := s } : Huurafwijking).nadelig = .geldig ∧ ({ bepaling := .ingebruikgeving, object := v, gebrekBekend := s } : Huurafwijking).nadelig = .geldig ∧
    ({ bepaling := .gebrek, object := .ligplaats } : Huurafwijking).nadelig = .vernietigbaar ∧ ({ bepaling := .huurvermindering, object := .ligplaats } : Huurafwijking).nadelig = .vernietigbaar ∧ ({ bepaling := .schadevergoeding, object := .ligplaats } : Huurafwijking).nadelig = .vernietigbaar ∧
    ({ bepaling := .huurvermindering, object := voorbeeldKantoor, gebrekBekend := true } : Huurafwijking).nadelig = .vernietigbaar ∧ ({ bepaling := .schadevergoeding, object := voorbeeldKantoor, gebrekBekend := true } : Huurafwijking).nadelig = .vernietigbaar := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide, by decide⟩
  · cases s <;> cases e <;> decide
  · cases s <;> cases e <;> decide
  · cases s <;> cases e <;> decide
  · cases s <;> decide
  · simp [Huurafwijking.nadelig, Huurafwijking.dwang, Huurafwijking.door209, Huurafwijking.door242, Huurdwang.beding]

end Wetgeving.BurgerlijkWetboek
