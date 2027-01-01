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
  /-- Art. 7:232 lid 2: een gebruik van woonruimte dat naar zijn aard slechts van korte duur is, zoals een vakantiehuis. Afdeling 5, en dus ook art. 7:240 tot en met 7:242, geldt dan niet. -/
  naarAardKort : Bool := false
  /-- Art. 7:240 en 7:241, tweede zin: het beding wijkt af van wat een algemene maatregel van bestuur aanwijst als kleine herstelling of als gebrek (nog niet in Lean). -/
  aangewezen : Bool := false
  /-- Art. 7:232 lid 3: een kamer in het huis van de verhuurder, in de eerste negen maanden. Art. 7:206 lid 3 geldt dan niet (`Woonhuur.zelfHerstellenBeding`). -/
  hospitaproeftijd : Bool := false
  deriving DecidableEq, Repr

namespace Huurafwijking

/-- Art. 7:209: van herstel, huurvermindering en schadevergoeding kan bij bekende gebreken nooit ten nadele van de huurder worden afgeweken. -/
@[artikel "7:209"]
def door209 (b : Huurafwijking) : Bool := b.gebrekBekend && (b.bepaling == .herstel || b.bepaling == .huurvermindering || b.bepaling == .schadevergoeding)

/-- Art. 7:240 en 7:241, tweede zin: van de aangewezen kleine herstellingen en gebreken kan niet ten nadele van de huurder worden afgeweken. De uitzonderingen van art. 7:242 lid 1, voor een standaardregeling en voor eigen veranderingen, staan hier niet. -/
@[artikel "7:240", artikel "7:241"]
def doorAanwijzing (b : Huurafwijking) : Bool := b.object.woonruimte && !b.naarAardKort && b.aangewezen && (b.bepaling == .gebrek || b.bepaling == .kleineHerstellingen)

/-- Art. 7:242: wat bij woonruimte daar nog bij komt, behalve bij gebruik van korte duur (art. 7:232 lid 2). De uitzonderingen van lid 1 gelden niet voor lid 2. -/
@[artikel "7:242" 1, artikel "7:242" 2, artikel "7:232" 2]
def door242 (b : Huurafwijking) : Bool := b.object.woonruimte && !b.naarAardKort && match b.bepaling with
  | .gebrek | .herstel | .huurvermindering | .schadevergoeding | .kleineHerstellingen => !b.standaardregeling && !b.eigenVerandering
  | .vergoedingVerandering | .oplevering | .doorgaan => true
  | _ => false

/-- Hoe dwingend de bepaling voor dit beding is. Art. 7:231 lid 3 beschermt alleen waar lid 1 geldt: bij een gebouw, woonwagen, standplaats of ligplaats. Art. 7:230a lid 9 geldt alleen voor de gebouwen van lid 1 van dat artikel; valt het gehuurde daarbuiten, dan is er niets om van af te wijken. Hetzelfde geldt voor art. 7:206 lid 3 in de eerste negen maanden bij een hospita (art. 7:232 lid 3).
De uitzondering van art. 7:230a lid 10 (deeltijdgebruik en uitwisseling) staat hier niet. -/
@[artikel "7:206" 3, artikel "7:209", artikel "7:215" 6, artikel "7:226" 4, artikel "7:230a" 9, artikel "7:231" 3, artikel "7:232" 3, artikel "7:240", artikel "7:241", artikel "7:242" 1, artikel "7:242" 2]
def dwang (b : Huurafwijking) : Huurdwang := match b.bepaling with
  | .overgang => if b.object.gebouwOfWoonplek then .dwingend else .regelend
  | .zelfHerstellen => if b.hospitaproeftijd then .regelend else .halfdwingend
  | .uitstelOntruiming => if Ontruimingsverzoek.gebouw b.object then .halfdwingend else .regelend
  | .ontbindingDoorRechter => if b.object.gebouwOfWoonplek then .halfdwingend else .regelend
  | .veranderen buitenzijde => if b.object.woonruimte && buitenzijde then .regelend else .halfdwingend
  | _ => if b.door209 || b.door242 || b.doorAanwijzing then .halfdwingend else .regelend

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

/-- **De verhuurder van een gebouw of woonplek kan zich niet laten beloven dat hij zonder rechter mag ontbinden**, en die van een kantoor niet dat de huurder na het einde meteen vertrekt. Dat de huurder nooit zelf mag herstellen, kan ook niet, wat hij ook huurt; alleen in de eerste negen maanden bij een hospita wel, want dan geldt art. 7:206 lid 3 niet (art. 7:232 lid 3). Een beding dat de huurder méér geeft, is geldig. -/
theorem art7_231_lid3 (v : Verhuurobject) (x y z : Bool) : let b (p : Huurbepaling) : Huurafwijking := { bepaling := p, object := v, gebrekBekend := x, standaardregeling := y, eigenVerandering := z }
    (v.gebouwOfWoonplek = true → (b .ontbindingDoorRechter).nadelig = .vernietigbaar) ∧ (Ontruimingsverzoek.gebouw v = true → (b .uitstelOntruiming).nadelig = .vernietigbaar) ∧
    (b .zelfHerstellen).nadelig = .vernietigbaar ∧ Huurafwijking.nadelig { b .zelfHerstellen with hospitaproeftijd := true } = .geldig ∧ Huurdwang.halfdwingend.beding false = .geldig := by
  refine ⟨?_, ?_, rfl, rfl, rfl⟩ <;> intro h <;> simp only [Huurafwijking.nadelig, Huurafwijking.dwang, h] <;> decide

/-- **Bij een leaseauto mag wel worden afgesproken dat de verhuurder zonder rechter ontbindt**: de rechter is daar ook zonder beding niet nodig. Uitstel van ontruiming bestaat alleen voor gebouwen als een kantoor, dus niet voor een auto, een stuk grond of een winkel. -/
theorem art7_231_lid3_leaseauto (d : Dag) : let auto : Verhuurobject := .zaak {} .anders false; let grond : Verhuurobject := .zaak voorbeeldPerceel .anders false; let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true
    Huurafwijking.nadelig { bepaling := .ontbindingDoorRechter, object := auto } = .geldig ∧ Huurontbindingsgrond.tekortHuurder.zonderRechter auto d = true ∧ Huurafwijking.nadelig { bepaling := .uitstelOntruiming, object := auto } = .geldig ∧
    Huurafwijking.nadelig { bepaling := .uitstelOntruiming, object := grond } = .geldig ∧ Huurafwijking.nadelig { bepaling := .uitstelOntruiming, object := winkel } = .geldig ∧ Huurafwijking.nadelig { bepaling := .uitstelOntruiming, object := voorbeeldKantoor } = .vernietigbaar ∧
    Huurafwijking.nadelig { bepaling := .ontbindingDoorRechter, object := .ligplaats } = .vernietigbaar := ⟨by decide, rfl, by decide, by decide, by decide, by decide, by decide⟩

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
  · simp [Huurafwijking.nadelig, Huurafwijking.dwang, Huurafwijking.door209, Huurafwijking.door242, Huurafwijking.doorAanwijzing, Huurdwang.beding]

/-- **In het contract voor een vakantiehuis kan wél staan dat de huurder alles zelf herstelt** (art. 7:232 lid 2 met 7:242), behalve bij een gebrek dat de verhuurder al kende (art. 7:209) en zolang de huurder een verhuurder in verzuim mag vervangen (art. 7:206 lid 3). -/
theorem art7_242_vakantiehuis (p : Huurbepaling) : let huis (p : Huurbepaling) : Huurafwijking := { bepaling := p, object := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false, naarAardKort := true, aangewezen := true }
    (huis p).door242 = false ∧ (huis p).doorAanwijzing = false ∧ (huis .herstel).nadelig = .geldig ∧ (huis .oplevering).nadelig = .geldig ∧ (huis .gebrek).nadelig = .geldig ∧
    Huurafwijking.nadelig { huis .herstel with naarAardKort := false } = .vernietigbaar ∧ Huurafwijking.nadelig { huis .oplevering with naarAardKort := false } = .vernietigbaar ∧
    Huurafwijking.nadelig { huis .herstel with gebrekBekend := true } = .vernietigbaar ∧ (huis .zelfHerstellen).nadelig = .vernietigbaar := by
  refine ⟨by simp [Huurafwijking.door242], by simp [Huurafwijking.doorAanwijzing], by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Van de lijst van kleine herstellingen kan ook een standaardregeling de huurder niet laten afwijken** (art. 7:240 en 7:241, tweede zin). Art. 7:242 lid 1 laat dat voor de rest van die onderwerpen wel toe, en art. 7:240 maakt ook geen uitzondering voor wat de huurder zelf aanbracht. -/
theorem art7_240_standaardregeling (e : Bool) : let b (p : Huurbepaling) (aangewezen : Bool) : Huurafwijking := { bepaling := p, object := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false, standaardregeling := true, eigenVerandering := e, aangewezen }
    (b .kleineHerstellingen true).nadelig = .vernietigbaar ∧ (b .kleineHerstellingen false).nadelig = .geldig ∧ (b .gebrek true).nadelig = .vernietigbaar ∧ (b .gebrek false).nadelig = .geldig ∧ (b .herstel true).nadelig = .geldig ∧
    Huurafwijking.nadelig { b .kleineHerstellingen true with object := voorbeeldKantoor } = .geldig := by cases e <;> decide

end Wetgeving.BurgerlijkWetboek
