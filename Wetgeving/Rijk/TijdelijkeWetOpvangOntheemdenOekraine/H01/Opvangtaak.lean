import Wetgeving.Europa.UitvoeringsbesluitTijdelijkeBescherming.H01.TijdelijkeBescherming
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.TijdelijkeBescherming

/-!
# Tijdelijke wet opvang ontheemden Oekraïne: wie, door wie en hoe lang (art. 1, 2, 10 en 11)

Bron: BWBR0049876, toestand 2025-07-01. De wet heeft geen hoofdstukken; `H01` bevat haar elf artikelen.
-/

namespace Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine

open UitvoeringsbesluitTijdelijkeBescherming (Lidstaatkeuze)

/-- Een vreemdeling, met de feiten waar de Vreemdelingenwet 2000 en het Europese besluit naar vragen. -/
structure Vreemdeling where
  verblijf : Vreemdelingenwet2000.Beschermingsfeiten
  herkomst : UitvoeringsbesluitTijdelijkeBescherming.Persoon
  deriving DecidableEq, Repr

/-- Art. 1: ontheemde is de vreemdeling die tijdelijke bescherming geniet als bedoeld in art. 1 Vreemdelingenwet 2000, "omdat hij onder de
reikwijdte valt" van Uitvoeringsbesluit (EU) 2022/382 of een verlenging daarvan. -/
@[artikel "1"]
def art1_ontheemde (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) : Bool :=
  Vreemdelingenwet2000.art1_tijdelijkeBescherming v.verblijf d && UitvoeringsbesluitTijdelijkeBescherming.valtOnder k v.herkomst d

/-! ## Art. 2: de taak -/

/-- De onderdelen van de zorg voor ontheemden die art. 2 lid 1 en 2 noemen. -/
@[artikel "2" 1, artikel "2" 2]
inductive Zorgonderdeel where
  | materieleOpvang | immaterieleOpvang | kostenMedischeZorg | beschikbaarheidMedischeZorg
  deriving DecidableEq, Repr

inductive Orgaan where
  | college
  /-- Art. 1: de Minister van Justitie en Veiligheid. -/
  | minister
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 2: wie voor welk onderdeel zorgt. -/
@[artikel "2" 1, artikel "2" 2]
def art2_draagtZorg : Zorgonderdeel → Orgaan
  | .materieleOpvang | .immaterieleOpvang => .college
  | .kostenMedischeZorg | .beschikbaarheidMedischeZorg => .minister

/-- Art. 2 lid 3: de feiten bij het betreden en ontruimen van een opvangvoorziening. -/
@[artikel "2" 3]
structure Ontruiming where
  /-- De ambtenaar is daartoe door het college aangewezen. -/
  aangewezen : Bool
  /-- De voorziening is eerder aan een ontheemde toegewezen. -/
  toegewezen : Bool
  /-- Die ontheemde heeft haar kennelijk verlaten (oordeel). -/
  kennelijkVerlaten : Bool
  deriving DecidableEq, Repr

/-- Art. 2 lid 3: bevoegd tot betreden en ontruimen, ook van een woning zonder toestemming van de bewoner. -/
@[artikel "2" 3]
def art2_lid3_bevoegd (o : Ontruiming) : Bool := o.aangewezen && o.toegewezen && o.kennelijkVerlaten

/-- **Zit de ontheemde er nog, dan geeft deze wet geen bevoegdheid om te ontruimen.** -/
theorem art2_lid3_nietBijVerblijf (o : Ontruiming) (h : o.kennelijkVerlaten = false) : art2_lid3_bevoegd o = false := by
  simp [art2_lid3_bevoegd, h]

/-- Een toezichthouder die niet is aangewezen, of een voorziening die nooit is toegewezen, valt er ook buiten. -/
theorem art2_lid3_alleDrieNodig (a t k : Bool) : art2_lid3_bevoegd ⟨a, t, k⟩ = true ↔ a = true ∧ t = true ∧ k = true := by
  simp [art2_lid3_bevoegd, and_assoc]

/-! ## Art. 10: inwerkingtreding en verval -/

/-- Art. 10 lid 1: in werking met ingang van 27 juni 2024 (Stb. 2024, 158). -/
@[artikel "10" 1]
def art10_lid1_inwerking : Datum := ⟨2024, 6, 27⟩

/-- Art. 10 lid 2: het tijdstip van verval ligt ten hoogste een jaar nadat het Europese besluit "of een verlenging daarvan" eindigt. `laatste`: de
laatste dag van de bescherming; het besluit eindigt aan het eind van die dag. Uitkomst: de laatst mogelijke eerste dag zonder deze wet. -/
@[artikel "10" 2]
def art10_lid2_uitersteVerval (laatste : Datum) : Dag := Kalender.jarenLater (laatste.nr + 1) 1

/-- Art. 10 lid 2: bij koninklijk besluit mag deze vervaldag worden vastgesteld. -/
@[artikel "10" 2]
def art10_lid2_vervalToegestaan (laatste : Datum) (verval : Dag) : Bool := decide (verval ≤ art10_lid2_uitersteVerval laatste)

/-- Art. 10 lid 2, slot: na het einde van de bescherming blijft de wet van toepassing op wie de dag daarvoor nog tijdelijke bescherming genoot. -/
@[artikel "10" 2]
def art10_lid2_nawerking (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) : Bool :=
  decide (UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr < d) &&
    art1_ontheemde k v UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr

/-- De wet geldt op deze dag voor deze vreemdeling. `verval`: de vastgestelde vervaldag, als die er is. -/
@[artikel "1", artikel "10"]
def vanToepassing (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag) : Bool :=
  decide (art10_lid1_inwerking.nr ≤ d) && verval.all (fun x => decide (d < x)) && (art1_ontheemde k v d || art10_lid2_nawerking k v d)

/-- Art. 2 lid 1 met art. 1 en 10: het college moet deze vreemdeling op deze dag opvangen. -/
@[artikel "2" 1]
def art2_lid1_collegeVangtOp (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag) : Bool :=
  vanToepassing k v verval d && art2_draagtZorg .materieleOpvang == .college

/-- Art. 11: de citeertitel. -/
@[artikel "11"]
def art11_citeertitel : String := "Tijdelijke wet opvang ontheemden Oekraïne"

/-- **De wet moet uiterlijk op 5 maart 2029 vervallen zijn**, als er geen verlenging meer komt. Een dag later mag niet. -/
theorem art10_uiterlijk5Maart2029 :
    art10_lid2_uitersteVerval UitvoeringsbesluitTijdelijkeBescherming.laatsteDag = Datum.nr ⟨2029, 3, 5⟩ ∧
    art10_lid2_vervalToegestaan UitvoeringsbesluitTijdelijkeBescherming.laatsteDag (Datum.nr ⟨2029, 3, 5⟩) = true ∧
    art10_lid2_vervalToegestaan UitvoeringsbesluitTijdelijkeBescherming.laatsteDag (Datum.nr ⟨2029, 3, 6⟩) = false := by decide +kernel

/-- **Elke Europese verlenging schuift de uiterste vervaldag een jaar op**, zonder dat de wet zelf verandert. -/
theorem art10_schuiftMee :
    (UitvoeringsbesluitTijdelijkeBescherming.laatsteDagen.map art10_lid2_uitersteVerval) =
      [2024, 2025, 2026, 2027, 2028, 2029].map fun j => Datum.nr ⟨j, 3, 5⟩ := by decide +kernel

/-- **Tijdens het laatste jaar komt er niemand meer bij.** Wie op 4 maart 2028 geen ontheemde was, valt daarna niet onder de wet. -/
theorem nawerking_geenNieuwe (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag)
    (hd : UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr < d)
    (h : art1_ontheemde k v UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr = false) : vanToepassing k v verval d = false := by
  have h2 : UitvoeringsbesluitTijdelijkeBescherming.geldtOp d = false := by
    simp [UitvoeringsbesluitTijdelijkeBescherming.geldtOp, hd]
  have h3 : art1_ontheemde k v d = false := by simp [art1_ontheemde, UitvoeringsbesluitTijdelijkeBescherming.valtOnder, h2]
  simp [vanToepassing, art10_lid2_nawerking, h, h3]

/-- **Een Nederlander is nooit ontheemde**, ook niet als hij uit Oekraïne is gevlucht en ook de Oekraïense nationaliteit heeft. -/
theorem nederlander_geenOntheemde (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) (h : v.verblijf.verblijf.status = .nederlander) :
    art1_ontheemde k v d = false := by
  simp [art1_ontheemde, Vreemdelingenwet2000.nederlander_geenTijdelijkeBescherming _ _ h]

/-- **Een vluchteling van een andere oorlog is geen ontheemde in deze wet**, ook als hij hier om een andere reden tijdelijk bescherming zou genieten. -/
theorem andereOorlog_geenOntheemde (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) (h : v.herkomst.ontheemdOp = none) :
    art1_ontheemde k v d = false := by
  simp [art1_ontheemde, UitvoeringsbesluitTijdelijkeBescherming.voorInvasie_buiten k v.herkomst d (by simp [h])]

/-- Een Oekraïner met een oude, nog lopende asielaanvraag die hier tijdelijke bescherming geniet. -/
def oekraienser : Vreemdeling where
  verblijf := { verblijf := { status := .andere, procedure := some (.oudeAsielaanvraag true true) }, uitzettingAchterwege := true }
  herkomst := { ontheemdOp := some (Datum.nr ⟨2022, 3, 10⟩), oekraienser := true, verbleef := true, beschermdSinds := some (Datum.nr ⟨2022, 4, 1⟩) }

/-- **Voor hem zorgt het college van 27 juni 2024 tot de dag van het verval**, ook in het jaar nadat de bescherming is geëindigd. -/
theorem oekraienser_grenzen (k : Lidstaatkeuze) :
    let v := some (Datum.nr ⟨2029, 3, 5⟩)
    art2_lid1_collegeVangtOp k oekraienser v (Datum.nr ⟨2024, 6, 26⟩) = false ∧ art2_lid1_collegeVangtOp k oekraienser v (Datum.nr ⟨2024, 6, 27⟩) = true ∧
    art2_lid1_collegeVangtOp k oekraienser v (Datum.nr ⟨2028, 3, 4⟩) = true ∧ art2_lid1_collegeVangtOp k oekraienser v (Datum.nr ⟨2028, 3, 5⟩) = true ∧
    art2_lid1_collegeVangtOp k oekraienser v (Datum.nr ⟨2029, 3, 4⟩) = true ∧ art2_lid1_collegeVangtOp k oekraienser v (Datum.nr ⟨2029, 3, 5⟩) = false := by
  obtain ⟨a, b⟩ := k; cases a <;> cases b <;> decide +kernel

end Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine
