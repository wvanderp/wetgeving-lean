import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.RijkswetNederlanderschap.H06.Vaststelling

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 7, 7a en 7b: registers, rechtsbescherming en persoonsgegevens

Bron: zie `H01/Begrippen.lean`.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-- Art. 22 lid 1 onder d: de intrekkingen die in het openbare register komen. -/
@[artikel "22" 1]
def art22_lid1_d_inRegister : Verliesgrond → Bool
  | .art14_lid1 | .art15_lid1_d => true
  | _ => false

/-- Alle gronden waarop de Minister intrekt. -/
def intrekkingsgronden : List Verliesgrond :=
  [.art14_lid1, .art14_lid2, .art14_lid3, .art14_lid4, .art15_lid1_d, .art15_lid1_e]

/-- Vier van de zes soorten intrekking staan niet in de lijst voor het register. -/
theorem art22_onvolledig : intrekkingsgronden.filter (!art22_lid1_d_inRegister ·) =
    [.art14_lid2, .art14_lid3, .art14_lid4, .art15_lid1_e] := by decide

/-- Art. 22a lid 1: rechtstreeks beroep tegen een intrekking volgens art. 14 lid 4. -/
@[artikel "22a" 1]
def art22a_lid1_rechter (woonplaats : Plaats) : Rechter :=
  if woonplaats.caribisch then .gerechtEersteAanleg else .rechtbankDenHaag

/-- Art. 22a lid 4: het hoger beroep. -/
@[artikel "22a" 4]
def art22a_lid4_hogerBeroep (woonplaats : Plaats) : Rechter :=
  if woonplaats.caribisch then .gemeenschappelijkHof else .afdelingBestuursrechtspraak

/-- Art. 22a lid 2: vier weken, in plaats van de zes van art. 6:7 Awb. -/
@[artikel "22a" 2]
def art22a_lid2_termijn : AlgemeneTermijnenwet.Termijnduur := .weken 4

theorem art22a_lid2_korterDanAwb : art22a_lid2_termijn = .weken 4 ∧ Awb.art6_7_termijn = .weken 6 := ⟨rfl, rfl⟩

/-- Art. 22a lid 3: uiterlijk de achtentwintigste dag na de bekendmaking stelt de Minister de rechter in kennis. -/
@[artikel "22a" 3]
def art22a_lid3_kennisgevingUiterlijk (bekendmaking : Dag) : Dag := bekendmaking + 28

/-- Art. 22a lid 3: er is beroep, door de betrokkene zelf of doordat de kennisgeving daarvoor geldt. -/
@[artikel "22a" 3]
def art22a_lid3_beroep (zelfIngesteld kennisgevingOntvangen : Bool) : Bool := zelfIngesteld || kennisgevingOntvangen

/-- Zonder verlenging valt de laatste dag voor de Minister samen met de laatste dag voor de betrokkene. -/
theorem art22a_lid3_zelfdeDag (d : Dag) :
    AlgemeneTermijnenwet.nominaleEinddag d art22a_lid2_termijn = some (art22a_lid3_kennisgevingUiterlijk d) := rfl

/-- Art. 22a lid 5: het beroep is gegrond bij strijd met de wet of als de intrekking bij afweging niet gerechtvaardigd is. -/
@[artikel "22a" 5]
def art22a_lid5_gegrond (inStrijdMetWet nietGerechtvaardigd : Bool) : Bool := inStrijdMetWet || nietGerechtvaardigd

/-- Art. 22a lid 7: het beroep omvat ook de ongewenstverklaring. -/
@[artikel "22a" 7]
def art22a_lid7_omvatOngewenstverklaring (ongewenstVerklaard : Bool) : Bool := ongewenstVerklaard

vereist Vreemdelingenwet2000 art "67" voor art22a_lid7_omvatOngewenstverklaring omdat "de ongewenstverklaring"

/-- Wie een raadsman kan kiezen, in volgorde. -/
@[artikel "22b"]
inductive Kiezer where
  | belanghebbende | vertegenwoordigerOfGemachtigde | echtgenootOfVerwant
  deriving DecidableEq, Repr

/-- Art. 22b lid 1–3: wie de raadsman kan kiezen. Echtgenoot of verwanten komen pas in beeld als de belanghebbende zijn wil
niet kan uiten en geen vertegenwoordiger of gemachtigde heeft. -/
@[artikel "22b" 1, artikel "22b" 2, artikel "22b" 3]
def art22b_kiezers (kanWilUiten heeftVertegenwoordiger : Bool) : List Kiezer :=
  [.belanghebbende] ++ (if heeftVertegenwoordiger then [.vertegenwoordigerOfGemachtigde] else []) ++
    (if !kanWilUiten && !heeftVertegenwoordiger then [.echtgenootOfVerwant] else [])

/-- Art. 22c lid 1: wie last geeft een raadsman toe te voegen; in hoger beroep is dat de voorzitter. -/
@[artikel "22c" 1]
def art22c_lid1_last (woonplaats : Plaats) (hogerBeroep : Bool) : Rechter :=
  if hogerBeroep then art22a_lid4_hogerBeroep woonplaats else art22a_lid1_rechter woonplaats

/-- Art. 22d: gevoelige en strafrechtelijke gegevens mogen alleen worden verwerkt als dat nodig is voor een beslissing
volgens art. 14 lid 4. -/
@[artikel "22d"]
def art22d_verwerkingToegestaan (voorBeslissing : Verliesgrond) (noodzakelijk : Bool) : Bool :=
  voorBeslissing == .art14_lid4 && noodzakelijk

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Wie niets doet, krijgt toch een rechter.** Bij een intrekking wegens de nationale veiligheid geldt de kennisgeving van de minister als beroep. Zonder kennisgeving en zonder eigen beroep is er geen zaak. -/
theorem art22a_altijdBeroep (z k : Bool) : art22a_lid3_beroep z k = false ↔ z = false ∧ k = false := by cases z <;> cases k <;> decide

/-- De rechter toetst twee dingen: is het besluit in strijd met de wet, en is het na afweging van belangen gerechtvaardigd. Eén gebrek is genoeg. -/
theorem art22a_lid5_eenGebrek (a b : Bool) : art22a_lid5_gegrond a b = false ↔ a = false ∧ b = false := by cases a <;> cases b <;> decide

/-- **Familie kiest pas een raadsman als niemand anders het kan.** De belanghebbende zelf kan het altijd. -/
theorem art22b_familieLaatst (w v : Bool) : (.echtgenootOfVerwant ∈ art22b_kiezers w v ↔ w = false ∧ v = false) ∧ .belanghebbende ∈ art22b_kiezers w v ∧
    (.vertegenwoordigerOfGemachtigde ∈ art22b_kiezers w v ↔ v = true) := by cases w <;> cases v <;> decide

/-- De last voor een raadsman komt van de rechter die de zaak heeft: eerst die van het beroep, daarna die van het hoger beroep. -/
theorem art22c_zelfdeRechter : art22c_lid1_last .europeesNederland false = .rechtbankDenHaag ∧ art22c_lid1_last .europeesNederland true = .afdelingBestuursrechtspraak ∧
    art22c_lid1_last .curacao false = .gerechtEersteAanleg ∧ art22c_lid1_last .curacao true = .gemeenschappelijkHof := by decide

/-- **Iemands geloof of politieke mening mag de minister alleen voor art. 14 lid 4 gebruiken**, en niet voor de andere vijf soorten intrekking. -/
theorem art22d_alleenVeiligheid (n : Bool) : intrekkingsgronden.filter (art22d_verwerkingToegestaan · n) = if n then [.art14_lid4] else [] := by cases n <;> decide

end Wetgeving.RijkswetNederlanderschap
