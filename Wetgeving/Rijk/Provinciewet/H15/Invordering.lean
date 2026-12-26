import Wetgeving.Rijk.Gemeentewet.H15.Invordering
import Wetgeving.Rijk.Provinciewet.H15.Heffing

/-!
# Provinciewet, hoofdstuk XV: invordering (art. 232–232f)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Art. 231 is vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Art. 232: artikelen van de Invorderingswet 1990 die niet gelden. -/
@[artikel "232"]
def art232_buitenToepassing : List String := ["5", "20", "21", "26a", "59", "62", "69"]

/-- Art. 232: geldt dit lid van de Invorderingswet 1990? Bij heffing op andere wijze valt ook art. 8 lid 1 weg. -/
@[artikel "232"]
def invorderingswetGeldt (w : Gemeentewet.Heffingswijze) (artikel : String) (lid : Nat) : Bool := !(art232_buitenToepassing.contains artikel || (w == .andere && artikel == "8" && lid == 1))

vereist Invorderingswet1990 art "26a" voor invorderingswetGeldt omdat "kwijtschelding voor gedupeerden van de toeslagenaffaire, die hier niet geldt"
vereist Invorderingswet1990 art "7c" voor invorderingswetGeldt omdat "de keuze voor digitale berichten, die hier niet is uitgezonderd"

/-- **Gedupeerden van de toeslagenaffaire krijgen op grond van art. 26a Invorderingswet 1990 hun oude gemeentelijke belastingschuld kwijtgescholden, hun provinciale niet.** Art. 232 zet dat artikel uit; art. 249 Gemeentewet doet dat niet, en art. 255
van die wet noemt het uitdrukkelijk. Of de Wet hersteloperatie toeslagen zelf iets voor provinciale schulden regelt, is niet nagegaan. Omgekeerd zet alleen de Gemeentewet art. 7c uit, zodat bij de provincie de keuze tussen digitaal en papier ook bij de
invordering geldt. -/
theorem art232_naastGemeentewet : art232_buitenToepassing.filter (!Gemeentewet.art249_buitenToepassing.contains ·) = ["26a"] ∧ Gemeentewet.art249_buitenToepassing.filter (!art232_buitenToepassing.contains ·) = ["7c"] ∧
    invorderingswetGeldt .aanslag "26a" 1 = false ∧ Gemeentewet.invorderingswetGeldt .aanslag "26a" 1 = true ∧ invorderingswetGeldt .aanslag "7c" 1 = true := by decide

/-- **De Provinciewet laat zien wat er in de Gemeentewet had moeten staan**: waar art. 249 Gemeentewet "2159" heeft, noemt art. 232 gewoon "21" en "59". -/
theorem art232_leesfoutGemeentewet : art232_buitenToepassing.contains "21" = true ∧ art232_buitenToepassing.contains "59" = true ∧ Gemeentewet.art249_buitenToepassing.contains "21" = true ∧ Gemeentewet.art249_buitenToepassing.contains "59" = true ∧
    (art230_terugTeHalen .invorderingswet1990).all (fun a => art232_buitenToepassing.contains a.1) = true ∧ invorderingswetGeldt .andere "8" 1 = false ∧ invorderingswetGeldt .aanslag "8" 1 = true ∧ invorderingswetGeldt .andere "8" 2 = true := by decide

/-- Art. 232a lid 1: de laatste betaaldag: die van de verordening, of anders zes weken na de dagtekening (art. 9 Invorderingswet 1990). -/
@[artikel "232a" 1]
def art232a_betaaldag (dagtekening : Dag) : Option Dag → Dag
  | some volgensVerordening => volgensVerordening
  | none => Invorderingswet1990.art9_lid1_invorderbaar dagtekening

/-- Art. 232a lid 2: samen betalen met een andere vordering kan alleen als de verordening dat bepaalt. -/
@[artikel "232a" 2]
def art232a_lid2_samenBetalen (inVerordening tegelijkEnOpDezelfdeWijze : Bool) : Bool := inVerordening && tegelijkEnOpDezelfdeWijze

/-- Art. 232aa: bij een vordering onder derden gelden de regels van de minister van Financiën, niet die van gedeputeerde staten; dat wijkt af van art. 227a lid 3. -/
@[artikel "232aa"]
def art232aa_regelsVanMinister (vorderingLid1OfLid4 : Bool) : Bool := vorderingLid1OfLid4

vereist Invorderingswet1990 art "19" voor art232aa_regelsVanMinister omdat "lid 1, 4 en 11: de vordering en de regels daarover"

/-- Bij een loonvordering voor een provinciale belasting houdt de minister van Financiën het voor het zeggen. -/
theorem art232aa_minister (v : Bool) : art232aa_regelsVanMinister v = (Gemeentewet.art251_regelsVan v == "Minister van Financiën") := by cases v <;> decide

/-- Art. 232b: verrekenen kan ook voordat de betaaltermijn voorbij is. Uitkomst: (nog te betalen, nog terug te krijgen). -/
@[artikel "232b"]
def art232b_verrekend (teInnen uitTeBetalen : Nat) (_termijnVerstreken : Bool) : Nat × Nat := (teInnen - uitTeBetalen, uitTeBetalen - teInnen)

vereist Invorderingswet1990 art "24" voor art232b_verrekend omdat "de verrekening zelf"

/-- Art. 232c lid 1 en 2: de aanslag staat op naam van een van de belastingplichtigen; bij een onroerende zaak is zij op de hele zaak verhaalbaar. -/
@[artikel "232c" 1, artikel "232c" 2]
def art232c_verhaalbaar (uitGenotOnroerendeZaak : Bool) (waardeZaak aandeel : Nat) : Nat := if uitGenotOnroerendeZaak then waardeZaak else aandeel

/-- Art. 232c lid 3 en 5: wat de betaler op ieder van de anderen kan verhalen, naar evenredigheid, tenzij zij iets anders overeenkwamen. -/
@[artikel "232c" 3, artikel "232c" 5]
def art232c_verhaal (aanslag eigenPlicht : Nat) (anderen : List Nat) (overeenkomst : Option (List Nat)) : List Nat :=
  overeenkomst.getD (anderen.map fun plicht => aanslag * plicht / (eigenPlicht + anderen.sum))

/-- Art. 232c lid 4: wie bij de rechtbank in beroep kan: ook een belastingplichtige die niet op het biljet staat. -/
@[artikel "232c" 4]
def art232c_lid4_beroep (opBiljet belastingplichtige toepassingLid1 : Bool) : Bool := opBiljet || (belastingplichtige && toepassingLid1)

vereist AlgemeneWetInzakeRijksbelastingen art "26a" lid 3 voor art232c_lid4_beroep omdat "van overeenkomstige toepassing"

/-- Art. 232d: artikelen van de Algemene wet inzake rijksbelastingen die ook via art. 66 Invorderingswet 1990 niet gelden, met de leden (leeg: het hele artikel). -/
@[artikel "232d"]
def art232d_buitenToepassing : List (String × List Nat) := [("76", []), ("80", [2, 3, 4]), ("82", []), ("84", []), ("86", []), ("87", [])]

vereist Invorderingswet1990 art "66" voor art232d_buitenToepassing omdat "die bepaling verklaart de artikelen van toepassing"

/-- Wat bij de heffing niet geldt (art. 228), geldt ook hier niet. -/
theorem art232d_volgt228 : art232d_buitenToepassing.all (fun a => art228_buitenToepassing.contains a.1 || art228_ledenBuitenToepassing.contains a) = true ∧ (art232d_buitenToepassing.filter (·.2.isEmpty)).map (·.1) = Gemeentewet.art254_buitenToepassing := by decide

/-- Art. 232e lid 1: wie kwijtschelding verleent: de invorderingsambtenaar. -/
@[artikel "232e" 1]
def art232e_lid1_verlener : Gemeentewet.Belastingambtenaar := .invordering

/-- Art. 232e lid 2–4: de kwijtschelding bij het beleid van provinciale staten. `rijk`: het bedrag volgens de rijksregels. Minder of niets kan altijd; ruimer alleen binnen de regels van de ministers, en dan nooit minder dan het Rijk. -/
@[artikel "232e" 2, artikel "232e" 3, artikel "232e" 4]
def kwijtschelding (schuld rijk : Nat) : Gemeentewet.Kwijtscheldingsbeleid → Nat
  | .rijksregels => min schuld rijk
  | .geen => 0
  | .gedeeltelijk procent => min schuld rijk * min procent 100 / 100
  | .ruimer volgensNormen binnenRegels => if binnenRegels then min schuld (max volgensNormen rijk) else min schuld rijk

vereist Invorderingswet1990 art "26" voor kwijtschelding omdat "de kwijtscheldingsregels van de Minister van Financiën"

/-- Art. 232e lid 5: hoeft de ambtenaar niet verder in te vorderen? Als gedeputeerde staten de belasting oninbaar verklaarden. -/
@[artikel "232e" 5]
def art232e_lid5_moetInvorderen (oninbaarVerklaardDoor : Option Orgaan) : Bool := oninbaarVerklaardDoor != some .gedeputeerdeStaten

/-- Art. 232f: welke deurwaarders bevoegd zijn: altijd die van de heffende provincie, en elders ook die van de andere provincie of het Caribische openbaar lichaam, "en desgevraagd verplicht". -/
@[artikel "232f"]
def deurwaarders : Gemeentewet.Executieplaats → List String
  | .eigenGemeente => ["heffende provincie"]
  | .andereGemeente => ["heffende provincie", "provincie van de plaats"]
  | .bes => ["heffende provincie", "openbaar lichaam van de plaats"]

/-- De eigen deurwaarder blijft overal bevoegd, en buiten de provincie komt er steeds één bij. -/
theorem deurwaarders_eigenBlijft (e : Gemeentewet.Executieplaats) : "heffende provincie" ∈ deurwaarders e ∧ (deurwaarders e).length = e.deurwaarders.length ∧ ((deurwaarders e).length = 1 ↔ e = .eigenGemeente) := by cases e <;> decide

end Wetgeving.Provinciewet
