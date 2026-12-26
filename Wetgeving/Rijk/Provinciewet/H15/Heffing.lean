import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.Gemeentewet.H15.Heffing
import Wetgeving.Rijk.Provinciewet.H15.Opcenten

/-!
# Provinciewet, hoofdstuk XV: heffing (art. 227–230)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Deze paragraaf geldt niet voor de opcenten (art. 227a lid 1).
-/

namespace Wetgeving.Provinciewet

/-- Art. 227 onder b en 227c: mag de belasting zo worden geheven? Bij aanslag, voldoening op aangifte of op andere wijze, niet bij afdracht op aangifte. -/
@[artikel "227", artikel "227c"]
def heffingswijzeToegestaan : Gemeentewet.Heffingswijze → Bool
  | .aanslag | .voldoeningOpAangifte | .andere => true
  | .afdrachtOpAangifte => false

/-- Art. 227 onder a: "Algemene wet" is hier de Algemene wet inzake rijksbelastingen. -/
@[artikel "227"]
def art227_algemeneWet : Gemeentewet.Rijksbelastingregeling := .algemeneWet

/-- Art. 227a lid 1: gelden de rijksbelastingwetten "als waren die belastingen rijksbelastingen"? Voor elke provinciale belasting behalve de opcenten, die zelf als rijksbelasting worden geheven (art. 232g). -/
@[artikel "227a" 1]
def art227a_lid1_geldt (b : ProvincialeBelasting) : Bool := !b.doorRijksbelastingdienst

/-- Wie bij provinciale belastingen in de plaats van een rijksfunctionaris komt (art. 227a lid 2). -/
@[artikel "227a" 2]
inductive ProvincialeFunctionaris where
  /-- a: gedeputeerde staten; f: provinciale staten. -/
  | orgaan (o : Orgaan)
  /-- b en c: de heffings- of de invorderingsambtenaar. -/
  | belastingambtenaar (a : Gemeentewet.Belastingambtenaar)
  /-- d. -/
  | ambtenaren
  /-- e. -/
  | deurwaarder
  deriving DecidableEq, Repr

/-- Art. 227a lid 2 onder a–f: de provinciale functionaris bij elke rijksfunctionaris. -/
@[artikel "227a" 2]
def provincialeFunctionaris : Gemeentewet.Rijksorgaan → ProvincialeFunctionaris
  | .ministerBestuurOfDirecteur => .orgaan .gedeputeerdeStaten
  | .functionaris .inspecteur => .belastingambtenaar .heffing
  | .functionaris .ontvanger => .belastingambtenaar .invordering
  | .ambtenaarBelastingdienst => .ambtenaren
  | .belastingdeurwaarder => .deurwaarder
  | .tweedeKamer => .orgaan .staten

/-- Elke rol blijft een eigen rol, en de commissaris heeft er geen. -/
theorem provincialeFunctionaris_verschillend (a b : Gemeentewet.Rijksorgaan) (h : provincialeFunctionaris a = provincialeFunctionaris b) : a = b ∧ provincialeFunctionaris a ≠ .orgaan .commissaris := by
  rcases a with _ | (_ | _) | _ | _ | _ <;> rcases b with _ | (_ | _) | _ | _ | _ <;> simp_all [provincialeFunctionaris]

/-- Art. 227a lid 3 en 4: hoe de rijksbelastingwetten verder worden gelezen. Lid 4 geldt alleen voor art. 24 Invorderingswet 1990. -/
@[artikel "227a" 3, artikel "227a" 4]
def art227a_gelezenAls (woorden : String) : String :=
  if woorden == "algemene maatregel van bestuur" || woorden == "ministeriële regeling" then "besluit van gedeputeerde staten" else if woorden == "de Staat" then "de provincie" else woorden

vereist Invorderingswet1990 art "24" voor art227a_gelezenAls omdat "lid 4: verrekening, met de provincie in plaats van de Staat"

/-- Art. 227a lid 5: staatssteun uit een provinciale belasting wordt teruggevorderd als een Commissiebesluit daartoe verplicht. -/
@[artikel "227a" 5]
def art227a_lid5_terugvordering (commissiebesluitVerplicht uitProvincialeBelasting : Bool) : Bool := commissiebesluitVerplicht && uitProvincialeBelasting

vereist WetTerugvorderingStaatssteun art "1" voor art227a_lid5_terugvordering omdat "het Commissiebesluit"
vereist AlgemeneWetInzakeRijksbelastingen art "20a" voor art227a_lid5_terugvordering omdat "de wijze van terugvorderen"

/-- De regels van gedeputeerde staten nemen de plaats in van die van de minister, en een ander woord blijft staan. Voor de opcenten geldt dat allemaal niet. -/
theorem art227a_lezing (c u : Bool) : art227a_gelezenAls "ministeriële regeling" = "besluit van gedeputeerde staten" ∧ art227a_gelezenAls "algemene maatregel van bestuur" = "besluit van gedeputeerde staten" ∧ art227a_gelezenAls "de Staat" = "de provincie" ∧
    art227a_gelezenAls "de wet" = "de wet" ∧ ProvincialeBelasting.alle.filter art227a_lid1_geldt = [.precario, .rechten] ∧ art227a_lid5_terugvordering c u = (c && u) := ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩

/-- Waar de aangewezen belastingambtenaar werkt (art. 227b). -/
@[artikel "227b" 2, artikel "227b" 4]
inductive Ambtenaarherkomst where
  | eigenProvincie
  /-- Lid 2: een andere provincie; `alleColleges`: gedeputeerde staten van alle betrokken provincies besloten het. -/
  | andereProvincie (alleColleges : Bool)
  /-- Lid 4: een samenwerkingsverband; `bijRegeling`: bepaald bij of krachtens de regeling. -/
  | samenwerkingsverband (v : WetGemeenschappelijkeRegelingen.Vorm) (bijRegeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 227b lid 2 en 4: mag deze ambtenaar worden aangewezen? Bij een samenwerkingsverband moet het een openbaar lichaam of bedrijfsvoeringsorganisatie zijn. -/
@[artikel "227b" 2, artikel "227b" 4]
def Ambtenaarherkomst.toegestaan : Ambtenaarherkomst → Bool
  | .eigenProvincie => true
  | .andereProvincie alle => alle
  | .samenwerkingsverband v bijRegeling => bijRegeling && (v == .openbaarLichaam || v == .bedrijfsvoeringsorganisatie)

/-- Art. 227b lid 1, 3 en 5: wie een ander kan aanwijzen om aanslagbiljetten te versturen: het bestuur waar de invorderingsambtenaar werkt. -/
@[artikel "227b" 1, artikel "227b" 3, artikel "227b" 5]
def Ambtenaarherkomst.wijstVerzenderAan : Ambtenaarherkomst → Option String
  | .eigenProvincie => some "gedeputeerde staten"
  | .andereProvincie _ => some "gedeputeerde staten van de andere provincie"
  | .samenwerkingsverband .openbaarLichaam _ => some "het dagelijks bestuur van het openbaar lichaam"
  | .samenwerkingsverband .bedrijfsvoeringsorganisatie _ => some "het bestuur van de bedrijfsvoeringsorganisatie"
  | .samenwerkingsverband _ _ => none

vereist Invorderingswet1990 art "8" lid 1 voor Ambtenaarherkomst.wijstVerzenderAan omdat "toezending of uitreiking van aanslagbiljetten"

/-- **Een belastingkantoor van gemeenten en provincie samen kan ook de precariobelasting van de provincie innen**, en bij elke toegestane ambtenaar hoort iemand die de verzending regelt. -/
theorem Ambtenaarherkomst.verzender (h : Ambtenaarherkomst) (b : Bool) : (Ambtenaarherkomst.samenwerkingsverband .openbaarLichaam b).toegestaan = b ∧ (Ambtenaarherkomst.samenwerkingsverband .bedrijfsvoeringsorganisatie b).toegestaan = b ∧
    (Ambtenaarherkomst.samenwerkingsverband .gemeenschappelijkOrgaan b).toegestaan = false ∧ (h.toegestaan = true → h.wijstVerzenderAan.isSome = true) := by
  refine ⟨by cases b <;> rfl, by cases b <;> rfl, by cases b <;> rfl, ?_⟩
  rcases h with _ | _ | ⟨v, r⟩
  · intro _; rfl
  · intro _; rfl
  · cases v <;> cases r <;> decide

/-- Art. 227d lid 1: bij heffing op andere wijze regelt de verordening zelf hoe wordt geheven en bekendgemaakt; gedeputeerde staten geven alleen nadere regels als zij dat bepaalt. -/
@[artikel "227d" 1]
def art227d_lid1_inOrde (w : Gemeentewet.Heffingswijze) (wijzeInVerordening bekendmakingInVerordening nadereRegels delegatie : Bool) : Bool :=
  !(w == .andere) || (wijzeInVerordening && bekendmakingInVerordening && (delegatie || !nadereRegels))

/-- Art. 227d lid 2 onder c: wat als dagtekening van het aanslagbiljet geldt: de schriftelijke kennisgeving, of anders de dag waarop het bedrag ter kennis kwam. -/
@[artikel "227d" 2]
def art227d_dagtekening (schriftelijkeKennisgeving : Option Dag) (terKennisGebracht : Dag) : Dag :=
  match schriftelijkeKennisgeving with
  | some dag => dag
  | none => terKennisGebracht

/-! ## Art. 228 en 230: welke artikelen niet gelden -/

/-- Art. 228: hele artikelen van de Algemene wet inzake rijksbelastingen die bij heffing nooit gelden. -/
@[artikel "228"]
def art228_buitenToepassing : List String :=
  ["3", "37", "38", "39", "47a", "48", "52", "53", "54", "55", "62", "66a", "66b", "71", "76", "82", "84", "86", "87", "90", "91", "92", "93", "94", "95"]

/-- Art. 228: van deze artikelen vallen alleen enkele leden weg. -/
@[artikel "228"]
def art228_ledenBuitenToepassing : List (String × List Nat) := [("2", [4]), ("80", [2, 3, 4])]

/-- Art. 228, tweede volzin: wat bij heffing op andere wijze bovendien wegvalt: art. 5, 6 tot en met 9, 11 lid 2 en 12. -/
@[artikel "228"]
def art228_bovendienAndereWijze : List (String × List Nat) := [("5", []), ("6", []), ("7", []), ("8", []), ("9", []), ("11", [2]), ("12", [])]

/-- Art. 228: geldt dit lid van de Algemene wet inzake rijksbelastingen bij de heffing? -/
@[artikel "228"]
def awrGeldt (w : Gemeentewet.Heffingswijze) (artikel : String) (lid : Nat) : Bool :=
  let valtOnder (l : List (String × List Nat)) := l.any fun (a, leden) => a == artikel && (leden.isEmpty || leden.contains lid)
  !(art228_buitenToepassing.contains artikel || valtOnder art228_ledenBuitenToepassing || (w == .andere && valtOnder art228_bovendienAndereWijze))

vereist AlgemeneWetInzakeRijksbelastingen art "6" voor awrGeldt omdat "de aangifte, die bij heffing op andere wijze vervalt"
vereist AlgemeneWetInzakeRijksbelastingen art "3a" voor awrGeldt omdat "de keuze voor digitale berichten, die hier niet is uitgezonderd"

/-- **Bij de provincie mag een belastingplichtige kiezen of hij zijn post digitaal of op papier krijgt, bij de gemeente niet.** Art. 236 Gemeentewet zet art. 3a van de Algemene wet inzake rijksbelastingen uit, art. 228 niet. Verder zijn de lijsten
gelijk. -/
theorem art228_naastGemeentewet : Gemeentewet.art236_buitenToepassing.filter (!art228_buitenToepassing.contains ·) = ["3a"] ∧ art228_buitenToepassing.filter (!Gemeentewet.art236_buitenToepassing.contains ·) = [] ∧ awrGeldt .aanslag "3a" 1 = true ∧
    Gemeentewet.awrGeldt .aanslag "3a" 1 = false ∧ art228_ledenBuitenToepassing = Gemeentewet.art236_ledenBuitenToepassing := by decide

/-- Bij aanslag is er een aangifteplicht, bij een kaartje of nota niet. Van art. 11 valt dan alleen lid 2 weg, van art. 80 blijft altijd lid 1. -/
theorem awrGeldt_grenzen : awrGeldt .aanslag "8" 1 = true ∧ awrGeldt .andere "8" 1 = false ∧ awrGeldt .andere "11" 1 = true ∧ awrGeldt .andere "11" 2 = false ∧ awrGeldt .aanslag "11" 2 = true ∧ awrGeldt .aanslag "80" 1 = true ∧
    awrGeldt .aanslag "80" 2 = false ∧ awrGeldt .aanslag "2" 4 = false ∧ awrGeldt .aanslag "2" 3 = true := by decide

/-- Een bezwaarschrift tegen een provinciale of gemeentelijke aanslag. -/
inductive Belastingheffer where
  | provincie | gemeente
  deriving DecidableEq, Repr

/-- De laatste dag voor de uitspraak op bezwaar tegen een belastingaanslag: bij de provincie, zonder verdaging, zes weken na de bezwaartermijn (art. 7:10 lid 1 Awb), want art. 228 kent geen afwijking; bij de gemeente het einde van het kalenderjaar (art. 236 lid 2
Gemeentewet). -/
@[artikel "228"]
def uitspraakUiterlijk (h : Belastingheffer) (ontvangen eindeBezwaartermijn : Datum) (inLaatsteZesWeken : Bool) : Option Dag :=
  if h == .gemeente && Gemeentewet.art236_lid2_vanToepassing .heffing inLaatsteZesWeken then some (Gemeentewet.art236_lid2_uitersteBeslisdag ontvangen) else Awb.art7_10_uitersteBeslisdag eindeBezwaartermijn.nr false false

/-- **De provincie moet binnen zes weken op een bezwaar beslissen, de gemeente heeft tot oudejaarsdag.** Bij een bezwaar van februari scheelt dat meer dan een half jaar. -/
theorem uitspraakUiterlijk_verschil : uitspraakUiterlijk .provincie ⟨2026, 2, 16⟩ ⟨2026, 3, 13⟩ false = some (Datum.nr ⟨2026, 4, 24⟩) ∧ uitspraakUiterlijk .gemeente ⟨2026, 2, 16⟩ ⟨2026, 3, 13⟩ false = some (Datum.nr ⟨2026, 12, 31⟩) ∧
    uitspraakUiterlijk .gemeente ⟨2026, 12, 1⟩ ⟨2026, 12, 24⟩ true = uitspraakUiterlijk .provincie ⟨2026, 12, 1⟩ ⟨2026, 12, 24⟩ true := by decide +kernel

/-- Art. 230 lid 1 onder a: artikelen die een algemene maatregel van bestuur alsnog van toepassing kan verklaren, met de leden (leeg: het hele artikel). -/
@[artikel "230" 1]
def art230_terugTeHalen : Gemeentewet.Rijksbelastingregeling → List (String × List Nat)
  | .algemeneWet => [("48", []), ("52", []), ("53", [1, 4]), ("54", []), ("55", [])]
  | .invorderingswet1990 => [("59", []), ("62", [])]
  | .kostenwet => []

/-- Wat art. 230 kan terughalen, is door art. 228 uitgezet: zonder AMvB heeft de provincie geen administratieplicht om op te steunen. Van art. 53 kan niet alles terug. -/
theorem art230_herstelt228 : (art230_terugTeHalen .algemeneWet).all (fun a => art228_buitenToepassing.contains a.1) = true ∧ (art230_terugTeHalen .algemeneWet).map (·.1) = Gemeentewet.art246a_terugTeHalen .algemeneWet ∧
    (art230_terugTeHalen .invorderingswet1990).map (·.1) = Gemeentewet.art246a_terugTeHalen .invorderingswet1990 ∧ (art230_terugTeHalen .algemeneWet).contains ("53", [1, 4]) = true := by decide

/-- Art. 230 lid 2: zo'n regel noemt wie verplicht is, voor welke belasting, en de gegevens of het doel. -/
@[artikel "230" 2]
def art230_lid2_inOrde (wie belasting gegevensOfDoel : Bool) : Bool := wie && belasting && gegevensOfDoel

/-! ## Art. 228a–229: aangifte, aanslagbiljet en aanvraag -/

/-- Art. 228a lid 1–3 en 5: is de aangifte gedaan? Op het uitgereikte biljet met bescheiden (de verordening kan afwijken), of mondeling op vordering, met ondertekening als die is gevorderd. -/
@[artikel "228a" 1, artikel "228a" 2, artikel "228a" 3, artikel "228a" 5]
def aangifteGedaan (a : Gemeentewet.Aangifte) (afwijking : Option Bool := none) : Bool :=
  match a with
  | .biljet metBescheiden => afwijking.getD metBescheiden
  | .mondeling gevorderd metBescheiden ondertekeningGevorderd ondertekend => gevorderd && metBescheiden && (ondertekend || !ondertekeningGevorderd)

vereist AlgemeneWetInzakeRijksbelastingen art "6" voor aangifteGedaan omdat "lid 1: uitnodiging tot het doen van aangifte"
vereist AlgemeneWetInzakeRijksbelastingen art "8" voor aangifteGedaan omdat "lid 2: het doen van aangifte"

/-- Art. 228a lid 4 en 228b: de termijn in dagen. De verordening kan de wettelijke maand verkorten, en bij een mondelinge aangifte de ambtenaar nog verder. -/
@[artikel "228a" 4, artikel "228b" 1, artikel "228b" 2]
def aangiftetermijn (wettelijk : Nat) (verordening ambtenaar : Option Nat) (mondeling : Bool) : Nat :=
  let regel := verordening.elim wettelijk (min wettelijk)
  if mondeling then ambtenaar.elim regel (min regel) else regel

vereist AlgemeneWetInzakeRijksbelastingen art "9" voor aangiftetermijn omdat "lid 1 en 3: de termijn bij aanslagbelastingen"
vereist AlgemeneWetInzakeRijksbelastingen art "10" lid 2 voor aangiftetermijn omdat "de termijn bij voldoening op aangifte"
vereist AlgemeneWetInzakeRijksbelastingen art "19" voor aangiftetermijn omdat "lid 1, 3 en 4: de betaaltermijn bij voldoening op aangifte"

/-- Art. 228c: aanslagen van dezelfde soort voor dezelfde belastingplichtige kunnen op één biljet, ook bij verschillende belastingen en bij heffing op andere wijze. -/
@[artikel "228c" 1, artikel "228c" 2]
def art228c_verenigbaar {P : Type} [DecidableEq P] (a b : Gemeentewet.Aanslag P) : Bool := a.soort == b.soort && a.belastingplichtige == b.belastingplichtige

/-- Art. 229 lid 1 en 2: de laatste dag voor een aanvraag om vrijstelling, vermindering, ontheffing of teruggaaf: zes weken na de omstandigheid, of na de dagtekening van het biljet als dat toen nog niet was uitgereikt. `biljet`: (uitgereikt,
dagtekening). -/
@[artikel "229" 1, artikel "229" 2]
def art229_uiterlijk (omstandigheid : Dag) (biljet : Option (Dag × Dag)) : Option Dag :=
  let begin_ := biljet.elim omstandigheid fun (uitgereikt, dagtekening) => if omstandigheid < uitgereikt then dagtekening else omstandigheid
  AlgemeneTermijnenwet.einddag begin_ (.weken 6)

/-- Art. 229 lid 3: wie op de aanvraag beslist, bij voor bezwaar vatbare beschikking: de heffingsambtenaar. -/
@[artikel "229" 3]
def art229_lid3_beslisser : Gemeentewet.Belastingambtenaar := .heffing

end Wetgeving.Provinciewet
