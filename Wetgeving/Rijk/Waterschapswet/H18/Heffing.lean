import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.Gemeentewet.H15.Heffing
import Wetgeving.Rijk.Gemeentewet.H15.Belastingen
import Wetgeving.Rijk.Waterschapswet.H17b.Zuiveringsheffing
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen

/-!
# Waterschapswet, hoofdstuk XVIII: heffing (art. 123–134 en 136)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Art. 130 en 135 zijn vervallen. Van elke rijksbelastingwet geldt wat dit hoofdstuk niet uitzet.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 123: rijksbelastingrecht met andere functionarissen -/

/-- Art. 123 lid 1 onder b: "Algemene wet" is hier de Algemene wet inzake rijksbelastingen. -/
@[artikel "123" 1]
def art123_algemeneWet : Gemeentewet.Rijksbelastingregeling := .algemeneWet

/-- Art. 123 lid 1 onder a en lid 2: gelden de rijksbelastingwetten "als waren die belastingen rijksbelastingen"? Voor elke belasting van art. 113, ook de rechten (art. 115 lid 2). -/
@[artikel "123" 1, artikel "123" 2]
def art123_lid2_geldt (_ : Waterschapsbelasting) (_ : Gemeentewet.Rijksbelastingregeling) : Bool := true

/-- Wie bij waterschapsbelastingen in de plaats van een rijksfunctionaris komt (art. 123 lid 3). -/
@[artikel "123" 3]
inductive Waterschapsfunctionaris where
  /-- a: het dagelijks bestuur; f: het algemeen bestuur. -/
  | orgaan (o : Orgaan)
  /-- b en c: de heffings- of de invorderingsambtenaar. -/
  | belastingambtenaar (a : Gemeentewet.Belastingambtenaar)
  /-- d. -/
  | ambtenaren
  /-- e: een aangewezen ambtenaar, of een aangewezen gerechtsdeurwaarder. -/
  | deurwaarder
  deriving DecidableEq, Repr

vereist Gerechtsdeurwaarderswet voor Waterschapsfunctionaris omdat "onder e: een gerechtsdeurwaarder kan belastingdeurwaarder van het waterschap zijn"

/-- Art. 123 lid 3 onder a–f: de functionaris bij elke rijksfunctionaris. -/
@[artikel "123" 3]
def waterschapsfunctionaris : Gemeentewet.Rijksorgaan → Waterschapsfunctionaris
  | .ministerBestuurOfDirecteur => .orgaan .dagelijksBestuur
  | .functionaris .inspecteur => .belastingambtenaar .heffing
  | .functionaris .ontvanger => .belastingambtenaar .invordering
  | .ambtenaarBelastingdienst => .ambtenaren
  | .belastingdeurwaarder => .deurwaarder
  | .tweedeKamer => .orgaan .algemeenBestuur

/-- Elke rol blijft een eigen rol, en de voorzitter heeft er geen. -/
theorem waterschapsfunctionaris_verschillend (a b : Gemeentewet.Rijksorgaan) (h : waterschapsfunctionaris a = waterschapsfunctionaris b) : a = b ∧ waterschapsfunctionaris a ≠ .orgaan .voorzitter := by
  rcases a with _ | (_ | _) | _ | _ | _ <;> rcases b with _ | (_ | _) | _ | _ | _ <;> simp_all [waterschapsfunctionaris]

/-- Art. 123 lid 4 en 5: hoe de rijksbelastingwetten verder worden gelezen. Lid 5 geldt alleen voor art. 24 Invorderingswet 1990. -/
@[artikel "123" 4, artikel "123" 5]
def art123_gelezenAls (woorden : String) : String :=
  if woorden == "algemene maatregel van bestuur" || woorden == "ministeriële regeling" then "besluit van het dagelijks bestuur" else if woorden == "de Staat" then "het waterschap" else woorden

vereist Invorderingswet1990 art "24" voor art123_gelezenAls omdat "lid 5: verrekening, met het waterschap in plaats van de Staat"

/-- Art. 123 lid 6: staatssteun uit een waterschapsbelasting wordt teruggevorderd als een Commissiebesluit daartoe verplicht. -/
@[artikel "123" 6]
def art123_lid6_terugvordering (commissiebesluitVerplicht uitWaterschapsbelasting : Bool) : Bool := commissiebesluitVerplicht && uitWaterschapsbelasting

vereist WetTerugvorderingStaatssteun art "1" voor art123_lid6_terugvordering omdat "het Commissiebesluit"
vereist AlgemeneWetInzakeRijksbelastingen art "20a" voor art123_lid6_terugvordering omdat "de wijze van terugvorderen"

/-- Het dagelijks bestuur maakt regels waar bij het Rijk een minister dat doet; een ander woord blijft staan. -/
theorem art123_lezing (b : Waterschapsbelasting) (r : Gemeentewet.Rijksbelastingregeling) (c u : Bool) : art123_gelezenAls "ministeriële regeling" = "besluit van het dagelijks bestuur" ∧ art123_gelezenAls "algemene maatregel van bestuur" = "besluit van het dagelijks bestuur" ∧
    art123_gelezenAls "de Staat" = "het waterschap" ∧ art123_gelezenAls "de wet" = "de wet" ∧ art123_lid2_geldt b r = true ∧ art123_lid6_terugvordering c u = (c && u) ∧ art123_algemeneWet = Gemeentewet.art230_algemeneWet := ⟨by decide, by decide, by decide, by decide, rfl, rfl, rfl⟩

/-! ## Art. 124: samen heffen -/

/-- Waar de aangewezen belastingambtenaar werkt (art. 124 lid 3 en 5). -/
@[artikel "124" 3, artikel "124" 5]
inductive Ambtenaarherkomst where
  | eigenWaterschap
  /-- Lid 3: een ander waterschap; `alleBesturen`: de dagelijkse besturen van alle betrokken waterschappen besloten het. -/
  | anderWaterschap (alleBesturen : Bool)
  /-- Lid 5: een samenwerkingsverband; `bijRegeling`: bepaald bij of krachtens de regeling. -/
  | samenwerkingsverband (v : WetGemeenschappelijkeRegelingen.Vorm) (bijRegeling : Bool)
  deriving DecidableEq, Repr

/-- Art. 124 lid 3 en 5: mag deze ambtenaar worden aangewezen? Bij een samenwerkingsverband moet het een openbaar lichaam of bedrijfsvoeringsorganisatie zijn. -/
@[artikel "124" 3, artikel "124" 5]
def Ambtenaarherkomst.toegestaan : Ambtenaarherkomst → Bool
  | .eigenWaterschap => true
  | .anderWaterschap alle => alle
  | .samenwerkingsverband .openbaarLichaam bijRegeling | .samenwerkingsverband .bedrijfsvoeringsorganisatie bijRegeling => bijRegeling
  | .samenwerkingsverband _ _ => false

/-- Art. 124 lid 1, 4 en 6: wie een ander kan aanwijzen om aanslagbiljetten te versturen: het bestuur waar de invorderingsambtenaar werkt. -/
@[artikel "124" 1, artikel "124" 4, artikel "124" 6]
def Ambtenaarherkomst.wijstVerzenderAan : Ambtenaarherkomst → Option String
  | .eigenWaterschap => some "het dagelijks bestuur"
  | .anderWaterschap _ => some "het dagelijks bestuur van het andere waterschap"
  | .samenwerkingsverband .openbaarLichaam _ => some "het dagelijks bestuur van het openbaar lichaam"
  | .samenwerkingsverband .bedrijfsvoeringsorganisatie _ => some "het bestuur van de bedrijfsvoeringsorganisatie"
  | .samenwerkingsverband _ _ => none

vereist Invorderingswet1990 art "8" lid 1 voor Ambtenaarherkomst.wijstVerzenderAan omdat "toezending of uitreiking van aanslagbiljetten"

/-- Art. 124 lid 2: treedt het dagelijks bestuur van één waterschap in de plaats van dat van een ander? Alleen als alle betrokken dagelijkse besturen dat bepalen. -/
@[artikel "124" 2]
def art124_lid2_eenBestuur (besluiten : List Bool) : Bool := decide (2 ≤ besluiten.length) && besluiten.all id

/-- **Een belastingkantoor van waterschappen en gemeenten samen kan de aanslag sturen**; een gemeenschappelijk orgaan heeft geen eigen ambtenaren en kan het niet. Bij elke toegestane ambtenaar hoort iemand die de verzending regelt. -/
theorem ambtenaarherkomst_verzender (h : Ambtenaarherkomst) (b : Bool) : (Ambtenaarherkomst.samenwerkingsverband .openbaarLichaam b).toegestaan = b ∧ (Ambtenaarherkomst.samenwerkingsverband .bedrijfsvoeringsorganisatie b).toegestaan = b ∧ (Ambtenaarherkomst.anderWaterschap b).toegestaan = b ∧
    (Ambtenaarherkomst.samenwerkingsverband .gemeenschappelijkOrgaan b).toegestaan = false ∧ (h.toegestaan = true → h.wijstVerzenderAan.isSome = true) ∧ art124_lid2_eenBestuur [true, b] = b ∧ art124_lid2_eenBestuur [true] = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, by cases b <;> decide, by decide⟩
  rcases h with _ | _ | ⟨v, r⟩
  · intro _; rfl
  · intro _; rfl
  · cases v <;> cases r <;> decide

/-- Wie de invordering doet, regelt ook de post: bij een belastingkantoor is dat het bestuur daarvan. -/
theorem wijstVerzenderAan_wie (b : Bool) : Ambtenaarherkomst.eigenWaterschap.wijstVerzenderAan = some "het dagelijks bestuur" ∧ (Ambtenaarherkomst.anderWaterschap b).wijstVerzenderAan = some "het dagelijks bestuur van het andere waterschap" ∧
    (Ambtenaarherkomst.samenwerkingsverband .openbaarLichaam b).wijstVerzenderAan = some "het dagelijks bestuur van het openbaar lichaam" ∧ (Ambtenaarherkomst.samenwerkingsverband .bedrijfsvoeringsorganisatie b).wijstVerzenderAan = some "het bestuur van de bedrijfsvoeringsorganisatie" ∧
    (Ambtenaarherkomst.samenwerkingsverband .centrum b).wijstVerzenderAan = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Art. 125 en 125a: de wijze van heffen -/

/-- Art. 123 lid 1 onder c en 125: mag de belasting zo worden geheven? Bij aanslag, voldoening op aangifte of op andere wijze, niet bij afdracht op aangifte. -/
@[artikel "123" 1, artikel "125"]
def heffingswijzeToegestaan : Gemeentewet.Heffingswijze → Bool
  | .aanslag | .voldoeningOpAangifte | .andere => true
  | .afdrachtOpAangifte => false

/-- Art. 125a lid 1: bij heffing op andere wijze regelt de verordening zelf hoe wordt geheven en bekendgemaakt; het dagelijks bestuur geeft alleen nadere regels als zij dat bepaalt. -/
@[artikel "125a" 1]
def art125a_lid1_inOrde (w : Gemeentewet.Heffingswijze) (wijzeInVerordening bekendmakingInVerordening nadereRegels delegatie : Bool) : Bool := w != .andere || (wijzeInVerordening && bekendmakingInVerordening && (!nadereRegels || delegatie))

/-- Art. 125a lid 2 onder c: wat als dagtekening van het aanslagbiljet geldt: de schriftelijke kennisgeving, of anders de dag waarop het bedrag ter kennis kwam. -/
@[artikel "125a" 2]
def art125a_dagtekening (schriftelijkeKennisgeving : Option Dag) (terKennisGebracht : Dag) : Dag := schriftelijkeKennisgeving.getD terKennisGebracht

/-! ## Art. 126 en 126a: welke artikelen niet gelden -/

/-- Art. 126 lid 1: hele artikelen van de Algemene wet inzake rijksbelastingen die bij heffing nooit gelden. -/
@[artikel "126" 1]
def art126_buitenToepassing : List String :=
  ["3", "3a", "37", "38", "39", "47a", "48", "52", "53", "54", "55", "62", "66a", "66b", "71", "76", "82", "84", "86", "87", "90", "91", "92", "93", "94", "95"]

/-- Art. 126 lid 1: van deze artikelen vallen alleen enkele leden weg. -/
@[artikel "126" 1]
def art126_ledenBuitenToepassing : List (String × List Nat) := [("2", [4]), ("80", [2, 3, 4])]

/-- Art. 126 lid 1, tweede volzin: wat bij heffing op andere wijze bovendien wegvalt: art. 5, 6 tot en met 9, 11 lid 2 en 12. -/
@[artikel "126" 1]
def art126_bovendienAndereWijze : List (String × List Nat) := [("5", []), ("6", []), ("7", []), ("8", []), ("9", []), ("11", [2]), ("12", [])]

/-- Art. 126 lid 1: geldt dit lid van de Algemene wet inzake rijksbelastingen bij de heffing? -/
@[artikel "126" 1]
def awrGeldt (w : Gemeentewet.Heffingswijze) (artikel : String) (lid : Nat) : Bool :=
  let valtOnder (l : List (String × List Nat)) := l.any fun (a, leden) => a == artikel && (leden.isEmpty || leden.contains lid)
  !(art126_buitenToepassing.contains artikel || valtOnder art126_ledenBuitenToepassing || (w == .andere && valtOnder art126_bovendienAndereWijze))

vereist AlgemeneWetInzakeRijksbelastingen art "6" voor awrGeldt omdat "de aangifte, die bij heffing op andere wijze vervalt"

/-- Bij aanslag is er een aangifteplicht, bij een kaartje of nota niet. Van art. 11 valt dan alleen lid 2 weg, van art. 80 blijft altijd lid 1. -/
theorem awrGeldt_grenzen (n s d b : Bool) (k : Dag) : awrGeldt .aanslag "8" 1 = true ∧ awrGeldt .andere "8" 1 = false ∧ awrGeldt .andere "11" 1 = true ∧ awrGeldt .andere "11" 2 = false ∧ awrGeldt .aanslag "11" 2 = true ∧ awrGeldt .aanslag "80" 1 = true ∧ awrGeldt .aanslag "80" 2 = false ∧
    awrGeldt .aanslag "2" 4 = false ∧ awrGeldt .aanslag "2" 3 = true ∧ awrGeldt .aanslag "3a" 1 = false ∧ heffingswijzeToegestaan .afdrachtOpAangifte = false ∧ art125a_lid1_inOrde .andere n s d b = (n && s && (!d || b)) ∧ art125a_lid1_inOrde .aanslag n s d b = true ∧
    art125a_dagtekening none k = k ∧ art125a_dagtekening (some (k + 1)) k = k + 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, ?_, rfl, rfl, rfl⟩
  cases n <;> cases s <;> cases d <;> cases b <;> decide

/-- Art. 126 lid 2 en 131: de laatste dag voor de uitspraak op bezwaar: het einde van het kalenderjaar, of de termijn van art. 7:10 lid 1 Awb als het bezwaar in de laatste zes weken kwam. Loopt er ook bezwaar tegen de WOZ-waarde, dan begint de termijn pas als die vaststaat. -/
@[artikel "126" 2, artikel "131"]
def uitspraakUiterlijk (ontvangen eindeBezwaartermijn : Datum) (inLaatsteZesWeken : Bool) (wozOnherroepelijk : Option Datum := none) : Option Dag :=
  match wozOnherroepelijk with
  | some woz => Awb.art7_10_uitersteBeslisdag woz.nr false false
  | none => if inLaatsteZesWeken then Awb.art7_10_uitersteBeslisdag eindeBezwaartermijn.nr false false else some (Datum.nr ⟨ontvangen.jaar, 12, 31⟩)

vereist WetWaarderingOnroerendeZaken art "22" voor uitspraakUiterlijk omdat "de beschikking met de waarde waarop de aanslag berust"

/-- **Op een bezwaar van februari hoeft het waterschap pas op oudejaarsdag te beslissen**, net als een gemeente; wacht de aanslag op een zaak over de WOZ-waarde, dan nog later. -/
theorem uitspraakUiterlijk_termijnen : uitspraakUiterlijk ⟨2026, 2, 16⟩ ⟨2026, 3, 13⟩ false = some (Datum.nr ⟨2026, 12, 31⟩) ∧ uitspraakUiterlijk ⟨2026, 2, 16⟩ ⟨2026, 3, 13⟩ false = some (Gemeentewet.art236_lid2_uitersteBeslisdag ⟨2026, 2, 16⟩) ∧
    uitspraakUiterlijk ⟨2026, 12, 1⟩ ⟨2026, 12, 24⟩ true = Awb.art7_10_uitersteBeslisdag (Datum.nr ⟨2026, 12, 24⟩) false false ∧ uitspraakUiterlijk ⟨2026, 2, 16⟩ ⟨2026, 3, 13⟩ false (some ⟨2027, 3, 1⟩) = Awb.art7_10_uitersteBeslisdag (Datum.nr ⟨2027, 3, 1⟩) false false := by decide +kernel

/-- Art. 126a lid 1: artikelen die een algemene maatregel van bestuur alsnog van toepassing kan verklaren, met de leden (leeg: het hele artikel). -/
@[artikel "126a" 1]
def art126a_terugTeHalen : Gemeentewet.Rijksbelastingregeling → List (String × List Nat)
  | .algemeneWet => [("48", []), ("52", []), ("53", [1, 4]), ("54", []), ("55", [])]
  | .invorderingswet1990 => [("59", []), ("62", [])]
  | .kostenwet => []

/-- Art. 126a lid 2: zo'n regel noemt wie verplicht is, voor welke belasting, en de gegevens of het doel. -/
@[artikel "126a" 2]
def art126a_lid2_inOrde (wie belasting gegevensOfDoel : Bool) : Bool := wie && belasting && gegevensOfDoel

/-- Wat art. 126a kan terughalen, is door art. 126 uitgezet: zonder algemene maatregel van bestuur heeft het waterschap geen administratieplicht om op te steunen. -/
theorem art126a_herstelt126 (a b c : Bool) : (art126a_terugTeHalen .algemeneWet).all (fun x => art126_buitenToepassing.contains x.1) = true ∧ (art126a_terugTeHalen .algemeneWet).map (·.1) = Gemeentewet.art246a_terugTeHalen .algemeneWet ∧
    (art126a_terugTeHalen .invorderingswet1990).map (·.1) = Gemeentewet.art246a_terugTeHalen .invorderingswet1990 ∧ (art126a_terugTeHalen .algemeneWet).contains ("53", [1, 4]) = true ∧ art126a_lid2_inOrde a b c = (a && b && c) := ⟨by decide, by decide, by decide, by decide, rfl⟩

/-! ## Art. 127–129 en 132–136: aangifte, biljet, aanvraag en straf -/

/-- Art. 127 lid 1–3 en 5: is de aangifte gedaan? Op het uitgereikte biljet met bescheiden (de verordening kan afwijken), of mondeling op vordering, met ondertekening als die is gevorderd. -/
@[artikel "127" 1, artikel "127" 2, artikel "127" 3, artikel "127" 5]
def aangifteGedaan (a : Gemeentewet.Aangifte) (afwijking : Option Bool := none) : Bool :=
  match a with
  | .biljet metBescheiden => afwijking.getD metBescheiden
  | .mondeling gevorderd metBescheiden ondertekeningGevorderd ondertekend => gevorderd && metBescheiden && (ondertekend || !ondertekeningGevorderd)

vereist AlgemeneWetInzakeRijksbelastingen art "8" voor aangifteGedaan omdat "lid 2: het doen van aangifte"

/-- Art. 127 lid 4 en 128: de termijn in dagen. De verordening kan de wettelijke maand verkorten, en bij een mondelinge aangifte de ambtenaar nog verder. -/
@[artikel "127" 4, artikel "128" 1, artikel "128" 2]
def aangiftetermijn (wettelijk : Nat) (verordening ambtenaar : Option Nat) (mondeling : Bool) : Nat :=
  let regel := verordening.elim wettelijk (min wettelijk)
  if mondeling then ambtenaar.elim regel (min regel) else regel

vereist AlgemeneWetInzakeRijksbelastingen art "9" voor aangiftetermijn omdat "lid 1 en 3: de termijn bij aanslagbelastingen"
vereist AlgemeneWetInzakeRijksbelastingen art "10" lid 2 voor aangiftetermijn omdat "de termijn bij voldoening op aangifte"
vereist AlgemeneWetInzakeRijksbelastingen art "19" voor aangiftetermijn omdat "lid 1, 3 en 4: de betaaltermijn bij voldoening op aangifte"

/-- Een termijn wordt nooit langer dan de wettelijke, en een aangever die weigert te tekenen, heeft geen aangifte gedaan. -/
theorem aangifte_grenzen (w : Nat) (v a : Option Nat) (m g b o : Bool) (x : Option Bool) : aangiftetermijn w v a m ≤ w ∧ aangiftetermijn 30 (some 14) (some 5) true = 5 ∧ aangiftetermijn 30 (some 14) (some 5) false = 14 ∧ aangifteGedaan (.mondeling g b true false) x = false ∧
    aangifteGedaan (.mondeling g b false o) x = (g && b) ∧ aangifteGedaan (.biljet b) = b ∧ aangifteGedaan (.biljet false) (some true) = true := by
  refine ⟨?_, by decide, by decide, by simp [aangifteGedaan], by simp [aangifteGedaan], rfl, rfl⟩
  cases v <;> cases a <;> cases m <;> simp [aangiftetermijn] <;> omega

/-- Een handeling van een belastingambtenaar bij controle (art. 128a). -/
@[artikel "128a"]
inductive Controlehandeling where
  /-- a: een plaats betreden, zo nodig met de sterke arm. -/
  | betreden (woning : Bool)
  /-- b: monsters nemen van afgevoerd of geloosd afvalwater. -/
  | monsters
  deriving DecidableEq, Repr

/-- Art. 128a: mag het? Alleen voor de zuiveringsheffing of de verontreinigingsheffing van de Waterwet, voor zover redelijkerwijs nodig, en nooit in een woning. Toestemming van de bewoner is niet vereist. -/
@[artikel "128a"]
def Controlehandeling.mag (c : Controlehandeling) (voorZuiveringOfVerontreiniging nodig : Bool) : Bool := voorZuiveringOfVerontreiniging && nodig && c != .betreden true

vereist Waterwet art "7.2" lid 2 voor Controlehandeling.mag omdat "ook voor de verontreinigingsheffing"

/-- **De ambtenaar mag het bedrijfsterrein op om monsters te nemen, maar geen woning in**, ook niet met een machtiging op grond van dit artikel. Voor de watersysteemheffing mag hij het niet. -/
theorem controlehandeling_woning (z n : Bool) : (Controlehandeling.betreden true).mag z n = false ∧ (Controlehandeling.betreden false).mag z n = (z && n) ∧ Controlehandeling.monsters.mag z n = (z && n) := by cases z <;> cases n <;> decide

/-- Art. 129: aanslagen van dezelfde soort voor dezelfde belastingplichtige kunnen op één biljet, ook bij verschillende belastingen en bij heffing op andere wijze. -/
@[artikel "129" 1, artikel "129" 2]
def art129_verenigbaar {P : Type} [DecidableEq P] (a b : Gemeentewet.Aanslag P) : Bool := a.belastingplichtige == b.belastingplichtige && a.soort == b.soort

/-- Art. 132 lid 1 en 2: de laatste dag voor een aanvraag om vrijstelling, vermindering, ontheffing of teruggaaf: zes weken na de omstandigheid, of na de dagtekening van het biljet als dat toen nog niet was uitgereikt. `biljet`: (uitgereikt, dagtekening). -/
@[artikel "132" 1, artikel "132" 2]
def art132_uiterlijk (omstandigheid : Dag) (biljet : Option (Dag × Dag)) : Option Dag :=
  let begin_ := biljet.elim omstandigheid fun (uitgereikt, dagtekening) => if omstandigheid < uitgereikt then dagtekening else omstandigheid
  AlgemeneTermijnenwet.einddag begin_ (.weken 6)

/-- Art. 132 lid 3: wie op de aanvraag beslist, bij voor bezwaar vatbare beschikking: de heffingsambtenaar. -/
@[artikel "132" 3]
def art132_lid3_beslisser : Gemeentewet.Belastingambtenaar := .heffing

/-- Art. 133: vrijstelling is verplicht als het volkenrecht ertoe noodzaakt, of het internationale gebruik naar het oordeel van de ministers van IenW en Financiën samen. -/
@[artikel "133"]
def art133_vrijstelling (volkenrechtNoodzaakt gebruikVolgensIenW gebruikVolgensFinancien : Bool) : Bool := volkenrechtNoodzaakt || (gebruikVolgensIenW && gebruikVolgensFinancien)

/-- Art. 134: een vrijstelling, vermindering, ontheffing of teruggaaf uit de verordening kan de heffingsambtenaar ook ambtshalve geven. -/
@[artikel "134"]
def art134_ambtshalve (door : Gemeentewet.Belastingambtenaar) (inVerordening : Gemeentewet.Tegemoetkoming → Bool) (t : Gemeentewet.Tegemoetkoming) : Bool := door == .heffing && inVerordening t

/-- Wie zes weken na de verhuizing om vermindering vraagt, is op tijd; was de aanslag er nog niet, dan telt het biljet. Zes weken na 16 maart 2026 is Koningsdag, dus dan
is het een dag later. Een ambassade betaalt niet, ook als maar één minister dat vindt, zolang het volkenrecht het eist. -/
theorem heffing_aanvraag (v i f : Bool) (t : Gemeentewet.Tegemoetkoming) (a b : Gemeentewet.Aanslag Nat) : let d := Datum.nr ⟨2026, 3, 2⟩
    art132_uiterlijk d none = some (d + 42) ∧ art132_uiterlijk d (some (d + 7, d + 7)) = some (d + 49) ∧ art132_uiterlijk (d + 14) (some (d + 7, d + 7)) = some (d + 57) ∧ art133_vrijstelling v i f = (v || (i && f)) ∧ art134_ambtshalve .heffing (fun _ => v) t = v ∧
    art134_ambtshalve .invordering (fun _ => true) t = false ∧ art132_lid3_beslisser = .heffing ∧ art129_verenigbaar a b = Gemeentewet.art239_verenigbaar a b := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, rfl, by cases v <;> rfl, rfl, rfl, rfl⟩

/-- Art. 136: mag de verordening deze straf stellen op overtreding van een bepaling over heffing en invordering? Uitsluitend een geldboete, en wel van de tweede categorie. -/
@[artikel "136"]
def art136_toegestaan (s : WetboekVanStrafrecht.Strafbedreiging) : Bool := s == { geldboete := .categorie .tweede }

/-- **Wie de belastingverordening overtreedt, kan niet worden opgesloten; wie een keur overtreedt wel.** -/
theorem art136_geenHechtenis : art136_toegestaan { geldboete := .categorie .tweede } = true ∧ art136_toegestaan art81_maximum = false ∧ art81_toegestaan art81_maximum = true ∧ art136_toegestaan { geldboete := .categorie .eerste } = false ∧ art136_toegestaan {} = false := by decide

end Wetgeving.Waterschapswet
