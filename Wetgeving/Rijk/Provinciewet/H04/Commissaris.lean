import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H04.Burgemeester
import Wetgeving.Rijk.Provinciewet.H03.Vergadering

/-!
# Provinciewet, hoofdstuk IV: de commissaris van de Koning (art. 61–79)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

De eed (art. 64), de onverenigbare betrekkingen (67) en de verboden handelingen (68) staan in `H02/Samenstelling.lean`; de bezoldiging (65) staat in `H03/Gedeputeerden.lean`, de kennisgeving (79) in
`H03/Vergadering.lean`. Bij de burgemeester zit de commissaris tussen de raad en de minister; hier doen provinciale staten rechtstreeks zaken met de minister. Art. 74 is vervallen.
-/

namespace Wetgeving.Provinciewet

/-! ## Art. 61–61d en 63: benoeming, herbenoeming en ontslag -/

/-- Art. 61 lid 1 en 61a lid 1: de eerste dag waarop een (her)benoeming voor zes jaar niet meer geldt. -/
@[artikel "61" 1, artikel "61a" 1]
def ambtstermijn (ingang : Dag) : Dag := Kalender.jarenLater ingang 6

/-- Art. 61 lid 2–5: de stappen voor een aanbeveling. -/
@[artikel "61" 2, artikel "61" 3, artikel "61" 4, artikel "61" 5]
inductive Benoemingsstap where
  /-- Lid 2: gedeputeerde staten geven wensen en bedenkingen over de eisen. -/
  | collegeOverEisen
  /-- Lid 2: provinciale staten overleggen met de minister over de eisen. -/
  | overlegMetMinister
  /-- Lid 3: een vertrouwenscommissie uit het midden van provinciale staten. -/
  | vertrouwenscommissie
  /-- Lid 3: de minister geeft een opgave van de sollicitanten met zijn oordeel. -/
  | opgaveSollicitanten
  /-- Lid 4: de commissie brengt verslag uit aan provinciale staten en de minister. -/
  | verslag
  /-- Lid 5. -/
  | aanbeveling
  deriving DecidableEq, Repr

@[inherit_doc Benoemingsstap, artikel "61" 2, artikel "61" 3, artikel "61" 4, artikel "61" 5]
def Benoemingsstap.volgorde : List Benoemingsstap := [.collegeOverEisen, .overlegMetMinister, .vertrouwenscommissie, .opgaveSollicitanten, .verslag, .aanbeveling]

/-- Zijn deze stappen gezet, in de volgorde van de wet? -/
@[artikel "61" 2, artikel "61" 3, artikel "61" 4, artikel "61" 5]
def art61_volgordeGevolgd (gezet : List Benoemingsstap) : Bool := gezet == Benoemingsstap.volgorde

/-- Gedeputeerde staten komen aan het woord vóór het overleg met de minister, en zonder verslag van de commissie is er geen aanbeveling. -/
theorem art61_volgorde : art61_volgordeGevolgd [.collegeOverEisen, .overlegMetMinister, .vertrouwenscommissie, .opgaveSollicitanten, .verslag, .aanbeveling] = true ∧
    art61_volgordeGevolgd [.overlegMetMinister, .collegeOverEisen, .vertrouwenscommissie, .opgaveSollicitanten, .verslag, .aanbeveling] = false ∧
    art61_volgordeGevolgd [.collegeOverEisen, .overlegMetMinister, .vertrouwenscommissie, .opgaveSollicitanten, .aanbeveling] = false := by decide

/-- Art. 61 lid 3: welke kandidaten de vertrouwenscommissie mag beoordelen: ieder die solliciteerde; vindt de minister iemand niet in beginsel geschikt, dan meldt zij hem dat. -/
@[artikel "61" 3]
def art61_lid3_magBeoordelen (gesolliciteerd geschiktVolgensMinister gemeldAanMinister : Bool) : Bool := gesolliciteerd && (geschiktVolgensMinister || gemeldAanMinister)

/-- Art. 61 lid 4: de vertrouwenscommissie vraagt zelf informatie over de kandidaten op, en bestuursorganen moeten die geven. Bij een burgemeester gaat dat via de commissaris. -/
@[artikel "61" 4]
def art61_lid4_moetVerstrekken (isBestuursorgaan nodigVolgensCommissie : Bool) : Bool := isBestuursorgaan && nodigVolgensCommissie

/-- Een sollicitant die de minister niet geschikt vindt, kan toch worden beoordeeld; wie niet solliciteerde niet. -/
theorem art61_kandidaten (g m o n : Bool) : art61_lid3_magBeoordelen true g m = (g || m) ∧ art61_lid3_magBeoordelen false g m = false ∧ art61_lid4_moetVerstrekken o n = (o && n) := by
  cases g <;> cases m <;> cases o <;> cases n <;> decide

/-- Art. 61 lid 5: de laatste dag voor de aanbeveling: vier maanden nadat gesolliciteerd kon worden. -/
@[artikel "61" 5]
def art61_lid5_uiterlijk (gelegenheidSollicitatie : Dag) : Option Dag := AlgemeneTermijnenwet.einddag gelegenheidSollicitatie (.maanden 4)

/-- Art. 61 lid 5 en 6: let de minister op de aanbeveling? Twee personen, of één in een gemotiveerd bijzonder geval dat hij ook bijzonder vindt. -/
@[artikel "61" 5, artikel "61" 6]
def art61_aanbevelingTelt (a : Gemeentewet.Aanbeveling) : Bool :=
  match a.personen with
  | 1 => a.bijzonderGevalGemotiveerd && a.ministerVindtBijzonder
  | 2 => true
  | _ => false

/-- Art. 61 lid 7, 61a lid 5 en 61b lid 6: mag de minister afwijken? Steeds alleen op zwaarwegende gronden; bij de eerste benoeming ook gemotiveerd. -/
@[artikel "61" 7, artikel "61a" 5, artikel "61b" 6]
def ministerMagAfwijken (eersteBenoeming zwaarwegend gemotiveerd : Bool) : Bool := zwaarwegend && (!eersteBenoeming || gemotiveerd)

/-- **Provinciale staten staan sterker tegenover de minister dan een raad.** Bij herbenoeming en ontslag van een burgemeester kan de minister zich ook op het advies van de commissaris beroepen; hier
adviseert niemand en zijn zwaarwegende gronden nodig. -/
theorem ministerMagAfwijken_sterker (m : Bool) : ministerMagAfwijken false false m = false ∧ Gemeentewet.ministerMagAfwijken false false true m = true ∧
    ministerMagAfwijken false true m = true ∧ ministerMagAfwijken true true m = m ∧ ministerMagAfwijken true false m = false := by cases m <;> decide

/-- Art. 61 lid 8: welke fiscale gegevens de minister krijgt: bestuurlijke boeten en strafbeschikkingen, opgelegd of nog op te leggen als de termijn niet voorbij was geweest. -/
@[artikel "61" 8]
def art61_lid8_verstrekken (boeteOfStrafbeschikking opgelegd hadGekundMaarTermijnVerstreken : Bool) : Bool := boeteOfStrafbeschikking && (opgelegd || hadGekundMaarTermijnVerstreken)

vereist AlgemeneWetInzakeRijksbelastingen art "76" voor art61_lid8_verstrekken omdat "de fiscale strafbeschikking"

/-- Art. 61a lid 2: de uiterste dag voor de aanbeveling over herbenoeming: vier maanden voor de eerste dag van de maand van ingang. -/
@[artikel "61a" 2]
def art61a_lid2_uiterlijk (ingang : Datum) : Datum := if ingang.maand ≤ 4 then ⟨ingang.jaar - 1, ingang.maand + 8, 1⟩ else ⟨ingang.jaar, ingang.maand - 4, 1⟩

/-- Art. 61a lid 3 en 4: eerst overleg met de minister over het functioneren, dan een vertrouwenscommissie, dan pas de aanbeveling. -/
@[artikel "61a" 3, artikel "61a" 4]
def art61a_voorbereid (overlegMinister vertrouwenscommissie : Bool) : Bool := overlegMinister && vertrouwenscommissie

/-- Art. 61b lid 1: de Kroon kan de commissaris "te allen tijde" ontslaan op voordracht van de minister; een aanbeveling is daar niet voor nodig. -/
@[artikel "61b" 1]
def art61b_lid1_kanOntslaan (_aanbevelingStaten : Bool) (voordrachtMinister : Bool) : Bool := voordrachtMinister

/-- Art. 61b lid 2–5: is de aanbeveling tot ontslag wegens een verstoorde verhouding goed tot stand gekomen? Overleg met de minister vooraf, de behandeling ten minste twee weken en ten hoogste drie
maanden na de verklaring, en een oproeping met het voorstel achtenveertig uur vooraf. -/
@[artikel "61b" 2, artikel "61b" 3, artikel "61b" 4, artikel "61b" 5]
def art61b_aanbevelingInOrde (a : Gemeentewet.Ontslagaanbeveling) : Bool :=
  a.overlegVooraf && a.vermeldVoorstel && decide (a.verklaring + weken 2 ≤ a.behandeling) && decide (a.behandeling ≤ Kalender.maandenLater a.verklaring 3) && decide (48 ≤ a.urenVooraf)

/-- Art. 61c: is dit openbaar? Beraadslagingen en stukken niet; van de aanbeveling voor de benoeming alleen de eerste naam. -/
@[artikel "61c" 1, artikel "61c" 2, artikel "61c" 3]
def art61c_openbaar : Gemeentewet.Art61c_Stuk → Bool
  | .beraadslagingOfStuk => false
  | .benoeming plaats => plaats == 1
  | .enkelvoudigeBenoeming | .herbenoeming | .ontslag => true

/-- Art. 61d: nadere regels over de procedure bij benoeming, herbenoeming en ontslag kunnen "bij algemene maatregel van bestuur". De grondslag die een regeling dan heeft. -/
@[artikel "61d"]
def art61d_grondslag (bijAmvb : Bool) : Option Grondwet.Grondslag := if bijAmvb then some .krachtensWet else none

/-- Art. 63: alleen een Nederlander kan commissaris worden. -/
@[artikel "63"]
def art63_benoembaar (nederlander : Bool) : Bool := nederlander

/-! ## Art. 62: schorsing -/

/-- Art. 62: is de commissaris op deze dag buiten functie? Het besluit van de minister vervalt als er niet binnen een maand een koninklijk besluit over de schorsing is. -/
@[artikel "62" 1, artikel "62" 2, artikel "62" 3]
def art62_buitenFunctie (b : Gemeentewet.Buitenfunctiestelling) (dag : Dag) : Bool :=
  match b.omtrentSchorsing.filter (·.1 ≤ dag) with
  | some (_, geschorst) => geschorst
  | none => b.doorMinister.any fun besluit => decide (besluit ≤ dag) && decide (dag ≤ Kalender.maandenLater besluit 1)

/-! ## Art. 65, 66 en 69–73: rechtspositie, woonplaats, afwezigheid en post -/

/-- Art. 65 lid 5, 6 en 7: naar welk lid van het artikel elk van deze leden verwijst. -/
@[artikel "65" 5, artikel "65" 6, artikel "65" 7]
def art65_verwijzingen : List (Nat × Nat) := [(5, 5), (6, 5), (7, 7)]

/-- **Drie verwijzingen in art. 65 staan een lid te ver.** Lid 5 en 7 verwijzen naar zichzelf. In het gelijke art. 66 Gemeentewet verwijzen lid 5 en 6 naar lid 4 en lid 7 naar lid 6; zo leest
`bestemming` ze ook hier. -/
@[verkeerdeVerwijzing in "65" lid 5, staat "65" lid 5, bedoeld "65" lid 4,
  verkeerdeVerwijzing in "65" lid 6, staat "65" lid 5, bedoeld "65" lid 4,
  verkeerdeVerwijzing in "65" lid 7, staat "65" lid 7, bedoeld "65" lid 6]
theorem art65_verwijstNaarZichzelf : art65_verwijzingen.filter (fun v => v.1 == v.2) = [(5, 5), (7, 7)] ∧
    art65_verwijzingen.map (fun v => (v.1, v.2 - 1)) = [(5, 4), (6, 4), (7, 6)] := by decide

/-- Art. 65 lid 8: beslag, verrekening en korting (art. 43a–43j) gelden ook voor de bezoldiging van de commissaris. -/
@[artikel "65" 8]
abbrev BezoldigingCommissaris := Gemeentewet.Bezoldiging

/-- Een commissaris die niets erkent en geen akte tekende, houdt zijn bezoldiging: korting vraagt een van de drie bewijzen. -/
theorem art65_korting (b : BezoldigingCommissaris) (v : Nat) : korting b ⟨false, false, false, false⟩ v = 0 ∧ korting b ⟨true, false, false, false⟩ v = min v (voorBeslag b) ∧
    korting b ⟨true, true, true, true⟩ v = 0 := ⟨rfl, rfl, rfl⟩

/-- Art. 66 lid 1–3: de commissaris houdt zich aan de regels over nevenfuncties. Een functie uit hoofde van het ambt hoeft hij niet te melden of openbaar te maken. -/
@[artikel "66" 1, artikel "66" 2, artikel "66" 3]
def art66_inOrde (n : Gemeentewet.Nevenfunctie) : Bool := !n.ongewenst && (n.ambtshalve || (n.gemeld && n.openbaar && n.inkomstenOpenbaar))

/-- Art. 69: het ambt ontheft van wettelijke verplichtingen tot persoonlijke diensten. -/
@[artikel "69"]
def art69_moetDienstVerrichten (wettelijkePersoonlijkeDienst isCommissaris : Bool) : Bool := wettelijkePersoonlijkeDienst && !isCommissaris

/-- Art. 70: "De commissaris heeft zijn werkelijke woonplaats in de provincie." Anders dan art. 71 Gemeentewet kent het artikel geen ontheffing. -/
@[artikel "70"]
def art70_voldaan {P : Type} [DecidableEq P] (woonplaats : Option P) (provincie : P) : Bool := art2_ingezetene woonplaats provincie

/-- **De commissaris moet vanaf dag één in de provincie wonen.** Een burgemeester kan daarvoor een jaar ontheffing krijgen, en een gedeputeerde ook. -/
theorem art70_geenOntheffing {P : Type} [DecidableEq P] (p q : P) (h : q ≠ p) (dag : Dag) (hd : dag < Kalender.maandenLater 0 12) :
    art70_voldaan (some q) p = false ∧ art70_voldaan (some p) p = true ∧ Gemeentewet.art71_voldaan false (some { vanaf := 0, doorRaad := 12 }) dag = true := by
  refine ⟨by simp [art70_voldaan, art2_ingezetene, h], by simp [art70_voldaan, art2_ingezetene], ?_⟩
  simp [Gemeentewet.art71_voldaan, Gemeentewet.Woonplichtontheffing.toegestaan, hd]

/-- Art. 71: mag de commissaris zolang weg uit de provincie? Meer dan zes weken alleen met toestemming van de minister, die er niet komt als het belang van de provincie zich verzet. De termijn wordt niet
verlengd (lid 2). -/
@[artikel "71" 1, artikel "71" 2]
def art71_magWeg (vertrek terug : Dag) (toestemming belangVerzetZich : Bool) : Bool := decide (terug ≤ vertrek + weken 6) || (toestemming && !belangVerzetZich)

/-- Art. 72 lid 1: de onderwerpen van de rechtspositie die bij of krachtens AMvB worden geregeld. Georganiseerd overleg, dat art. 73 Gemeentewet wel noemt, staat er niet bij. -/
@[artikel "72" 1, artikel "72" 2]
def art72_onderwerpen : List Gemeentewet.Art73_Onderwerp := [.benoemingSchorsingOntslag, .geschiktheid, .ziekte, .arbeidsbescherming, .overig]

/-- Art. 72 lid 1: is een AMvB nodig? "Voor zover dit niet bij de wet is geschied." -/
@[artikel "72" 1]
def art72_amvbNodig (o : Gemeentewet.Art73_Onderwerp) (inWetGeregeld : Bool) : Bool := art72_onderwerpen.contains o && !inWetGeregeld

/-- Het enige verschil met de burgemeester is het georganiseerd overleg. -/
theorem art72_naastGemeentewet (o : Gemeentewet.Art73_Onderwerp) (w : Bool) : art72_amvbNodig o w = (o.amvbNodig w && o != .georganiseerdOverleg) := by cases o <;> cases w <;> decide

/-- Art. 73: moet de commissaris de ontvangst van een stuk in de volgende statenvergadering melden? Hij opent alles wat aan provinciale staten of gedeputeerde staten is gericht (lid 1), en meldt wat aan
provinciale staten was en niet terstond aan de orde komt (lid 2). -/
@[artikel "73" 1, artikel "73" 2]
def art73_moetMelden (gerichtAan : Orgaan) (terstondAanDeOrde : Bool) : Bool := gerichtAan == .staten && !terstondAanDeOrde

/-! ## Art. 75–78: waarneming -/

/-- Wie het ambt van commissaris waarneemt. -/
@[artikel "75", artikel "76"]
inductive Waarnemer (P : Type) where
  | gedeputeerde (g : P)
  | statenlid (s : P)
  /-- Art. 76: door de regering met de waarneming belast. -/
  | doorRegering (p : P)
  deriving DecidableEq, Repr

/-- De feiten bij verhindering of ontstentenis van de commissaris. -/
@[artikel "75", artikel "76"]
structure Waarneming (P : Type) where
  /-- Art. 76: de regering voorziet, omdat zij het in het belang van de provincie nodig vindt. -/
  regering : Option P := none
  /-- Art. 75 lid 1: de gedeputeerde die gedeputeerde staten aanwijzen; `none`: alle gedeputeerden zijn verhinderd. -/
  aangewezenGedeputeerde : Option P
  /-- Het lid dat provinciale staten in plaats van het langstzittende lid aanwijzen. -/
  aangewezenDoorStaten : Option P := none
  staten : List (Gemeentewet.Art77_Raadslid P)

/-- Art. 75: gaat `a` voor `b`? Langst zittend, en bij gelijke duur "het oudste lid in jaren". -/
@[artikel "75" 1, artikel "75" 2]
def art75_gaatVoor {P : Type} (a b : Gemeentewet.Art77_Raadslid P) : Bool :=
  decide (b.zittingsduur < a.zittingsduur) || (a.zittingsduur == b.zittingsduur && decide (a.geboren ≤ b.geboren))

/-- Art. 75: het statenlid dat zonder aanwijzing waarneemt. -/
@[artikel "75" 1, artikel "75" 2]
def art75_langstzittende {P : Type} : List (Gemeentewet.Art77_Raadslid P) → Option (Gemeentewet.Art77_Raadslid P)
  | [] => none
  | a :: l => match art75_langstzittende l with
    | none => some a
    | some b => some (if art75_gaatVoor a b then a else b)

/-- Het statenlid dat in aanmerking komt: wie provinciale staten aanwijzen, anders het langstzittende lid. -/
@[artikel "75" 1, artikel "75" 2]
def Waarneming.lid {P : Type} (w : Waarneming P) : Option P := w.aangewezenDoorStaten.or ((art75_langstzittende w.staten).map (·.persoon))

/-- Art. 75 en 76 lid 1: wie het ambt waarneemt. -/
@[artikel "75" 1, artikel "75" 2, artikel "76" 1]
def Waarneming.ambt {P : Type} (w : Waarneming P) : Option (Waarnemer P) :=
  match w.regering, w.aangewezenGedeputeerde with
  | some p, _ => some (.doorRegering p)
  | none, some g => some (.gedeputeerde g)
  | none, none => w.lid.map .statenlid

/-- Art. 75 lid 1: het voorzitterschap van provinciale staten gaat naar een statenlid, niet naar de waarnemende gedeputeerde. Voorziet de regering, dan neemt die persoon het hele ambt waar. -/
@[artikel "75" 1, artikel "76" 1]
def Waarneming.voorzitterStaten {P : Type} (w : Waarneming P) : Option P := w.regering.or w.lid

/-- Een gedeputeerde neemt het ambt waar en een statenlid de voorzittershamer: van twee leden die even lang zitten, de oudste. Voorziet de regering, dan is alles voor haar waarnemer. -/
theorem waarneming_verdeeld : let w : Waarneming String := { aangewezenGedeputeerde := some "G", staten := [⟨"A", 1000, 50⟩, ⟨"B", 3000, 90⟩, ⟨"C", 3000, 70⟩] }
    w.ambt = some (.gedeputeerde "G") ∧ w.voorzitterStaten = some "C" ∧ { w with aangewezenDoorStaten := some "B" }.voorzitterStaten = some "B" ∧
    { w with aangewezenGedeputeerde := none }.ambt = some (.statenlid "C") ∧ { w with regering := some "R" }.ambt = some (.doorRegering "R") ∧
    { w with regering := some "R" }.voorzitterStaten = some "R" := by decide

/-- Art. 75 lid 1: van de aanwijzing van een gedeputeerde krijgt de minister schriftelijk bericht. Voor een waarnemend statenlid (lid 2) staat dat er niet. -/
@[artikel "75" 1]
def Waarnemer.meldenAanMinister {P : Type} : Waarnemer P → Bool
  | .gedeputeerde _ => true
  | _ => false

/-- Art. 76 lid 1: mag de regering voorzien? In het belang van de provincie, en na provinciale staten te hebben gehoord, tenzij gewichtige redenen zich verzetten. -/
@[artikel "76" 1]
def art76_magVoorzien (belangProvincie statenGehoord gewichtigeRedenen : Bool) : Bool := belangProvincie && (statenGehoord || gewichtigeRedenen)

/-- Art. 76 lid 2: alleen wie door de regering is aangewezen, legt de eed af, en wel in handen van de minister. -/
@[artikel "76" 2]
def Waarnemer.legtEedAf {P : Type} : Waarnemer P → Option Eedafnemer
  | .doorRegering _ => some .minister
  | _ => none

/-- Een waarnemer van de regering legt de eed bij de minister af, terwijl een nieuwe commissaris naar de Koning moet. -/
theorem waarnemer_eed {P : Type} (p : P) : (Waarnemer.doorRegering p).legtEedAf = some .minister ∧ (Eedplichtige.ambt .commissaris).magBij false .minister = false ∧
    (Waarnemer.gedeputeerde p).legtEedAf = none ∧ (Waarnemer.statenlid p).legtEedAf = none ∧ (Waarnemer.gedeputeerde p).meldenAanMinister = true ∧
    (Waarnemer.statenlid p).meldenAanMinister = false ∧ (Waarnemer.doorRegering p).meldenAanMinister = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 77: de vergoeding van de waarnemer staat bij of krachtens AMvB. Dat zij ten laste van de provincie komt, zegt het artikel niet; art. 79 Gemeentewet zegt dat wel van de gemeente. -/
@[artikel "77"]
def art77_grondslag : Grondwet.Opdracht := ⟨.bijOfKrachtens, true⟩

/-- Art. 78: voor de waarnemer gelden art. 63 (Nederlanderschap), 66, 67 en 68. De woonplicht van art. 70 niet. -/
@[artikel "78"]
def art78_magWaarnemen (nederlander : Bool) (betrekkingen : List Betrekking) : Bool := art63_benoembaar nederlander && betrekkingen.all (!onverenigbaar .commissaris ·)

/-- **Art. 78 en 75 botsen naar de letter**, net als art. 80 en 77 Gemeentewet: een waarnemend gedeputeerde of statenlid heeft precies een betrekking die art. 67 verbiedt. Interpretatiekeuze: art. 75 gaat als
bijzondere regel voor; art. 78 geldt voor zijn andere betrekkingen. -/
theorem art78_botstMetArt75 : art78_magWaarnemen true [.gedeputeerde true] = false ∧ art78_magWaarnemen true [.statenlid true] = false ∧ art78_magWaarnemen true [] = true ∧
    art78_magWaarnemen false [] = false := by decide

end Wetgeving.Provinciewet
