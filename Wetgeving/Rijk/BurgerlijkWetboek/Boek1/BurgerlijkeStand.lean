import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Archiefwet2026.H06.Archiefdiensten
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vormen
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Bewijs

/-!
# Burgerlijk Wetboek Boek 1, titel 4: ambtenaar, registers, bewijs en verbetering (art. 1:16–1:18d en 1:22–1:24b)

Bron: BWBR0002656, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0002656/2027-01-01>

Sinds die dag gaan oude registers naar de decentrale archiefdienst van de Archiefwet 2026 en beheert een archivaris ze (art. 1:17a en 1:17b, Stb. 2026, 149). Tot en met 2026 waren dat
de gemeentelijke archiefbewaarplaats en haar beheerder.

Art. 1:18 lid 4 (akten in elektronische vorm) is volgens de tekst zelf nog niet in werking getreden. Wel verwijst art. 1:18b lid 1 onder c
ernaar.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De ambtenaar (art. 1:16–1:16d) -/

/-- Bij wie een ambtenaar in dienst is (art. 1:16 lid 3). -/
@[artikel "1:16" 3]
inductive Standwerkgever where
  /-- Deze of een andere gemeente. -/
  | gemeente
  /-- Een samenwerkingsverband van art. 8 van de Wet gemeenschappelijke regelingen. -/
  | samenwerkingsverband (v : WetGemeenschappelijkeRegelingen.Vorm)
  /-- Een andere werkgever, zoals een bedrijf of het Rijk. -/
  | anders
  deriving DecidableEq, Repr

/-- Lid 3: bij deze werkgever kan een gewone ambtenaar van de burgerlijke stand in dienst zijn: een gemeente, een openbaar lichaam of een bedrijfsvoeringsorganisatie. Die laatste twee zijn de vormen
die rechtspersoon zijn. -/
@[artikel "1:16" 3]
def Standwerkgever.toegestaan : Standwerkgever → Bool
  | .gemeente => true
  | .samenwerkingsverband v => v.rechtspersoon
  | .anders => false

/-- Lid 2: de aanwijzing door burgemeester en wethouders. -/
@[artikel "1:16" 2]
structure Standaanwijzing where
  vanaf : Dag
  /-- "Een aanwijzing kan voor een bepaalde tijdsduur geschieden": de laatste dag. -/
  totEnMet : Option Dag := none
  /-- De datum waarop de uitoefening van de functie eindigt. -/
  functieEindigt : Option Dag := none
  deriving DecidableEq, Repr

/-- Lid 2: de aanwijzing loopt af met haar duur, en eindigt van rechtswege "met ingang van de datum waarop de uitoefening van de functie (…) eindigt". -/
@[artikel "1:16" 2]
def Standaanwijzing.geldtOp (a : Standaanwijzing) (op : Dag) : Bool :=
  decide (a.vanaf ≤ op) && a.totEnMet.all (decide <| op ≤ ·) && a.functieEindigt.all (decide <| op < ·)

/-- **Wie stopt met de functie, is die dag al geen ambtenaar van de burgerlijke stand meer**, ook als zijn aanwijzing langer zou lopen. Een aanwijzing voor bepaalde tijd geldt nog
wel op haar laatste dag. -/
theorem art1_16_lid2_einde (a : Standaanwijzing) (d : Dag) (h : a.vanaf ≤ d) :
    { a with functieEindigt := some d }.geldtOp d = false ∧ { a with totEnMet := some d, functieEindigt := none }.geldtOp d = true ∧
      { a with totEnMet := some d }.geldtOp (d + 1) = false := by
  refine ⟨by simp [Standaanwijzing.geldtOp], by simp [Standaanwijzing.geldtOp, h], ?_⟩
  simp [Standaanwijzing.geldtOp, Nat.not_succ_le_self]

/-- Lid 4 en 5: de taal van de eed of belofte. -/
@[artikel "1:16" 4, artikel "1:16" 5]
inductive Eedtaal where
  | nederlands
  | fries
  deriving DecidableEq, Repr

/-- Lid 4: een rechtbank waarvoor de eed is afgelegd. -/
@[artikel "1:16" 4]
inductive Eedrechtbank where
  | huidig (r : WetOpDeRechterlijkeIndeling.Rechtbank)
  /-- Een rechtbank die niet meer bestaat. -/
  | opgeheven (naam : String)
  deriving DecidableEq, Repr

/-- Lid 4 en 5: de afgelegde eed of belofte. -/
@[artikel "1:16" 4, artikel "1:16" 5]
structure Standeed where
  voor : Eedrechtbank
  belofte : Bool := false
  taal : Eedtaal := .nederlands
  deriving DecidableEq, Repr

/-- Lid 4 en 5: de slotwoorden; de rest van de tekst is voor eed en belofte gelijk, op "zweer" en "beloof" na. -/
@[artikel "1:16" 4, artikel "1:16" 5]
def Standeed.slotwoorden (e : Standeed) : String :=
  match e.taal, e.belofte with
  | .nederlands, false => "Zo waarlijk helpe mij God almachtig"
  | .nederlands, true => "Dat verklaar en beloof ik"
  | .fries, false => "Sa wier helpe my God almachtich"
  | .fries, true => "Dat ferklearje en ûnthjit ik"

/-- Een kandidaat of benoemde ambtenaar van de burgerlijke stand. -/
@[artikel "1:16" 1, artikel "1:16" 2, artikel "1:16" 3, artikel "1:16" 4]
structure StandAmbtenaar where
  buitengewoon : Bool := false
  /-- Lid 3. -/
  werkgever : Standwerkgever := .gemeente
  /-- Lid 2: maakt in zijn ambt een onderscheid als bedoeld in art. 1 van de Algemene wet gelijke behandeling. Daaronder valt wie geen paren van gelijk geslacht wil
  trouwen. -/
  maaktOnderscheid : Bool := false
  /-- Lid 2: "tenzij het onderscheid is gebaseerd op een wettelijk voorschrift". -/
  opWettelijkVoorschrift : Bool := false
  aanwijzing : Option Standaanwijzing := none
  /-- Lid 4: de gemeente "waar hij voor het eerst wordt benoemd". -/
  eersteGemeente : WetOpDeRechterlijkeIndeling.Gemeente
  /-- Lid 4: de rechtbank waaronder die gemeente toen viel, als de gemeente sindsdien is opgeheven of de indeling is veranderd. `none`: de huidige indeling geldt. -/
  rechtbankToen : Option Eedrechtbank := none
  eed : Option Standeed := none
  deriving DecidableEq, Repr

/-- Lid 2 en 3: aanwijsbaar. -/
@[artikel "1:16" 2, artikel "1:16" 3]
def StandAmbtenaar.aanwijsbaar (a : StandAmbtenaar) : Bool :=
  (!a.maaktOnderscheid || a.opWettelijkVoorschrift) && (a.buitengewoon || a.werkgever.toegestaan)

/-- Lid 2: aanwijsbaar, en op deze dag aangewezen. -/
@[artikel "1:16" 2]
def StandAmbtenaar.aangewezenOp (a : StandAmbtenaar) (op : Dag) : Bool := a.aanwijsbaar && a.aanwijzing.any (·.geldtOp op)

/-- Lid 4: "de rechtbank tot wier rechtsgebied de gemeente behoort waar hij voor het eerst wordt benoemd". Zij volgt uit de Wet op de rechterlijke indeling, tenzij de indeling bij zijn benoeming
anders was. -/
@[artikel "1:16" 4]
def StandAmbtenaar.eedrechtbank (a : StandAmbtenaar) : Option Eedrechtbank := a.rechtbankToen <|> a.eersteGemeente.arrondissement.map .huidig

/-- Lid 4 en 5: hij heeft de eed of belofte afgelegd voor de juiste rechtbank, in het Nederlands of het Fries. -/
@[artikel "1:16" 4, artikel "1:16" 5]
def StandAmbtenaar.beedigd (a : StandAmbtenaar) : Bool := a.eed.any fun e => a.eedrechtbank == some e.voor

/-- Lid 2 en 4: hij mag het ambt uitoefenen na aanwijzing en eed. -/
@[artikel "1:16" 2, artikel "1:16" 4]
def StandAmbtenaar.magWerken (a : StandAmbtenaar) (op : Dag) : Bool := a.aangewezenOp op && a.beedigd

/-- Lid 1: elke gemeente heeft er minstens twee. Een buitengewoon ambtenaar telt niet mee, en wie niet aanwijsbaar is ook niet. De eed hoort bij de toelating tot het ambt (lid 4), niet
bij het tellen. -/
@[artikel "1:16" 1]
def art1_16_genoeg (as : List StandAmbtenaar) (op : Dag) : Bool := decide (2 ≤ (as.filter fun a => !a.buitengewoon && a.aangewezenOp op).length)

/-- **Mensen van een bedrijf tellen niet mee voor de twee ambtenaren, en wie nog niet is aangewezen ook niet.** Wie de eed nog moet afleggen wel. -/
theorem art1_16_lid1_telt (g : WetOpDeRechterlijkeIndeling.Gemeente) (z : Standaanwijzing) (e : Option Standeed) (op : Dag) (h : z.geldtOp op = true) :
    let twee (a : StandAmbtenaar) := art1_16_genoeg [a, a] op
    let a : StandAmbtenaar := { eersteGemeente := g, aanwijzing := some z, eed := e }
    twee a = true ∧ twee { a with werkgever := .anders } = false ∧ twee { a with aanwijzing := none } = false ∧ twee { a with buitengewoon := true } = false ∧
      twee { a with maaktOnderscheid := true } = false ∧ art1_16_genoeg [a] op = false := by
  simp [art1_16_genoeg, StandAmbtenaar.aangewezenOp, StandAmbtenaar.aanwijsbaar, Standwerkgever.toegestaan, h]

/-- **De eed telt alleen voor de juiste rechtbank.** Wie in Leeuwarden begint, zweert in Noord-Nederland; in het Fries mag. -/
theorem art1_16_lid4_rechtbank :
    let a : StandAmbtenaar := { eersteGemeente := ⟨"Leeuwarden", .fryslan⟩, aanwijzing := some { vanaf := 0 }, eed := some { voor := .huidig .noordNederland, taal := .fries } }
    a.magWerken 1 = true ∧ { a with eed := some { voor := .huidig .amsterdam } }.magWerken 1 = false ∧ { a with eed := none }.magWerken 1 = false ∧
      a.eed.map (·.slotwoorden) = some "Sa wier helpe my God almachtich" := by decide +kernel

/-- **Een eed blijft goed als de gemeente of de rechtbank later verdwijnt**: het gaat om de rechtbank waaronder zijn eerste gemeente viel toen hij werd benoemd. -/
theorem art1_16_lid4_opgeheven (a : StandAmbtenaar) (toen r : Eedrechtbank) :
    { a with rechtbankToen := some toen, eed := some { voor := r } }.beedigd = decide (r = toen) := by
  by_cases h : r = toen
  · simp [StandAmbtenaar.beedigd, StandAmbtenaar.eedrechtbank, h]
  · simp [StandAmbtenaar.beedigd, StandAmbtenaar.eedrechtbank, h, Ne.symm h]

/-- **Een weigerambtenaar kan niet worden aangewezen**, ook niet als buitengewoon ambtenaar, tenzij het onderscheid op een wettelijk voorschrift berust. -/
theorem art1_16_weigerambtenaar (a : StandAmbtenaar) (h : a.maaktOnderscheid = true) (op : Dag) :
    ({ a with opWettelijkVoorschrift := false }.magWerken op = false) ∧
      { a with opWettelijkVoorschrift := true }.aanwijsbaar = { a with maaktOnderscheid := false }.aanwijsbaar := by
  simp [StandAmbtenaar.magWerken, StandAmbtenaar.aangewezenOp, StandAmbtenaar.aanwijsbaar, h]

/-- **Gemeenten kunnen hun burgerlijke stand samen onderbrengen, maar niet uitbesteden.** Sinds 1 juli 2025 mag de ambtenaar in dienst zijn van een openbaar lichaam of bedrijfsvoeringsorganisatie; wie bij een bedrijf werkt, kan alleen buitengewoon ambtenaar zijn. -/
theorem art1_16_lid3_samenwerking (a : StandAmbtenaar) (h : a.maaktOnderscheid = false) :
    { a with werkgever := .samenwerkingsverband .openbaarLichaam }.aanwijsbaar = true ∧ { a with werkgever := .samenwerkingsverband .bedrijfsvoeringsorganisatie }.aanwijsbaar = true ∧
      { a with werkgever := .samenwerkingsverband .gemeenschappelijkOrgaan }.aanwijsbaar = a.buitengewoon ∧ { a with werkgever := .anders }.aanwijsbaar = a.buitengewoon := by
  simp [StandAmbtenaar.aanwijsbaar, Standwerkgever.toegestaan, WetGemeenschappelijkeRegelingen.Vorm.rechtspersoon, h]

/-- Een taak bij de burgerlijke stand. -/
@[artikel "1:16a" 1, artikel "1:16a" 2]
inductive Standtaak where
  /-- Lid 1: in het algemeen akten opnemen in de registers. Een akte die een bepaling opdraagt, zoals die van een huwelijk (art. 1:67 lid 2), van een partnerschap (art. 1:80a lid 3) of van een omzetting
  (art. 1:80g), valt onder `omschrevenIn`. -/
  | aktenOpnemen
  /-- Lid 1: latere vermeldingen toevoegen. -/
  | latereVermeldingen
  /-- Lid 1: de instandhouding van de registers. -/
  | instandhouding
  /-- Lid 1: "de zorg voor de toegankelijkheid van de daarin neergelegde gegevens". -/
  | toegankelijkheid
  /-- Een taak die een bepaling van dit boek aan de ambtenaar opdraagt. -/
  | omschrevenIn (v : Vindplaats)
  deriving Repr

/-- Lid 2: "de artikelen 45, 45a, 58, 63, 64, 65, 67, 80a, derde lid, en 80g". -/
@[artikel "1:16a" 2]
def art1_16a_lid2_bepalingen : List Vindplaats :=
  [⟨"1:45", none⟩, ⟨"1:45a", none⟩, ⟨"1:58", none⟩, ⟨"1:63", none⟩, ⟨"1:64", none⟩, ⟨"1:65", none⟩, ⟨"1:67", none⟩, ⟨"1:80a", some 3⟩, ⟨"1:80g", none⟩]

/-- Valt `v` onder `t`? Een heel artikel omvat al zijn leden; een lid alleen zichzelf. -/
@[artikel "1:16a" 2]
def art1_16a_omvat (t v : Vindplaats) : Bool := t.artikel == v.artikel && (t.lid.isNone || t.lid == v.lid)

/-- Art. 1:16a: mag hij deze taak doen? Lid 1: de gewone ambtenaar is met het werk aan de registers belast, en hij doet elke taak die een bepaling van dit boek de ambtenaar opdraagt. Lid 2: een
buitengewoon ambtenaar kan "uitsluitend" worden belast met de taken uit de lijst, en doet daarvan alleen die waarmee hij is belast (`belastMet`). -/
@[artikel "1:16a" 1, artikel "1:16a" 2]
def art1_16a_magTaak (buitengewoon : Bool) (belastMet : List Vindplaats) : Standtaak → Bool
  | .omschrevenIn v => !buitengewoon || (art1_16a_lid2_bepalingen.any (art1_16a_omvat · v) && belastMet.any (art1_16a_omvat · v))
  | _ => !buitengewoon

/-- **Een buitengewoon ambtenaar registreert een partnerschap, maar beslist niet over de beletselen ervan** (art. 1:80a lid 3 en 4). Hij maakt de akten van een huwelijk (art. 1:67 lid 2), een
partnerschap (art. 1:80a lid 3) en een omzetting (art. 1:80g) op, maar geen andere. Hij doet alleen waarmee hij is belast; meer dan de bepalingen van lid 2 kan dat niet zijn. -/
theorem art1_16a_buitengewoon :
    let alles : List Vindplaats := [⟨"1:63", none⟩, ⟨"1:67", none⟩, ⟨"1:80a", none⟩, ⟨"1:80c", none⟩, ⟨"1:80g", none⟩]
    let mag := art1_16a_magTaak true alles
    mag (.omschrevenIn ⟨"1:63", some 1⟩) = true ∧ mag (.omschrevenIn ⟨"1:80a", some 3⟩) = true ∧ mag (.omschrevenIn ⟨"1:80a", some 4⟩) = false ∧
      mag (.omschrevenIn ⟨"1:67", some 2⟩) = true ∧ mag (.omschrevenIn ⟨"1:80g", some 1⟩) = true ∧
      mag (.omschrevenIn ⟨"1:80c", some 1⟩) = false ∧ mag .aktenOpnemen = false ∧ art1_16a_magTaak true [⟨"1:63", none⟩] (.omschrevenIn ⟨"1:80a", some 3⟩) = false ∧
      art1_16a_magTaak false [] .aktenOpnemen = true := by decide

/-- **De lijst van lid 2 beperkt alleen de buitengewoon ambtenaar.** De gewone ambtenaar maakt ook de geboorteakte op (art. 1:19) en verbetert spelfouten (art. 1:24a); een buitengewoon ambtenaar
kan daar niet mee worden belast. -/
theorem art1_16a_gewoon (t : Standtaak) (b : List Vindplaats) : art1_16a_magTaak false b t = true ∧ art1_16a_magTaak true [⟨"1:24a", none⟩] (.omschrevenIn ⟨"1:24a", none⟩) = false ∧
    art1_16a_magTaak true [⟨"1:19", none⟩] (.omschrevenIn ⟨"1:19", some 1⟩) = false := by
  refine ⟨by cases t <;> rfl, by decide, by decide⟩

/-- Art. 1:16b: de ambtenaar procedeert "in de uitoefening van zijn ambt op grond van enige bepaling" van Boek 1 zonder advocaat. `false` zegt alleen dat dit artikel geen vrijstelling geeft. -/
@[artikel "1:16b"]
def art1_16b_zonderAdvocaat (inUitoefeningAmbt opGrondVanBoek1 : Bool) : Bool := inUitoefeningAmbt && opGrondVanBoek1

/-- **Voor een eigen zaak, of een zaak die niet op Boek 1 steunt, geeft art. 1:16b de ambtenaar geen vrijstelling.** -/
theorem art1_16b_alleenAmbt (b : Bool) : art1_16b_zonderAdvocaat false b = false ∧ art1_16b_zonderAdvocaat b false = false ∧ art1_16b_zonderAdvocaat true true = true := by
  cases b <;> decide

/-- Art. 1:16c: geldt voor deze dag de afzonderlijke regeling? Zij is er voor de zaterdag, de zondag, de algemeen erkende feestdagen (hier die van de Algemene termijnenwet) en de dagen
"waarop gemeentelijke diensten niet of slechts gedeeltelijk zijn geopend" en die burgemeester en wethouders daarvoor aanwijzen (`aangewezenDag`). -/
@[artikel "1:16c"]
def art1_16c_aparteRegeling (dag : Dag) (aangewezenDag : Bool) : Bool :=
  (Kalender.weekdag dag).isWeekend || AlgemeneTermijnenwet.isFeestdag dag || aangewezenDag

/-- Art. 1:16c: de uren die burgemeester en wethouders voor een bureau bepalen, als tijdvakken in minuten na middernacht (kwart over twaalf is 735). -/
@[artikel "1:16c"]
structure Openingsregeling where
  bureau : String
  gewoon : List (Nat × Nat)
  /-- De afzonderlijke regeling; leeg: dan dicht. -/
  afzonderlijk : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Art. 1:16c: wanneer het bureau op een dag open is. -/
@[artikel "1:16c"]
def Openingsregeling.uren (r : Openingsregeling) (dag : Dag) (aangewezenDag : Bool := false) : List (Nat × Nat) :=
  if art1_16c_aparteRegeling dag aangewezenDag then r.afzonderlijk else r.gewoon

/-- Een tijdvak waarin het bureau echt open is: het duurt enige tijd en valt binnen de dag. -/
@[artikel "1:16c"]
def art1_16c_openTijdvak (t : Nat × Nat) : Bool := decide (t.1 < t.2) && decide (t.2 ≤ 24 * 60)

/-- Art. 1:16c, eerste zin: voor "elk bureau" zijn uren bepaald waarop het "dagelijks" open is. -/
@[artikel "1:16c"]
def art1_16c_elkBureau (bureaus : List String) (rs : List Openingsregeling) : Bool := bureaus.all fun b => rs.any fun r => r.bureau == b && r.gewoon.any art1_16c_openTijdvak

/-- **Elk bureau is op elke gewone dag enige tijd open**; "van negen tot negen" is geen openingstijd. -/
theorem art1_16c_open (bs : List String) (rs : List Openingsregeling) (b : String) (hb : b ∈ bs) (h : art1_16c_elkBureau bs rs = true) (dag : Dag)
    (hd : art1_16c_aparteRegeling dag false = false) : ∃ r ∈ rs, r.bureau = b ∧ ∃ t ∈ r.uren dag, t.1 < t.2 ∧ t.2 ≤ 24 * 60 := by
  simp only [art1_16c_elkBureau, List.all_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨r, hr, hb', hg⟩ := h b hb
  exact ⟨r, hr, hb', by simpa [Openingsregeling.uren, hd, art1_16c_openTijdvak] using hg⟩

/-- **Een bureau dat alleen van kwart over twaalf tot kwart voor een open is, is open**; een dat om twaalf uur opent en meteen sluit, of pas na middernacht sluit, niet. -/
theorem art1_16c_halfUur : [(735, 765), (0, 1440), (720, 720), (1380, 1441)].map art1_16c_openTijdvak = [true, true, false, false] := by decide

/-- **In het weekend, op Koningsdag en op een aangewezen dag geldt de afzonderlijke regeling.** Koningsdag 2026 is een maandag. -/
theorem art1_16c_dagen :
    [(⟨2026, 4, 25⟩ : Datum), ⟨2026, 4, 26⟩, ⟨2026, 4, 27⟩, ⟨2026, 4, 28⟩].map (art1_16c_aparteRegeling ·.nr false) = [true, true, true, false] ∧
      art1_16c_aparteRegeling (Datum.nr ⟨2026, 4, 28⟩) true = true := by decide +kernel

/-- Wat een bepaling over een algemene maatregel van bestuur zegt. -/
@[artikel "1:16d", artikel "1:18b" 2]
inductive Delegatiewijze where
  /-- "Worden regels gesteld", "wordt geregeld", "te stellen", "vast te stellen", "te vermelden", "aangewezen": de maatregel moet er komen. -/
  | wordtGeregeld
  /-- "Kunnen (…) worden gesteld". -/
  | kan
  deriving DecidableEq, Repr

/-- Onderwerpen die een algemene maatregel van bestuur regelt. Niet in de lijst staat de andere wijze om de identiteit van een aangever vast te stellen (art. 1:19e lid 8 en 1:19h lid 3, zie
`art1_19e_identiteit`): zij is een alternatief voor het identiteitsbewijs, en de tekst zegt niet of de maatregel er moet komen. -/
@[artikel "1:16d", artikel "1:17c", artikel "1:18" 5, artikel "1:18b" 2, artikel "1:18d" 1, artikel "1:18d" 2, artikel "1:19j" 1, artikel "1:19j" 2,
  artikel "1:20d", artikel "1:21" 3, artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:23b" 4, artikel "1:24b" 2, artikel "1:25" 6, artikel "1:28a" 1]
inductive StandAmvb where
  /-- Art. 1:16d: de voorzieningen van burgemeester en wethouders, en verder de taak van de ambtenaar. -/
  | voorzieningenEnTaak
  /-- Art. 1:17c: ook wat de archivaris van art. 1:17b met de registers doet. -/
  | inrichtingRegisters
  /-- Art. 1:18 lid 5. -/
  | opmakenAkten
  /-- Art. 1:18b lid 2. -/
  | elektronischSysteem
  /-- Art. 1:18d lid 1. -/
  | houdenDubbelen
  /-- Art. 1:18d lid 2: ook van de latere vermeldingen die erbij horen. -/
  | bewarenDubbelen
  /-- Art. 1:19j lid 1. -/
  | geboorteEnOverlijden
  /-- Art. 1:19j lid 2: akten bij een verkeersverbod of andere buitengewone omstandigheden, en van gesneuvelde militairen. -/
  | buitengewoneOmstandigheden
  /-- Art. 1:20d. -/
  | latereVermeldingen
  /-- Art. 1:21 lid 3. -/
  | inschrijvingUitspraken
  /-- Art. 1:23b lid 1 en 2: welke gegevens uittreksel en afschrift bevatten. -/
  | gegevensInStuk
  /-- Art. 1:23b lid 4: ook uittreksels uit akten van vóór deze wet. -/
  | afschriftenEnUittreksels
  /-- Art. 1:24b lid 2. -/
  | vermeldingVerbetering
  /-- Art. 1:25 lid 6: welke gegevens de akte van inschrijving van een buitenlandse akte vermeldt. -/
  | gegevensInschrijvingsakte
  /-- Art. 1:28a lid 1: de deskundigen die verklaren over een wijziging van het geslacht. De aanwijzing kan ook "krachtens" de maatregel. -/
  | deskundigenGeslacht
  deriving DecidableEq, Repr

/-- Waar de maatregel op berust. -/
@[artikel "1:16d", artikel "1:17c", artikel "1:18" 5, artikel "1:18b" 2, artikel "1:18d" 1, artikel "1:18d" 2, artikel "1:19j" 1, artikel "1:19j" 2,
  artikel "1:20d", artikel "1:21" 3, artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:23b" 4, artikel "1:24b" 2, artikel "1:25" 6, artikel "1:28a" 1]
def StandAmvb.grondslag : StandAmvb → List Vindplaats
  | .voorzieningenEnTaak => [⟨"1:16d", none⟩]
  | .inrichtingRegisters => [⟨"1:17c", none⟩]
  | .opmakenAkten => [⟨"1:18", some 5⟩]
  | .elektronischSysteem => [⟨"1:18b", some 2⟩]
  | .houdenDubbelen => [⟨"1:18d", some 1⟩]
  | .bewarenDubbelen => [⟨"1:18d", some 2⟩]
  | .geboorteEnOverlijden => [⟨"1:19j", some 1⟩]
  | .buitengewoneOmstandigheden => [⟨"1:19j", some 2⟩]
  | .latereVermeldingen => [⟨"1:20d", none⟩]
  | .inschrijvingUitspraken => [⟨"1:21", some 3⟩]
  | .gegevensInStuk => [⟨"1:23b", some 1⟩, ⟨"1:23b", some 2⟩]
  | .afschriftenEnUittreksels => [⟨"1:23b", some 4⟩]
  | .vermeldingVerbetering => [⟨"1:24b", some 2⟩]
  | .gegevensInschrijvingsakte => [⟨"1:25", some 6⟩]
  | .deskundigenGeslacht => [⟨"1:28a", some 1⟩]

/-- Moet de maatregel er komen, of kan het? -/
@[artikel "1:16d", artikel "1:18b" 2]
def StandAmvb.wijze : StandAmvb → Delegatiewijze
  | .elektronischSysteem => .kan
  | _ => .wordtGeregeld

/-- **Van de onderwerpen in `StandAmvb` is alleen voor het systeem voor elektronische akten een algemene maatregel van bestuur niet verplicht** (art. 1:18b lid 2); de andere "worden" geregeld.
Geen twee onderwerpen berusten op hetzelfde lid. -/
theorem standAmvb_verplicht (o o' : StandAmvb) :
    (o.wijze = .kan ↔ o.grondslag.contains ⟨"1:18b", some 2⟩ = true) ∧ o.grondslag ≠ [] ∧ (o ≠ o' → o.grondslag.any o'.grondslag.contains = false) := by
  cases o <;> cases o' <;> decide

/-! ## De registers (art. 1:17–1:17c) -/

@[artikel "1:17" 1, artikel "1:17" 2]
inductive Standregister where
  | geboorten
  | huwelijken
  | partnerschappen
  | overlijden
  /-- Alleen in Den Haag: uitspraken over huwelijken waarvan de akte niet in Nederland staat (art. 1:21). -/
  | rechterlijkeUitspraken
  deriving DecidableEq, Repr

/-- Art. 1:17: heeft deze gemeente dit register? -/
@[artikel "1:17" 1, artikel "1:17" 2]
def Standregister.bestaatIn (gemeente : String) : Standregister → Bool
  | .rechterlijkeUitspraken => gemeente == "'s-Gravenhage"
  | _ => true

/-- **Elke gemeente heeft vier registers, en Den Haag als enige een vijfde**, dat van de rechterlijke uitspraken. -/
theorem art1_17_vierRegisters (gemeente : String) (r : Standregister) :
    r.bestaatIn "'s-Gravenhage" = true ∧ (gemeente ≠ "'s-Gravenhage" → (r.bestaatIn gemeente = true ↔ r ≠ .rechterlijkeUitspraken)) := by
  cases r <;> simp [Standregister.bestaatIn]

/-- Art. 1:17a lid 2: na hoeveel jaar een afgesloten register naar het archief gaat. Voor het Haagse register van uitspraken noemt de wet
geen termijn. -/
@[artikel "1:17a" 2]
def Standregister.jarenInGemeentehuis : Standregister → Option Nat
  | .geboorten => some 100
  | .huwelijken | .partnerschappen => some 75
  | .overlijden => some 50
  | .rechterlijkeUitspraken => none

/-- Art. 1:17a: mag het register naar de archiefdienst? De dienst moet er zijn (`Archiefwet2026.art6_2_plek`); dat staat in `art1_17a_bestemming`. Overbrengen "vindt eerst plaats" na de termijn van lid 2. Waar de wet geen termijn noemt, houdt zij
het niet tegen. Lezing: het mag vanaf dezelfde datum vijftig, vijfenzeventig of honderd jaar later; andere lezing: pas een dag daarna. Tot de overbrenging ligt het register in het gemeentehuis (lid 1). -/
@[artikel "1:17a" 1, artikel "1:17a" 2]
def Standregister.overbrengenMag (r : Standregister) (afgesloten op : Dag) : Bool :=
  r.jarenInGemeentehuis.all fun n => decide (Kalender.jarenLater afgesloten n ≤ op)

/-- **Een overlijdensakte kan eerder naar het archief dan een geboorteakte**: het register van wie in 1970 stierf mag in 2024 al worden overgebracht, dat van wie toen werd geboren nog niet. -/
theorem art1_17a_volgorde :
    Standregister.overlijden.overbrengenMag (Datum.nr ⟨1970, 12, 31⟩) (Datum.nr ⟨2024, 2, 9⟩) = true ∧
      Standregister.geboorten.overbrengenMag (Datum.nr ⟨1970, 12, 31⟩) (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- **Van de registers die op 31 december 1949 zijn afgesloten, mag dat van overlijden op 31 december 1999 naar het archief, die van huwelijken en partnerschappen op 31 december 2024 en dat van geboorten op
31 december 2049**, en geen dag eerder. -/
theorem art1_17a_eersteDag :
    let mag (r : Standregister) (op : Datum) := r.overbrengenMag (Datum.nr ⟨1949, 12, 31⟩) op.nr
    mag .overlijden ⟨1999, 12, 30⟩ = false ∧ mag .overlijden ⟨1999, 12, 31⟩ = true ∧ mag .huwelijken ⟨2024, 12, 30⟩ = false ∧ mag .huwelijken ⟨2024, 12, 31⟩ = true ∧
      mag .partnerschappen ⟨2024, 12, 30⟩ = false ∧ mag .partnerschappen ⟨2024, 12, 31⟩ = true ∧ mag .geboorten ⟨2049, 12, 30⟩ = false ∧ mag .geboorten ⟨2049, 12, 31⟩ = true := by
  decide +kernel

/-- **Alleen voor het Haagse register van uitspraken geldt geen wachttijd.** -/
theorem art1_17a_haagsRegister (r : Standregister) : (∀ afgesloten op, r.overbrengenMag afgesloten op = true) ↔ r = .rechterlijkeUitspraken := by
  constructor
  · intro h; have := h 366 0; cases r <;> first | rfl | exact absurd this (by decide +kernel)
  · rintro rfl _ _; rfl

/-- Art. 1:17a lid 1: waar een register van de gemeente op dag `op` heen kan: de plek die het college op dag `aangewezen` aanwees, als de wachttijd voorbij is. `none`: het register
blijft in het gemeentehuis. Een plek van vóór 2027 telt vanzelf als decentrale archiefdienst (art. 12.4 lid 1 Archiefwet 2026). -/
@[artikel "1:17a" 1, artikel "1:17a" 2]
def Standregister.art1_17a_bestemming (r : Standregister) (afgesloten : Dag) (aangewezen : Option Dag) (op : Dag) : Option Archiefwet2026.Bewaarplek :=
  if r.overbrengenMag afgesloten op then Archiefwet2026.art6_2_plek aangewezen op else none

/-- **Het overlijdensregister van 1975 kan op 31 december 2026 nog naar de archiefbewaarplaats en een dag later naar de decentrale archiefdienst**, ook als het college geen nieuw
besluit nam. Zonder aangewezen plek, of vóór het einde van de wachttijd, blijft het in het gemeentehuis. -/
theorem art1_17a_bestemming_2027 :
    let naar := Standregister.overlijden.art1_17a_bestemming (Datum.nr ⟨1975, 12, 31⟩)
    naar (some (Datum.nr ⟨2010, 5, 1⟩)) (Datum.nr ⟨2026, 12, 31⟩) = some .archiefbewaarplaats ∧
      naar (some (Datum.nr ⟨2010, 5, 1⟩)) (Datum.nr ⟨2027, 1, 1⟩) = some .decentraleArchiefdienst ∧ naar none (Datum.nr ⟨2027, 1, 1⟩) = none ∧
      naar (some (Datum.nr ⟨2010, 5, 1⟩)) (Datum.nr ⟨2025, 12, 30⟩) = none := by decide +kernel

/-- Art. 1:17a en 1:17b: onder wie een register berust. -/
@[artikel "1:17a" 1, artikel "1:17b"]
inductive Registerbewaarder where
  | ambtenaar
  /-- De archivaris van de decentrale archiefdienst; tot en met 2026 de beheerder van de archiefbewaarplaats. -/
  | archiefbeheerder
  deriving DecidableEq, Repr

/-- Wat er met een register moet gebeuren. -/
@[artikel "1:16a" 1, artikel "1:17b"]
inductive Registertaak where
  | aktenOpnemen
  | bewaren
  | latereVermeldingen
  | afschriftenEnUittreksels
  deriving DecidableEq, Repr

/-- Art. 1:17a lid 1: `overgebracht` is de dag waarop het register naar de archiefdienst (tot 2027: de archiefbewaarplaats) ging. -/
@[artikel "1:17a" 1, artikel "1:17b"]
def art1_17b_bewaarder (overgebracht : Option Dag) (op : Dag) : Registerbewaarder := if overgebracht.any (decide <| · ≤ op) then .archiefbeheerder else .ambtenaar

/-- Art. 1:17b: de archivaris is belast met het bewaren, met latere vermeldingen en met afschriften en uittreksels. Nieuwe akten opnemen doet alleen de ambtenaar (art. 1:16a lid 1). -/
@[artikel "1:16a" 1, artikel "1:17b"]
def Registerbewaarder.belast : Registerbewaarder → Registertaak → Bool
  | .archiefbeheerder, .aktenOpnemen => false
  | _, _ => true

/-- **Voor een afschrift van een akte in het archief ga je naar de archivaris; die schrijft er ook nieuwe vermeldingen bij**, maar neemt geen akten op. Tot de dag van de overbrenging
doet de ambtenaar alles. -/
theorem art1_17b_archief (d op : Dag) (t : Registertaak) :
    ((art1_17b_bewaarder (some d) op).belast t = false ↔ d ≤ op ∧ t = .aktenOpnemen) ∧ (d ≤ op → art1_17b_bewaarder (some d) op = .archiefbeheerder) ∧
      (op < d → art1_17b_bewaarder (some d) op = .ambtenaar) ∧ art1_17b_bewaarder none op = .ambtenaar := by
  by_cases h : d ≤ op <;> cases t <;> simp [art1_17b_bewaarder, Registerbewaarder.belast, h] <;> omega

/-- Art. 1:17b: wie bij een overgebracht register in persoon de taken heeft. Tot en met 2026 was dat "de beheerder van een archiefbewaarplaats": de gemeentearchivaris, of zonder
archivaris de secretaris. Sinds 2027 noemt het artikel alleen "de archivaris". `none`: het register is niet overgebracht, of er is niemand.
Ook een register dat vóór 2027 is overgebracht, telt als bewaard door de decentrale archiefdienst (art. 12.4 lid 2 Archiefwet 2026). -/
@[artikel "1:17b"]
def art1_17b_persoon (overgebracht archivarisSinds : Option Dag) (op : Dag) : Option Archiefwet2026.Beheerder :=
  if art1_17b_bewaarder overgebracht op = .archiefbeheerder then Archiefwet2026.art6_2_beheerder archivarisSinds op else none

/-- **Heeft een gemeente geen archivaris, dan heeft in 2027 en 2028 niemand de taken van art. 1:17b voor haar overgebrachte registers, zonder dat zij in gebreke is**: de ambtenaar heeft het
register niet meer, en de secretaris mag niet meer invallen. De Archiefwet 2026 geeft zo'n gemeente tot en met 31 december 2028 om een archivaris aan te wijzen (art. 12.6 lid 2). -/
theorem art1_17b_zonderArchivaris (d : Dag) (h : d ≤ Datum.nr ⟨2026, 12, 31⟩) (op : Dag) (h1 : Archiefwet2026.inwerking ≤ op) (h2 : op < Archiefwet2026.art12_6_teLaatVanaf) :
    art1_17b_persoon (some d) none (Datum.nr ⟨2026, 12, 31⟩) = some .secretaris ∧ art1_17b_persoon (some d) none op = none ∧
      art1_17b_bewaarder (some d) op ≠ .ambtenaar ∧ Archiefwet2026.art12_6_inGebreke none op = false := by
  have h0 : Datum.nr ⟨2026, 12, 31⟩ < Archiefwet2026.inwerking := by decide +kernel
  have hd : d ≤ op := Nat.le_trans h (Nat.le_trans (Nat.le_of_lt h0) h1)
  simp [art1_17b_persoon, art1_17b_bewaarder, Archiefwet2026.art6_2_beheerder, Archiefwet2026.art12_6_inGebreke, h, h0, hd, Nat.not_lt.mpr h1, Nat.not_le.mpr h2]

vereist AlgemeneWetGelijkeBehandeling art "1" voor StandAmbtenaar.aanwijsbaar omdat "art. 1:16 lid 2: het onderscheid"

/-! ## Akten en partijen (art. 1:18–1:18d) -/

/-- Art. 1:18 lid 1: in de akte staat alleen wat bij of krachtens de wet moet worden verklaard of opgenomen. -/
@[artikel "1:18" 1]
def art1_18_lid1_inhoud (voorgeschreven opgenomen : List String) : Bool := opgenomen.all voorgeschreven.contains

/-- **Eén gegeven te veel, en de akte bevat iets wat er niet in mag.** Lid 1 zegt niet dat alles wat moet, er ook in staat. -/
theorem art1_18_lid1_teVeel (v o : List String) (x : String) (h : x ∉ v) : art1_18_lid1_inhoud v (x :: o) = false ∧ art1_18_lid1_inhoud v [] = true := by
  simp [art1_18_lid1_inhoud, h]

/-- Art. 1:18a lid 3: een volmacht om een verklaring af te leggen. -/
@[artikel "1:18a" 3]
structure Standvolmacht where
  /-- Wie de verklaring aflegt (een nummer voor een persoon). -/
  gevolmachtigde : Nat
  bijAuthentiekeAkte : Bool
  /-- "Daartoe": de volmacht is voor deze verklaring gegeven. -/
  daartoe : Bool := true
  deriving DecidableEq, Repr

/-- Lid 3: "een daartoe bij authentieke akte gevolmachtigde". -/
@[artikel "1:18a" 3]
def Standvolmacht.geldig (v : Standvolmacht) : Bool := v.bijAuthentiekeAkte && v.daartoe

/-- Hoe iemand aan de akte deelneemt: door een aangifte te doen of een verklaring af te leggen, zelf of door een ander. -/
@[artikel "1:18a" 1, artikel "1:18a" 3]
inductive Verklaringswijze where
  | zelf
  | door (v : Standvolmacht)
  /-- Hij verklaart niets, zoals wie de akte alleen opmaakt. -/
  | niet
  deriving DecidableEq, Repr

/-- Iemand die bij een akte voorkomt. -/
@[artikel "1:18a" 1, artikel "1:18a" 2]
structure Aktepartij where
  wie : Nat
  verklaart : Verklaringswijze
  /-- De verklaring brengt rechtsgevolg teweeg voor hemzelf, voor medepartijen of voor allebei (lid 2). -/
  brengtRechtsgevolgTeweeg : Bool
  deriving DecidableEq, Repr

/-- Lid 1 en 4: is hij partij? Ook wie zich geldig laat vertegenwoordigen. -/
@[artikel "1:18a" 1, artikel "1:18a" 4]
def Aktepartij.isPartij (p : Aktepartij) : Bool :=
  match p.verklaart with
  | .zelf => true
  | .door v => v.geldig
  | .niet => false

@[artikel "1:18a" 2]
def Aktepartij.belanghebbend (p : Aktepartij) : Bool := p.isPartij && p.brengtRechtsgevolgTeweeg

/-- Lid 4: legt een gevolmachtigde de verklaring af, dan is hij "zowel als de door hem vertegenwoordigde persoon" partij. -/
@[artikel "1:18a" 1, artikel "1:18a" 4]
def Aktepartij.partijen (p : Aktepartij) : List Nat :=
  match p.verklaart with
  | .zelf => [p.wie]
  | .door v => if v.geldig then [p.wie, v.gevolmachtigde] else []
  | .niet => []

/-- **Wie iets verklaart, is zelf een van de partijen; wie niets verklaart, is geen partij**, ook niet als de akte over hem gaat. Een gevolmachtigde maakt hem alleen partij met een geldige volmacht. -/
theorem art1_18a_zelfPartij (p : Aktepartij) :
    (p.isPartij = true ↔ p.wie ∈ p.partijen) ∧ { p with verklaart := .zelf }.isPartij = true ∧ { p with verklaart := .niet }.partijen = [] := by
  refine ⟨?_, rfl, rfl⟩
  cases h : p.verklaart with
  | zelf => simp [Aktepartij.isPartij, Aktepartij.partijen, h]
  | niet => simp [Aktepartij.isPartij, Aktepartij.partijen, h]
  | door v => cases g : v.geldig <;> simp [Aktepartij.isPartij, Aktepartij.partijen, h, g]

/-- Lid 3: alleen een belanghebbende partij mag iemand sturen, en alleen met een authentieke volmacht. -/
@[artikel "1:18a" 3]
def Aktepartij.volmachtInOrde (p : Aktepartij) : Bool :=
  match p.verklaart with
  | .door _ => p.belanghebbend
  | _ => true

/-- **Wie een ander met een authentieke volmacht laat verklaren, is zelf partij, en die ander ook** (lid 3 en 4), al zegt hij zelf niets. -/
theorem art1_18a_lid4_allebei (a b : Nat) :
    let p : Aktepartij := { wie := a, verklaart := .door { gevolmachtigde := b, bijAuthentiekeAkte := true }, brengtRechtsgevolgTeweeg := true }
    p.partijen = [a, b] ∧ p.belanghebbend = true ∧ p.volmachtInOrde = true ∧ { p with brengtRechtsgevolgTeweeg := false }.volmachtInOrde = false := by
  simp [Aktepartij.partijen, Aktepartij.belanghebbend, Aktepartij.isPartij, Aktepartij.volmachtInOrde, Standvolmacht.geldig]

/-- Art. 1:18 lid 2: hoe de ambtenaar de opgegeven gegevens heeft nagekeken. -/
@[artikel "1:18" 2]
structure Standverificatie where
  basisregistratieGeraadpleegd : Bool
  /-- "Zonodig": andere registers of bevoegde autoriteiten zijn nodig. -/
  andereBronNodig : Bool := false
  andereBronGeraadpleegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:18 lid 2: de basisregistratie personen altijd, andere bronnen als dat nodig is. -/
@[artikel "1:18" 2]
def Standverificatie.gedaan (v : Standverificatie) : Bool := v.basisregistratieGeraadpleegd && (!v.andereBronNodig || v.andereBronGeraadpleegd)

/-- Art. 1:18 lid 2: wat de ambtenaar voor het raadplegen van een register of autoriteit betaalt bij dit tarief: voor de verificatie niets, "zonder daarvoor leges verschuldigd te zijn". Over ander
gebruik zegt het lid niets; dan geldt het tarief. -/
@[artikel "1:18" 2]
def art1_18_lid2_leges (voorVerificatie : Bool) (tarief : Nat) : Nat := if voorVerificatie then 0 else tarief

/-- **Gegevens nakijken voor een akte kost de ambtenaar nooit leges**, hoe hoog het tarief ook is; de vrijstelling geldt alleen daarvoor. -/
theorem art1_18_lid2_gratis (v : Bool) (t : Nat) (h : 0 < t) : art1_18_lid2_leges v t = 0 ↔ v = true := by
  cases v <;> simp [art1_18_lid2_leges] <;> omega

/-- Hoe het staat met een stuk dat de ambtenaar op grond van art. 1:18 lid 3 heeft gevraagd. -/
@[artikel "1:18" 3, artikel "1:18c" 1]
inductive Bescheidstatus where
  | overgelegd (genoegzaam : Bool)
  | nietOvergelegd
  deriving DecidableEq, Repr

/-- Waarom een akte niet wordt opgemaakt. -/
@[artikel "1:18c" 1, artikel "1:18c" 2, artikel "1:18a" 3, artikel "1:18a" 5]
inductive Akteweigering where
  /-- Art. 1:18c lid 1: een partij blijft "in gebreke" een gevraagd stuk over te leggen. -/
  | nietOvergelegd
  /-- Art. 1:18c lid 1: de ambtenaar acht een overgelegd stuk ongenoegzaam. -/
  | ongenoegzaam
  /-- Art. 1:18c lid 2. -/
  | openbareOrde
  /-- Art. 1:18a lid 5: de ambtenaar is zelf partij. -/
  | eigenZaak
  /-- Art. 1:18a lid 3: iemand verklaart voor een ander zonder dat het lid dat toelaat. -/
  | volmacht
  deriving DecidableEq, Repr

/-- Art. 1:18 lid 3, 1:18a lid 3 en 5 en 1:18c lid 1 en 2: alle redenen om de akte niet op te maken. `gevraagd`: alleen de stukken die de ambtenaar noodzakelijk acht en heeft gevraagd; heeft hij
niets gevraagd, dan is de lijst leeg. Een volmacht die hij heeft gevraagd en ongenoegzaam acht, zoals een onderhandse, hoort ook in `gevraagd`, als `.overgelegd false`. -/
@[artikel "1:18" 3, artikel "1:18a" 3, artikel "1:18a" 5, artikel "1:18c" 1, artikel "1:18c" 2]
def art1_18c_weigeringen (ambtenaar : Nat) (partijen : List Aktepartij) (gevraagd : List Bescheidstatus) (strijdMetOpenbareOrde : Bool) : List Akteweigering :=
  (if partijen.any (·.partijen.contains ambtenaar) then [.eigenZaak] else []) ++ (if partijen.all (·.volmachtInOrde) then [] else [.volmacht]) ++
    (if gevraagd.contains .nietOvergelegd then [.nietOvergelegd] else []) ++ (if gevraagd.contains (.overgelegd false) then [.ongenoegzaam] else []) ++
    (if strijdMetOpenbareOrde then [.openbareOrde] else [])

/-- Art. 1:18 lid 2: "Alvorens tot het opmaken van een akte over te gaan" kijkt de ambtenaar de gegevens na; daarna maakt hij de akte op als er geen reden tot weigering is. -/
@[artikel "1:18" 2]
def art1_18_magOpmaken (v : Standverificatie) (weigeringen : List Akteweigering) : Bool := v.gedaan && weigeringen.isEmpty

/-- **Zonder blik in de basisregistratie personen geen akte**, ook als alles verder klopt. Andere registers hoeven alleen als dat nodig is. -/
theorem art1_18_lid2_eerstNakijken (v : Standverificatie) :
    art1_18_magOpmaken { v with basisregistratieGeraadpleegd := false } [] = false ∧ art1_18_magOpmaken ⟨true, false, false⟩ [] = true ∧
      art1_18_magOpmaken ⟨true, true, false⟩ [] = false := by
  simp [art1_18_magOpmaken, Standverificatie.gedaan]

/-- **Een onderhandse volmacht is niet genoeg.** -/
theorem art1_18a_lid3_onderhands (amb a b : Nat) (r d s : Bool) (ps : List Aktepartij) (g : List Bescheidstatus) :
    .volmacht ∈ art1_18c_weigeringen amb ({ wie := a, verklaart := .door ⟨b, false, d⟩, brengtRechtsgevolgTeweeg := r } :: ps) g s := by
  simp [art1_18c_weigeringen, Aktepartij.volmachtInOrde, Aktepartij.belanghebbend, Aktepartij.isPartij, Standvolmacht.geldig]

/-- **De ambtenaar maakt geen akte op waarin hij zelf partij is, ook niet als gevolmachtigde van een ander** (art. 1:18a lid 4 en 5). -/
theorem art1_18a_lid5_eigenZaak (amb a : Nat) (r s : Bool) (ps : List Aktepartij) (g : List Bescheidstatus) :
    .eigenZaak ∈ art1_18c_weigeringen amb ({ wie := amb, verklaart := .zelf, brengtRechtsgevolgTeweeg := r } :: ps) g s ∧
      .eigenZaak ∈ art1_18c_weigeringen amb ({ wie := a, verklaart := .door ⟨amb, true, true⟩, brengtRechtsgevolgTeweeg := r } :: ps) g s ∧
      art1_18c_weigeringen amb [{ wie := amb, verklaart := .niet, brengtRechtsgevolgTeweeg := r }] [] false = [] := by
  simp [art1_18c_weigeringen, Aktepartij.partijen, Standvolmacht.geldig, Aktepartij.volmachtInOrde]

/-- Art. 1:18c lid 3: hoort bij deze reden een mededeling? Alleen bij "een weigering als bedoeld in het eerste of het tweede lid". **Voor de ambtenaar die zelf partij is schrijft de wet geen
mededeling voor.** Een gebrek in de volmacht alleen vraagt er ook geen; was de volmacht een gevraagd stuk, dan is er daarnaast `.ongenoegzaam` of `.nietOvergelegd`, en die wel. -/
@[artikel "1:18c" 3]
def Akteweigering.mededelingNodig : Akteweigering → Bool
  | .eigenZaak | .volmacht => false
  | _ => true

/-- Wie de mededeling krijgt. -/
@[artikel "1:18c" 3]
inductive Mededelingsontvanger where
  | partijen
  | belanghebbendePartijen
  /-- De Immigratie- en Naturalisatiedienst, in afschrift. -/
  | immigratiedienst
  deriving DecidableEq, Repr

/-- Art. 1:18c lid 3: de mededeling van een weigering. -/
@[artikel "1:18c" 3]
structure Weigeringsmededeling where
  schriftelijk : Bool
  redenen : List Akteweigering
  /-- Zij vermeldt de voorziening van afdeling 12: het verzoek aan de rechtbank (art. 1:27). -/
  noemtVoorziening : Bool
  aan : List Mededelingsontvanger
  deriving DecidableEq, Repr

/-- Art. 1:18c lid 3: voldoet de mededeling? Zij is schriftelijk, noemt elke reden uit lid 1 en 2, wijst de weg naar de rechter en gaat naar de partijen, de belanghebbende partijen en in
afschrift naar de Immigratie- en Naturalisatiedienst. -/
@[artikel "1:18c" 3]
def Weigeringsmededeling.voldoet (m : Weigeringsmededeling) (weigeringen : List Akteweigering) : Bool :=
  let redenen := weigeringen.filter (·.mededelingNodig)
  redenen.isEmpty || (m.schriftelijk && redenen.all m.redenen.contains && m.noemtVoorziening &&
    [Mededelingsontvanger.partijen, .belanghebbendePartijen, .immigratiedienst].all m.aan.contains)

/-- **Weigert de ambtenaar om twee redenen, dan noemt hij ze allebei**, en de Immigratie- en Naturalisatiedienst krijgt altijd een afschrift. Heeft hij niets gevraagd, dan kan er ook niets
ontbreken. -/
theorem art1_18c_lid3_alleRedenen :
    let w := art1_18c_weigeringen 0 [] [.overgelegd true, .nietOvergelegd, .overgelegd false] true
    let m : Weigeringsmededeling := ⟨true, w, true, [.partijen, .belanghebbendePartijen, .immigratiedienst]⟩
    w = [.nietOvergelegd, .ongenoegzaam, .openbareOrde] ∧ m.voldoet w = true ∧ { m with redenen := [.openbareOrde] }.voldoet w = false ∧
      { m with aan := [.partijen, .belanghebbendePartijen] }.voldoet w = false ∧ { m with noemtVoorziening := false }.voldoet w = false ∧
      art1_18c_weigeringen 0 [] [] false = [] ∧ { m with schriftelijk := false }.voldoet [.eigenZaak] = true := by decide

/-- **Heeft de ambtenaar de volmacht gevraagd en is zij onderhands, dan krijgt wie zo wil verklaren een mededeling**: de volmacht is dan ook een ongenoegzaam stuk (art. 1:18c lid 1 en 3). -/
theorem art1_18c_onderhandseVolmacht (amb a b : Nat) (r d : Bool) (m : Weigeringsmededeling) (h : m.schriftelijk = false) :
    let w := art1_18c_weigeringen amb [{ wie := a, verklaart := .door ⟨b, false, d⟩, brengtRechtsgevolgTeweeg := r }]
    w [.overgelegd false] false = [.volmacht, .ongenoegzaam] ∧ m.voldoet (w [.overgelegd false] false) = false ∧ m.voldoet (w [] false) = true := by
  simp [art1_18c_weigeringen, Aktepartij.partijen, Aktepartij.volmachtInOrde, Aktepartij.belanghebbend, Aktepartij.isPartij, Standvolmacht.geldig, Weigeringsmededeling.voldoet,
    Akteweigering.mededelingNodig, h]

/-- Art. 1:18b lid 1: de eisen aan het systeem voor elektronische aangifte en akten. -/
@[artikel "1:18b" 1]
structure ElektronischSysteem where
  identiteitVastTeStellen : Bool
  vertrouwelijk : Bool
  /-- Onder c, over "elektronische akten als bedoeld in artikel 18, vierde lid". Dat lid geldt nog niet. -/
  opslagToegankelijkEnOngewijzigd : Bool
  volledigEnBeveiligd : Bool
  deriving DecidableEq, Repr

@[artikel "1:18b" 1]
def ElektronischSysteem.voldoet (s : ElektronischSysteem) : Bool :=
  s.identiteitVastTeStellen && s.vertrouwelijk && s.opslagToegankelijkEnOngewijzigd && s.volledigEnBeveiligd

/-- **Het systeem moet alle vier de waarborgen geven.** -/
theorem art1_18b_alleVier (s : ElektronischSysteem) : s.voldoet = true ↔ s = ⟨true, true, true, true⟩ := by
  obtain ⟨a, b, c, d⟩ := s; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Hoe een akte in het register eraan toe is. -/
@[artikel "1:18d" 3]
inductive Aktetoestand (A : Type) where
  | gaaf (akte : A)
  | verminkt (akte : A)
  | verloren
  deriving DecidableEq, Repr

/-- Lid 3: is vervanging nodig? -/
@[artikel "1:18d" 3]
def Aktetoestand.vervangenNodig {A : Type} : Aktetoestand A → Bool
  | .gaaf _ => false
  | _ => true

/-- Art. 1:18d lid 1: van alle akten in de registers is er een dubbel of afschrift. -/
@[artikel "1:18d" 1]
def art1_18d_lid1_alles {A : Type} [DecidableEq A] (akten dubbelen : List A) : Bool := akten.all dubbelen.contains

/-- Art. 1:18d lid 3: de akte die geldt. Een afschrift van het dubbel treedt "in de plaats van de verloren gegane of verminkte" akte. `bewaarplaatsAangewezen`: het is gemaakt door een Centrale
Bewaarplaats die de minister heeft aangewezen. Is er geen dubbel, dan blijft er van een verminkte akte alleen over wat er nog is. -/
@[artikel "1:18d" 3]
def art1_18d_vervangen {A : Type} (akte : Aktetoestand A) (dubbel : Option A) (bewaarplaatsAangewezen : Bool := true) : Option A :=
  let afschrift := if bewaarplaatsAangewezen then dubbel else none
  match akte with
  | .gaaf a => some a
  | .verminkt a => afschrift <|> some a
  | .verloren => afschrift

/-- **Een verminkte akte maakt plaats voor het gave dubbel, een gave akte niet**, en alleen een aangewezen bewaarplaats kan vervangen. -/
theorem art1_18d_verminkt {A : Type} (a d : A) :
    art1_18d_vervangen (.verminkt a) (some d) = some d ∧ art1_18d_vervangen .verloren (some d) = some d ∧ art1_18d_vervangen (.gaaf a) (some d) = some a ∧
      art1_18d_vervangen .verloren (some d) false = none := ⟨rfl, rfl, rfl, rfl⟩

/-- **Omdat er van elke akte een dubbel is, gaat er nooit een akte echt verloren** (lid 1 en 3). -/
theorem art1_18d_nooitWeg {A : Type} [DecidableEq A] (akten dubbelen : List A) (h : art1_18d_lid1_alles akten dubbelen = true) (a : A) (ha : a ∈ akten) :
    art1_18d_vervangen .verloren (dubbelen.find? (· == a)) = some a := by
  have hd : a ∈ dubbelen := by simpa using List.all_eq_true.mp h a ha
  have : dubbelen.find? (· == a) = some a := by
    cases hf : dubbelen.find? (· == a) with
    | none => simp at hf; exact absurd rfl (hf a hd)
    | some x => have := List.find?_some hf; simp at this; rw [this]
  simp [art1_18d_vervangen, this]

/-- Een akte in het register, met wat er voor haar vervanging is. -/
@[artikel "1:18d" 3, artikel "1:18d" 4]
structure Registerexemplaar (A : Type) where
  nummer : String
  toestand : Aktetoestand A
  dubbel : Option A
  deriving DecidableEq, Repr

/-- Art. 1:18d lid 4: de lijst in de Staatscourant noemt "de akten die vervangen worden", hier met hun nummer. Zonder dubbel of aangewezen bewaarplaats wordt er niets vervangen (lid 3). -/
@[artikel "1:18d" 4]
def art1_18d_lid4_lijst {A : Type} (akten : List (Registerexemplaar A)) (bewaarplaatsAangewezen : Bool := true) : List String :=
  (akten.filter fun e => e.toestand.vervangenNodig && e.dubbel.isSome && bewaarplaatsAangewezen).map (·.nummer)

/-- **In de Staatscourant staat elke verloren of verminkte akte waarvoor een dubbel in de plaats komt, en geen andere**: geen gave, en geen waarvan het dubbel ook weg is. -/
theorem art1_18d_lid4_volledig {A : Type} (akten : List (Registerexemplaar A)) (n : String) :
    (n ∈ art1_18d_lid4_lijst akten ↔ ∃ e ∈ akten, e.nummer = n ∧ (∀ a, e.toestand ≠ .gaaf a) ∧ ∃ d, e.dubbel = some d ∧ art1_18d_vervangen e.toestand e.dubbel = some d) ∧
      art1_18d_lid4_lijst akten false = [] := by
  refine ⟨?_, by simp [art1_18d_lid4_lijst]⟩
  simp only [art1_18d_lid4_lijst, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨⟨m, t, d⟩, ⟨h, v⟩, rfl⟩
    cases t <;> cases d <;> simp_all [Aktetoestand.vervangenNodig, art1_18d_vervangen] <;> exact ⟨_, h, rfl, by simp, _, rfl, rfl⟩
  · rintro ⟨⟨m, t, d⟩, h, rfl, v, d', hd, _⟩
    exact ⟨_, ⟨h, by cases t <;> simp_all [Aktetoestand.vervangenNodig]⟩, rfl⟩

/-- Wat de minister bij het vervangen doet. -/
@[artikel "1:18d" 3, artikel "1:18d" 6]
inductive Vervangingsbevoegdheid where
  /-- Lid 3: een of meer Centrale Bewaarplaatsen aanwijzen. -/
  | bewaarplaatsenAanwijzen
  /-- Lid 6: nadere regels over de wijze van vervangen. -/
  | nadereRegels
  deriving DecidableEq, Repr

@[artikel "1:18d" 3, artikel "1:18d" 6]
def Vervangingsbevoegdheid.wijze : Vervangingsbevoegdheid → Delegatiewijze
  | .bewaarplaatsenAanwijzen => .wordtGeregeld
  | .nadereRegels => .kan

/-- **De minister moet een bewaarplaats aanwijzen, anders kan niets worden vervangen; nadere regels zijn niet nodig.** -/
theorem art1_18d_minister {A : Type} (d : Option A) : Vervangingsbevoegdheid.bewaarplaatsenAanwijzen.wijze = .wordtGeregeld ∧
    Vervangingsbevoegdheid.nadereRegels.wijze = .kan ∧ art1_18d_vervangen .verloren d false = none := ⟨rfl, rfl, rfl⟩

/-- Art. 1:18d lid 5: wie de vervanging betaalt. -/
@[artikel "1:18d" 5]
inductive Vervangingskosten where
  | staat
  | gemeente
  deriving DecidableEq, Repr

@[artikel "1:18d" 5]
def art1_18d_lid5_kosten (bewaardDoorGemeente : Bool) : Vervangingskosten := if bewaardDoorGemeente then .gemeente else .staat

/-- **De Staat betaalt, tenzij een gemeente de akte bewaart**; dan betaalt zij. -/
theorem art1_18d_lid5_wie (g : Bool) : art1_18d_lid5_kosten g = .staat ↔ g = false := by cases g <;> decide

/-! ## Bewijskracht (art. 1:22 en 1:22a) -/

/-- Op welke grond de akte van overlijden is opgemaakt. -/
@[artikel "1:22" 2]
inductive Overlijdensakte where
  | gewoon
  /-- Krachtens art. 1:19f lid 2: een lijk is gevonden, en de plaats of de dag van overlijden is niet nauwkeurig genoeg vast te stellen. -/
  | gevondenLijk
  deriving DecidableEq, Repr

/-- Wat een akte van de burgerlijke stand meldt. -/
@[artikel "1:22" 1, artikel "1:22" 2]
inductive Aktefeit where
  /-- Dag en uur van de geboorte, de moeder en het geslacht van het kind. -/
  | geboorteUitMoeder
  /-- Dat het kind op de vermelde plaats is geboren. `onbekend`: de akte vermeldt dat de plaats van de geboorte niet bekend is. -/
  | geboorteplaats (onbekend : Bool)
  /-- Dat het kind op de vermelde plaats is aangetroffen. -/
  | aantreffen (geboorteplaatsOnbekend : Bool)
  /-- Dat de genoemde persoon op de vermelde plaats, dag en uur is overleden. -/
  | overlijden (akte : Overlijdensakte)
  /-- Dat zijn lijk op de vermelde plaats, dag en uur is gevonden. -/
  | vindenLijk (akte : Overlijdensakte)
  /-- Al het andere, zoals wie de vader is. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 1:22: bewijst de akte dit feit tegenover iedereen? Vermeldt de akte dat de geboorteplaats niet bekend is, dan bewijst zij de plaats waar het kind is aangetroffen (lid 1, tweede zin). Een akte krachtens art. 1:19f lid 2 bewijst het vinden van het lijk, niet het overlijden op die plaats, dag en uur. Voor de rest geldt de
gewone kracht van een authentieke akte (lid 3; het bewijsrecht staat in het Wetboek van Burgerlijke Rechtsvordering). -/
@[artikel "1:22" 1, artikel "1:22" 2, artikel "1:22" 3]
def Aktefeit.bewijstTegenIedereen : Aktefeit → Bool
  | .geboorteUitMoeder => true
  | .geboorteplaats onbekend => !onbekend
  | .aantreffen onbekend => onbekend
  | .overlijden a => a == .gewoon
  | .vindenLijk a => a == .gevondenLijk
  | .overig => false

/-- **De geboorteakte bewijst tegenover iedereen wie de moeder is, niet wie de vader is.** -/
theorem art1_22_moederNietVader : Aktefeit.geboorteUitMoeder.bewijstTegenIedereen = true ∧ Aktefeit.overig.bewijstTegenIedereen = false := ⟨rfl, rfl⟩

/-- Art. 1:22: hoeveel bewijst de akte? Voor "het overige" zoveel als elke authentieke akte (lid 3, met art. 157 Rv): dwingend voor wat de ambtenaar
zelf waarnam, tegenover derden niet voor wat een ander hem vertelde. -/
@[artikel "1:22" 1, artikel "1:22" 2, artikel "1:22" 3]
def Aktefeit.kracht (f : Aktefeit) (deel : WetboekVanBurgerlijkeRechtsvordering.Aktedeel) (t : WetboekVanBurgerlijkeRechtsvordering.Tegenover) :
    WetboekVanBurgerlijkeRechtsvordering.Bewijskracht :=
  if f.bewijstTegenIedereen then .dwingend else WetboekVanBurgerlijkeRechtsvordering.Aktesoort.authentiek.kracht deel t

/-- **Is alleen het lijk gevonden, dan bewijst de akte tegenover een derde het vinden, niet dat iemand daar en toen is gestorven** (lid 2). Bij een gewone akte is het andersom. -/
theorem art1_22_lid2_gevondenLijk (vrij : Bool) :
    (Aktefeit.overlijden .gevondenLijk).kracht (.partijverklaring vrij) .derde = .vrij ∧ (Aktefeit.vindenLijk .gevondenLijk).kracht (.partijverklaring vrij) .derde = .dwingend ∧
      (Aktefeit.overlijden .gewoon).kracht (.partijverklaring vrij) .derde = .dwingend ∧ (Aktefeit.vindenLijk .gewoon).kracht (.partijverklaring vrij) .derde = .vrij := by
  cases vrij <;> decide

/-- **De akte van een vondeling bewijst tegenover iedereen waar hij is aangetroffen, niet dat hij daar is geboren** (lid 1, tweede zin). Is de geboorteplaats bekend, dan is het andersom. -/
theorem art1_22_lid1_vondeling (vrij : Bool) :
    (Aktefeit.geboorteplaats true).kracht (.partijverklaring vrij) .derde = .vrij ∧ (Aktefeit.aantreffen true).kracht (.partijverklaring vrij) .derde = .dwingend ∧
      (Aktefeit.geboorteplaats false).kracht (.partijverklaring vrij) .derde = .dwingend ∧ (Aktefeit.aantreffen false).kracht (.partijverklaring vrij) .derde = .vrij := by
  cases vrij <;> decide

/-- **Wie de moeder is, staat vast ook al heeft de ambtenaar de geboorte niet gezien.** Andere verklaringen in de akte binden een derde niet. -/
theorem art1_22_verklaringTegenDerde (vrij : Bool) : Aktefeit.geboorteUitMoeder.kracht (.partijverklaring vrij) .derde = .dwingend ∧
    Aktefeit.overig.kracht (.partijverklaring vrij) .derde = .vrij := ⟨rfl, by cases vrij <;> rfl⟩

/-- Art. 1:22a: een bevoegd afgegeven afschrift bewijst evenveel als het origineel, tot blijkt dat het afwijkt. -/
@[artikel "1:22a"]
def art1_22a_alsOrigineel (wettigeVorm bevoegdeBewaarder afwijkingBewezen : Bool) : Bool := wettigeVorm && bevoegdeBewaarder && !afwijkingBewezen

/-- **Wie een afschrift niet vertrouwt, moet bewijzen dat het afwijkt**; dan verliest het zijn kracht. Van een onbevoegde heeft het die nooit. -/
theorem art1_22a_afwijking (v b a : Bool) : art1_22a_alsOrigineel true true a = !a ∧ art1_22a_alsOrigineel v false a = false ∧ art1_22a_alsOrigineel false b a = false := by
  simp [art1_22a_alsOrigineel]

/-! ## Openbaarheid (art. 1:23–1:23c) -/

/-- Wie de akte zelf wil zien. -/
@[artikel "1:23a"]
inductive Inzager where
  | bewaarder
  | openbaarMinisterie
  | rechter
  | burger
  deriving DecidableEq, Repr

/-- Art. 1:23a, eerste zin: "slechts de bewaarders en het openbaar ministerie" nemen inzage. -/
@[artikel "1:23a"]
def Inzager.magInzien : Inzager → Bool
  | .bewaarder | .openbaarMinisterie => true
  | _ => false

/-- Art. 1:23a, tweede zin: de rechter en het openbaar ministerie kunnen "overlegging van akten bevelen". -/
@[artikel "1:23a"]
def Inzager.magOverleggingBevelen : Inzager → Bool
  | .rechter | .openbaarMinisterie => true
  | _ => false

/-- **De rechter komt niet kijken maar laat de akte brengen; de bewaarder kijkt maar beveelt niets.** Alleen het openbaar ministerie kan allebei. -/
theorem art1_23a_verschil (i : Inzager) : (i.magInzien = true ∧ i.magOverleggingBevelen = true ↔ i = .openbaarMinisterie) ∧
    Inzager.rechter.magInzien = false ∧ Inzager.bewaarder.magOverleggingBevelen = false := by cases i <;> decide

/-- Uit welke akte iemand aan de balie een stuk vraagt (art. 1:23b lid 1 en 2). -/
@[artikel "1:23b" 1, artikel "1:23b" 2]
inductive Registerakte where
  | geboorte
  | huwelijk
  | partnerschap
  /-- Van een huwelijk in een partnerschap of andersom. -/
  | omzetting
  | overlijden
  /-- Akten van erkenning of van ontkenning van het vaderschap of moederschap door de moeder. -/
  | erkenningOfOntkenning
  | andere
  deriving DecidableEq, Repr

/-- Lid 1: de akten waaruit ieder een uittreksel kan krijgen. -/
@[artikel "1:23b" 1]
def Registerakte.uittrekselMogelijk : Registerakte → Bool
  | .erkenningOfOntkenning | .andere => false
  | _ => true

/-- Lid 2: een afschrift alleen met een gerechtvaardigd belang, behalve van "andere akten". -/
@[artikel "1:23b" 2]
def Registerakte.belangNodig : Registerakte → Bool
  | .andere => false
  | _ => true

/-- Een gegeven dat volgens de algemene maatregel van bestuur in een uittreksel of afschrift komt (art. 1:23b lid 1 en 2). -/
@[artikel "1:23b" 1, artikel "1:23b" 2]
structure Stukgegeven where
  naam : String
  /-- Uit dit gegeven blijkt de afstamming van een persoon op wie de akte betrekking heeft, zoals uit de naam van de moeder. -/
  toontAfstamming : Bool
  deriving DecidableEq, Repr

/-- Wat iemand aan de balie vraagt (art. 1:23b). -/
@[artikel "1:23b" 1, artikel "1:23b" 2]
inductive Aktestuk where
  /-- Lid 1. -/
  | uittreksel (a : Registerakte)
  /-- Lid 2. -/
  | afschrift (a : Registerakte)
  deriving DecidableEq, Repr

/-- Lid 1 en 2, laatste zin: wat er in het stuk staat: de gegevens van de algemene maatregel van bestuur, in een uittreksel alleen die "waaruit de afstamming (…) niet blijkt". -/
@[artikel "1:23b" 1, artikel "1:23b" 2]
def Aktestuk.inhoud (volgensAmvb : List Stukgegeven) : Aktestuk → List Stukgegeven
  | .uittreksel _ => volgensAmvb.filter (!·.toontAfstamming)
  | .afschrift _ => volgensAmvb

/-- **Een uittreksel verraadt nooit de afstamming, een afschrift wel als de maatregel dat gegeven noemt.** -/
theorem art1_23b_zonderAfstamming (gs : List Stukgegeven) (a : Registerakte) (g : Stukgegeven) :
    (g ∈ (Aktestuk.uittreksel a).inhoud gs ↔ g ∈ gs ∧ g.toontAfstamming = false) ∧ (g ∈ (Aktestuk.afschrift a).inhoud gs ↔ g ∈ gs) := by
  simp [Aktestuk.inhoud]

/-- Lid 1 en 2: berust de akte onder deze ambtenaar? Dat is de ambtenaar van de gemeente van het register (`akteIn`), of na de overbrenging de archivaris van haar archiefdienst (art. 1:17b). Is die
gemeente opgeheven, dan berusten haar registers in de archieven van een andere gemeente (`archiefBij`, art. 1:24 lid 2). Bij het archief moet er iemand zijn die het register onder zich heeft
(`art1_17b_persoon`): zonder archivaris (`archivarisSinds := none`) kan sinds 2027 niemand er een stuk geven. Staat er niets, dan heeft de gemeente al lang een archivaris. -/
@[artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:17b", artikel "1:24" 2]
def art1_23b_berust (balieIn akteIn : String) (balie : Registerbewaarder) (overgebracht : Option Dag) (op : Dag) (archiefBij : Option String := none) (archivarisSinds : Option Dag := some 0) : Bool :=
  balieIn == archiefBij.getD akteIn && art1_17b_bewaarder overgebracht op == balie && (balie == .ambtenaar || (art1_17b_persoon overgebracht archivarisSinds op).isSome)

/-- Waarom het stuk niet wordt afgegeven. -/
@[artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:23b" 3]
inductive Afgiftegrond where
  /-- Lid 1 en 2: de akte berust niet "onder deze ambtenaar". -/
  | berustElders
  /-- Lid 3: het verzoek gaat niet over een bepaalde persoon of bepaalde personen. -/
  | geenBepaaldePersoon
  /-- Lid 2: geen gerechtvaardigd belang aangetoond. -/
  | geenBelang
  /-- Lid 1 geeft geen recht op een uittreksel uit deze akte. -/
  | geenRechtOpUittreksel
  deriving DecidableEq, Repr

/-- Art. 1:23b lid 1–3: de gronden om een stuk te weigeren. `berustHier`: zie `art1_23b_berust`. Een uittreksel uit een akte die lid 1 niet noemt, zoals een erkenning, kan niemand op grond van dit artikel eisen. -/
@[artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:23b" 3]
def Aktestuk.gronden (berustHier bepaaldePersoon gerechtvaardigdBelang : Bool) (s : Aktestuk) : List Afgiftegrond :=
  (if berustHier then [] else [.berustElders]) ++ (if bepaaldePersoon then [] else [.geenBepaaldePersoon]) ++
    match s with
    | .uittreksel a => if a.uittrekselMogelijk then [] else [.geenRechtOpUittreksel]
    | .afschrift a => if a.belangNodig && !gerechtvaardigdBelang then [.geenBelang] else []

/-- Art. 1:23b lid 1–3: heeft de verzoeker recht op het stuk? -/
@[artikel "1:23b" 1, artikel "1:23b" 2, artikel "1:23b" 3]
def Aktestuk.afgeven (berustHier bepaaldePersoon gerechtvaardigdBelang : Bool) (s : Aktestuk) : Bool := (s.gronden berustHier bepaaldePersoon gerechtvaardigdBelang).isEmpty

/-- Art. 1:23b lid 5: weigert de ambtenaar, dan geeft hij de aanvrager "een schriftelijke opgave van de gronden". `none`: het stuk wordt afgegeven. -/
@[artikel "1:23b" 5]
def Aktestuk.opgave (berustHier bepaaldePersoon gerechtvaardigdBelang : Bool) (s : Aktestuk) : Option (List Afgiftegrond) :=
  if s.afgeven berustHier bepaaldePersoon gerechtvaardigdBelang then none else some (s.gronden berustHier bepaaldePersoon gerechtvaardigdBelang)

/-- **Wie niets krijgt, krijgt op papier waarom**, met ten minste één grond. -/
theorem art1_23b_lid5_altijdReden (s : Aktestuk) (o p b : Bool) :
    (s.afgeven o p b = false ↔ (s.opgave o p b).isSome = true) ∧ s.opgave o p b ≠ some [] := by
  cases h : s.afgeven o p b <;> simp_all [Aktestuk.opgave, Aktestuk.afgeven]

/-- **Voor een akte uit Zwolle hoef je niet in Breda te zijn, en voor een akte in het archief niet bij de ambtenaar**, maar bij de archivaris van de archiefdienst (art. 1:17b). Dat geldt ook met een
gerechtvaardigd belang. -/
theorem art1_23b_juisteBalie (s : Aktestuk) (d op : Dag) (h : d ≤ op) (b : Bool) :
    s.afgeven (art1_23b_berust "Breda" "Zwolle" .ambtenaar none op) true b = false ∧ s.afgeven (art1_23b_berust "Zwolle" "Zwolle" .ambtenaar (some d) op) true b = false ∧
      art1_23b_berust "Zwolle" "Zwolle" .archiefbeheerder (some d) op = true ∧ art1_23b_berust "Zwolle" "Zwolle" .ambtenaar none op = true := by
  simp [Aktestuk.afgeven, Aktestuk.gronden, art1_23b_berust, art1_17b_bewaarder, art1_17b_persoon, Archiefwet2026.art6_2_beheerder, h]

/-- **Heeft Zwolle geen archivaris, dan geeft sinds 1 januari 2027 geen enkele balie een afschrift uit een overgebracht register**; op 31 december 2026 deed de secretaris dat nog. -/
theorem art1_23b_zonderArchivaris (s : Aktestuk) (balie : Registerbewaarder) (b p : Bool) : let d := Datum.nr ⟨2020, 1, 1⟩
    s.afgeven (art1_23b_berust "Zwolle" "Zwolle" balie (some d) (Datum.nr ⟨2027, 1, 1⟩) none none) p b = false ∧
      art1_23b_berust "Zwolle" "Zwolle" .archiefbeheerder (some d) (Datum.nr ⟨2026, 12, 31⟩) none none = true := by
  have h1 : art1_23b_berust "Zwolle" "Zwolle" balie (some (Datum.nr ⟨2020, 1, 1⟩)) (Datum.nr ⟨2027, 1, 1⟩) none none = false := by cases balie <;> decide +kernel
  exact ⟨by simp only [h1]; simp [Aktestuk.afgeven, Aktestuk.gronden], by decide +kernel⟩

/-- **Uit een akte van erkenning kan niemand een uittreksel eisen**, wel met een gerechtvaardigd belang een afschrift. Van een andere akte krijgt ieder een afschrift. -/
theorem art1_23b_erkenning (b : Bool) : (Aktestuk.uittreksel .erkenningOfOntkenning).afgeven true true b = false ∧ (Aktestuk.afschrift .erkenningOfOntkenning).afgeven true true b = b ∧
    (Aktestuk.afschrift .andere).afgeven true true b = true ∧ (Aktestuk.afschrift .andere).afgeven true false b = false := by cases b <;> decide

/-- **De akten zijn openbaar "voor zover (…) in deze afdeling geen nadere voorziening is gegeven" (art. 1:23), en die beperkt een burger tot de balie**: geen inzage (art. 1:23a), wel een
uittreksel zonder afstamming, en van een geboorteakte alleen een afschrift met een gerechtvaardigd belang (art. 1:23b). -/
@[artikel "1:23"]
theorem art1_23_burgerViaDeBalie (gs : List Stukgegeven) :
    Inzager.burger.magInzien = false ∧ (Aktestuk.uittreksel .geboorte).afgeven true true false = true ∧ (∀ g ∈ (Aktestuk.uittreksel .geboorte).inhoud gs, g.toontAfstamming = false) ∧
      (Aktestuk.afschrift .geboorte).afgeven true true false = false ∧ (Aktestuk.afschrift .geboorte).afgeven true true true = true :=
  ⟨rfl, rfl, fun g h => ((art1_23b_zonderAfstamming gs .geboorte g).1.mp h).2, rfl, rfl⟩

/-- Art. 1:23c: het dubbel is openbaar zolang het bij de ambtenaar ligt. -/
@[artikel "1:23c"]
def art1_23c_dubbelOpenbaar (bijAmbtenaar : Bool) : Bool := bijAmbtenaar

/-- **Een dubbel dat niet meer bij de ambtenaar ligt, is niet openbaar.** Art. 1:23 noemt de dubbelen ook openbaar, maar alleen voor zover de afdeling niets anders zegt. -/
theorem art1_23c_bewaarplaats : art1_23c_dubbelOpenbaar false = false ∧ art1_23c_dubbelOpenbaar true = true := ⟨rfl, rfl⟩

/-! ## Aanvullen en verbeteren (art. 1:24–1:24b) -/

/-- Wat er in het register staat. -/
@[artikel "1:24" 1]
inductive Registerstuk where
  | akte
  | latereVermelding
  deriving DecidableEq, Repr

/-- Wat er aan een register mankeert. Alles geldt voor een akte en voor een latere vermelding. -/
@[artikel "1:24" 1, artikel "1:24a"]
inductive Registerfout where
  | ontbreekt (w : Registerstuk)
  | tenOnrechte (w : Registerstuk)
  /-- Een akte of latere vermelding "die onvolledig is of een misslag bevat". -/
  | onvolledigOfMisslag
  /-- Kennelijke schrijf- of spelfout of kennelijke misslag. -/
  | kennelijk
  deriving DecidableEq, Repr

/-- Art. 1:24 lid 1 en 1:24a: is de rechtbank nodig? Alleen een kennelijke fout kan de ambtenaar ambtshalve zelf verbeteren. -/
@[artikel "1:24" 1, artikel "1:24a"]
def Registerfout.rechtbankNodig : Registerfout → Bool
  | .kennelijk => false
  | _ => true

/-- Wie de rechtbank vraagt een register te herstellen. -/
@[artikel "1:24" 1]
inductive Registerverzoeker where
  | belanghebbende
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:24 lid 1: de rechtbank kan het herstel gelasten "op verzoek van belanghebbenden of van het openbaar ministerie". -/
@[artikel "1:24" 1]
def Registerverzoeker.kanVerzoeken : Registerverzoeker → Bool
  | .ander => false
  | _ => true

/-- Art. 1:24 lid 1 en 1:24a: kan dit worden hersteld? Door de rechtbank op verzoek, of als het kennelijk is door de ambtenaar zelf (geen verzoek nodig). -/
@[artikel "1:24" 1, artikel "1:24a"]
def Registerfout.kanHersteld (f : Registerfout) (verzoek : Option Registerverzoeker) : Bool := !f.rechtbankNodig || verzoek.any (·.kanVerzoeken)

/-- **Een buitenstaander kan geen akte laten doorhalen, en ambtshalve gebeurt dat ook niet**; een spelfout verbetert de ambtenaar uit zichzelf. -/
theorem art1_24_lid1_wie (w : Registerstuk) :
    (Registerfout.tenOnrechte w).kanHersteld (some .ander) = false ∧ (Registerfout.tenOnrechte w).kanHersteld none = false ∧
      (Registerfout.tenOnrechte w).kanHersteld (some .belanghebbende) = true ∧ (Registerfout.ontbreekt w).kanHersteld (some .openbaarMinisterie) = true ∧
      Registerfout.kennelijk.kanHersteld none = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- In welk register een andere akte of latere vermelding staat, gezien vanuit wie de eerste herstelt. -/
@[artikel "1:24" 1, artikel "1:24a"]
inductive Registerplaats where
  | eigenRegister
  /-- Een andere gemeente binnen het rechtsgebied van dezelfde rechtbank. -/
  | andereGemeenteInRechtsgebied
  | buitenRechtsgebied
  /-- De openbare lichamen Bonaire, Sint Eustatius en Saba. -/
  | caribischNederland
  | buitenland
  deriving DecidableEq, Repr

/-- Over wie die andere akte gaat. -/
@[artikel "1:24" 1, artikel "1:24a"]
inductive Aktebetrekking where
  | dezelfdePersoon
  | afstammeling
  | ander
  deriving DecidableEq, Repr

/-- Een andere akte of latere vermelding waarin dezelfde fout kan staan. -/
@[artikel "1:24" 1, artikel "1:24a"]
structure Akteelders where
  /-- De gemeente of het openbaar lichaam. -/
  waar : String
  plaats : Registerplaats
  betreft : Aktebetrekking
  behoeftVerbetering : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:24 lid 1, tweede en derde zin: bij een verbetering kan de rechtbank "eveneens dezelfde verbetering gelasten" buiten haar rechtsgebied en in Bonaire, Sint Eustatius en Saba, als de akte
"dezelfde persoon of zijn afstammelingen" betreft. Dat geldt niet voor een aanvulling of een doorhaling. -/
@[artikel "1:24" 1]
def Registerfout.ookElders (f : Registerfout) (e : Akteelders) : Bool :=
  (f == .onvolledigOfMisslag || f == .kennelijk) && e.betreft != .ander && (e.plaats == .buitenRechtsgebied || e.plaats == .caribischNederland)

/-- **Eén beschikking verbetert ook de geboorteakte van het kind op Bonaire, maar niet die van een broer, en een doorhaling reikt niet verder dan het eigen rechtsgebied.** -/
theorem art1_24_lid1_elders (w : Registerstuk) :
    let e : Akteelders := { waar := "Bonaire", plaats := .caribischNederland, betreft := .afstammeling }
    Registerfout.onvolledigOfMisslag.ookElders e = true ∧ Registerfout.onvolledigOfMisslag.ookElders { e with plaats := .buitenRechtsgebied } = true ∧
      Registerfout.onvolledigOfMisslag.ookElders { e with betreft := .ander } = false ∧ Registerfout.onvolledigOfMisslag.ookElders { e with plaats := .buitenland } = false ∧
      (Registerfout.tenOnrechte w).ookElders e = false ∧ (Registerfout.ontbreekt w).ookElders e = false := by cases w <;> decide

/-- Art. 1:24a, tweede zin: na een verbetering stelt de ambtenaar de ambtenaar "in een andere gemeente" op de hoogte als daar een akte over dezelfde persoon of diens afstammelingen "eveneens
verbetering behoeft". De openbare lichamen zijn geen gemeenten. -/
@[artikel "1:24a"]
def art1_24a_inlichten (andere : List Akteelders) : List String :=
  (andere.filter fun e => e.behoeftVerbetering && e.betreft != .ander && (e.plaats == .andereGemeenteInRechtsgebied || e.plaats == .buitenRechtsgebied)).map (·.waar)

/-- **Staat dezelfde spelfout in de akte van een kind in een andere gemeente, dan hoort die gemeente het**; klopt de akte daar, dan niet. -/
theorem art1_24a_collega :
    let e : Akteelders := { waar := "Zwolle", plaats := .andereGemeenteInRechtsgebied, betreft := .afstammeling }
    art1_24a_inlichten [e, { e with waar := "Breda", plaats := .buitenRechtsgebied, betreft := .dezelfdePersoon }, { e with waar := "Assen", behoeftVerbetering := false },
      { e with waar := "Ede", betreft := .ander }, { e with waar := "Utrecht", plaats := .eigenRegister }] = ["Zwolle", "Breda"] := by decide

/-- Art. 1:24b: hoe het herstel in het register komt. -/
@[artikel "1:24b" 1, artikel "1:24b" 2]
inductive Herstelwijze where
  | nieuweAkte
  | latereVermelding
  deriving DecidableEq, Repr

/-- Art. 1:24b: een aanvulling "geschiedt door het opmaken van een nieuwe akte" (lid 1), letterlijk ook als een latere vermelding ontbreekt. Een verbetering of doorhaling komt als latere
vermelding bij de akte (lid 2). -/
@[artikel "1:24b" 1, artikel "1:24b" 2]
def Registerfout.herstel : Registerfout → Herstelwijze
  | .ontbreekt _ => .nieuweAkte
  | _ => .latereVermelding

/-- **Naar de letter wordt ook een ontbrekende latere vermelding aangevuld met een nieuwe akte** (lid 1), terwijl de doorhaling van diezelfde vermelding een latere vermelding is (lid 2). -/
theorem art1_24b_lid1_letterlijk (w : Registerstuk) :
    (Registerfout.ontbreekt w).herstel = .nieuweAkte ∧ (Registerfout.tenOnrechte w).herstel = .latereVermelding := ⟨rfl, rfl⟩

/-- De griffier wacht drie maanden na de beschikking met het afschrift aan de ambtenaar (art. 1:24 lid 2, en ook 1:20e lid 1 en 1:25f lid 1). -/
@[artikel "1:24" 2, artikel "1:20e" 1, artikel "1:25f" 1]
def art1_24_lid2_verzendenVanaf (beschikking : Dag) : Dag := Kalender.maandenLater beschikking 3

/-- Art. 1:24 lid 2: aan de ambtenaar van welke gemeente de griffier het afschrift op een dag kan sturen: die "in welker registers de akte of latere vermelding is of had moeten zijn opgenomen".
Is zij opgeheven, dan die in wier archieven haar registers berusten (`archiefBij`). `none`: nog te vroeg. -/
@[artikel "1:24" 2]
def art1_24_lid2_afschriftNaar (beschikking op : Dag) (gemeente : String) (archiefBij : Option String := none) : Option String :=
  if art1_24_lid2_verzendenVanaf beschikking ≤ op then some (archiefBij.getD gemeente) else none

/-- **Is de gemeente opgeheven, dan gaat het afschrift naar de gemeente die haar registers bewaart**, en niet eerder dan drie maanden na de beschikking. -/
theorem art1_24_lid2_opgeheven :
    let b := Datum.nr ⟨2026, 1, 15⟩
    art1_24_lid2_afschriftNaar b (Datum.nr ⟨2026, 4, 14⟩) "Rozenburg" (some "Rotterdam") = none ∧
      art1_24_lid2_afschriftNaar b (Datum.nr ⟨2026, 4, 15⟩) "Rozenburg" (some "Rotterdam") = some "Rotterdam" ∧
      art1_24_lid2_afschriftNaar b (Datum.nr ⟨2026, 4, 15⟩) "Rotterdam" = some "Rotterdam" := by decide +kernel

/-- **Wie in het opgeheven Rozenburg is geboren, haalt zijn uittreksel in Rotterdam**: aan de balie waar ook de griffier zijn afschrift naartoe stuurt, en nergens anders. -/
theorem art1_23b_opgeheven (gemeente balie : String) (archiefBij : Option String) (b op : Dag) (h : art1_24_lid2_verzendenVanaf b ≤ op) :
    (art1_23b_berust balie gemeente .ambtenaar none op archiefBij = true ↔ art1_24_lid2_afschriftNaar b op gemeente archiefBij = some balie) ∧
      art1_23b_berust "Rotterdam" "Rozenburg" .ambtenaar none op (some "Rotterdam") = true ∧ art1_23b_berust "Rozenburg" "Rozenburg" .ambtenaar none op (some "Rotterdam") = false := by
  refine ⟨?_, by simp [art1_23b_berust, art1_17b_bewaarder], by simp [art1_23b_berust]⟩
  simp only [art1_23b_berust, art1_17b_bewaarder, art1_24_lid2_afschriftNaar, h, Option.any_none, Bool.false_eq_true, ite_true, ite_false, beq_self_eq_true, Bool.and_true, Bool.true_or, beq_iff_eq,
    Option.some.injEq]
  exact eq_comm

end Wetgeving.BurgerlijkWetboek
