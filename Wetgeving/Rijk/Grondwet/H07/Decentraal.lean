import Wetgeving.Rijk.Grondwet.H01.Gelijkheid
import Wetgeving.Rijk.Grondwet.H02.Ministers
import Wetgeving.Rijk.Grondwet.H03.Samenstelling

/-!
# Grondwet, hoofdstuk 7 (art. 123–136): provincies, gemeenten, Caribische openbare lichamen en waterschappen

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>
-/

namespace Wetgeving.Grondwet

/-! ## De lichamen en hun organen -/

/-- De openbare lichamen van hoofdstuk 7. -/
@[artikel "123", artikel "132a", artikel "133", artikel "134"]
inductive Lichaam where
  | provincie | gemeente
  /-- Bonaire, Sint Eustatius en Saba (art. 132a). -/
  | caribisch
  | waterschap
  /-- Een lichaam voor beroep en bedrijf of een ander openbaar lichaam (art. 134). -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 123, 132a lid 1, 133 lid 1 en 134 lid 1: wie een lichaam kan instellen en opheffen. -/
@[artikel "123" 1, artikel "132a" 1, artikel "133" 1, artikel "134" 1]
def instelling : Lichaam → Wetsterm
  | .provincie | .gemeente | .caribisch => .wetZelf
  | .waterschap | .ander => .bijOfKrachtens

/-- Art. 133 lid 1: bij waterschappen gebeurt het "volgens bij de wet te stellen regels bij provinciale verordening, voor zover bij of
krachtens de wet niet anders is bepaald". -/
@[artikel "133" 1]
def art133_lid1_doorProvincie (andersBepaaldBij : Grondslag) : Bool := !bijOfKrachtensDeWet andersBepaaldBij

vereist WetAlgemeneRegelsHerindeling art "3" lid 1 voor instelling omdat "een wijziging van de gemeentelijke indeling geschiedt bij wet"
vereist WetOpenbareLichamenBES art "2" voor instelling omdat "instelling van Bonaire"
vereist Waterschapswet art "2" voor art133_lid1_doorProvincie omdat "instelling en reglement door provinciale staten"
vereist WetGemeenschappelijkeRegelingen art "8" voor instelling omdat "een openbaar lichaam bij gemeenschappelijke regeling"

/-- Art. 123 lid 2: "De wet regelt de wijziging van provinciale en gemeentelijke grenzen." -/
@[artikel "123" 2]
def art123_lid2_grenzen : Opdracht := ⟨.regelen, true⟩

vereist WetAlgemeneRegelsHerindeling art "3" lid 2 voor art123_lid2_grenzen omdat "een grenscorrectie kan zonder wet"

/-- Een gemeente opheffen kan alleen bij de wet; haar grens verleggen mag de wetgever aan een ander overlaten. -/
theorem art123_verschil : (instelling .gemeente).toegestaan .krachtensWet = false ∧
    art123_lid2_grenzen.nageleefd (some .krachtensWet) = true := by decide

/-- De organen van een provincie, een gemeente of een Caribisch openbaar lichaam. -/
@[artikel "125"]
inductive Bestuursorgaan where
  /-- Provinciale staten, gemeenteraad of eilandsraad. -/
  | vertegenwoordiging
  /-- Gedeputeerde staten, college van burgemeester en wethouders of bestuurscollege. -/
  | college
  /-- Commissaris van de Koning, burgemeester of gezaghebber. -/
  | eenhoofdig
  /-- Elk ander orgaan. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 125 lid 1: aan het hoofd staan provinciale staten en de gemeenteraad. -/
@[artikel "125" 1]
def art125_lid1_hoofd : Bestuursorgaan := .vertegenwoordiging

/-- Art. 125 lid 1 en 2: de organen die tot het bestuur horen. -/
@[artikel "125" 1, artikel "125" 2]
def art125_bestuur : Bestuursorgaan → Bool
  | .ander => false
  | _ => true

/-- Art. 125 lid 1: "Hun vergaderingen zijn openbaar, behoudens bij de wet te regelen uitzonderingen." -/
@[artikel "125" 1]
def art125_lid1_beslotenToegestaan (uitzonderingGeregeldBij : Grondslag) : Bool :=
  Wetsterm.regelen.toegestaan uitzonderingGeregeldBij

vereist Gemeentewet art "6" voor art125_bestuur omdat "raad, college en burgemeester"
vereist Provinciewet art "6" voor art125_bestuur omdat "provinciale staten, gedeputeerde staten en commissaris"
vereist Gemeentewet art "23" voor art125_lid1_beslotenToegestaan omdat "sluiten van de deuren"
vereist Provinciewet art "23" voor art125_lid1_beslotenToegestaan omdat "sluiten van de deuren"

/-! ## Art. 124 en 126–128: autonomie, medebewind en verordeningen -/

/-- Waarover het bestuur beslist. -/
@[artikel "124"]
inductive Bevoegdheidssoort where
  /-- Regeling en bestuur inzake de eigen huishouding (lid 1). -/
  | autonomie
  /-- Regeling en bestuur die worden gevorderd (lid 2); `door` is de grondslag van de vordering. -/
  | medebewind (door : Grondslag)
  deriving DecidableEq, Repr

/-- Art. 124: is het bestuur bevoegd? Voor de eigen huishouding geeft de Grondwet de bevoegdheid zelf; medebewind vraagt een
vordering bij of krachtens de wet. -/
@[artikel "124" 1, artikel "124" 2]
def art124_bevoegd (b : Bevoegdheidssoort) : Bool :=
  match b with
  | .autonomie => true
  | .medebewind g => bijOfKrachtensDeWet g

vereist Gemeentewet art "108" voor art124_bevoegd omdat "dezelfde verdeling voor gemeenten"
vereist Provinciewet art "105" voor art124_bevoegd omdat "dezelfde verdeling voor provincies"

/-- Art. 126: "Bij de wet kan worden bepaald, dat de commissaris van de Koning wordt belast met de uitvoering van een door de
regering te geven ambtsinstructie." -/
@[artikel "126"]
def art126_ambtsinstructie : Opdracht := ⟨.wetZelf, false⟩

vereist Provinciewet art "182" voor art126_ambtsinstructie omdat "de ambtsinstructie van de commissaris"

/-- Art. 127: wie een verordening mag vaststellen. Een ander orgaan kan het alleen als de wet dat bepaalt, of als de
vertegenwoordiging het "krachtens de wet" overlaat. -/
@[artikel "127"]
def art127_magVaststellen (o : Bestuursorgaan) (uitzonderingBijWet overgelatenKrachtensWet : Bool) : Bool :=
  o == .vertegenwoordiging || uitzonderingBijWet || overgelatenKrachtensWet

vereist Gemeentewet art "147" voor art127_magVaststellen omdat "verordeningen door de raad"
vereist Provinciewet art "143" voor art127_magVaststellen omdat "verordeningen door provinciale staten"

/-- Wie een bevoegdheid toekent. -/
@[artikel "128"]
inductive Toekenner where
  | wetgever | vertegenwoordiging
  | anderOrgaan
  deriving DecidableEq, Repr

/-- Art. 128: een bevoegdheid over de eigen huishouding aan andere organen dan die van art. 125 toekennen, kan "alleen door
provinciale staten onderscheidenlijk de gemeenteraad". `bijHerindeling`: het geval van art. 123. -/
@[artikel "128"]
def art128_toekenningGeldig (aan : Bestuursorgaan) (door : Toekenner) (bijHerindeling : Bool) : Bool :=
  art125_bestuur aan || door == .vertegenwoordiging || bijHerindeling

/-- De wetgever kan zelf geen wijkraad of commissie met autonome bevoegdheden bekleden; de raad moet dat doen. -/
theorem art128_wetgeverNiet : art128_toekenningGeldig .ander .wetgever false = false ∧
    art128_toekenningGeldig .ander .vertegenwoordiging false = true := by decide

/-! ## Art. 129 en 130: verkiezing van staten, raad en eilandsraad -/

/-- Art. 129 lid 1: kiesrecht en verkiesbaarheid: Nederlander, ingezetene van het lichaam en verder de vereisten voor de Tweede
Kamer (art. 54). "Voor het lidmaatschap gelden dezelfde vereisten." -/
@[artikel "129" 1]
def art129_lid1_kiesgerechtigd (k : Kiezer) (ingezeteneVanLichaam : Bool) (op : Datum) : Bool :=
  ingezeteneVanLichaam && art54_kiesgerechtigd k op

/-- Art. 129 lid 2 en 3 met 53 lid 2: evenredig en geheim, net als bij de Staten-Generaal. -/
@[artikel "129" 2, artikel "129" 3]
def art129_verkiezing (v : Verkiezing) : Bool := art53_nageleefd v

/-- Art. 129 lid 3: tijdelijke vervanging (art. 57a) en regeling van de verkiezingen bij de wet (art. 59). -/
@[artikel "129" 3]
def art129_lid3_vervanging (regeling : Grondslag) (g : Vervangingsgrond) : Bool := art57a_vervanging regeling g

/-- Art. 129 lid 4: vier jaren, "behoudens bij de wet te bepalen uitzonderingen". -/
@[artikel "129" 4]
def art129_lid4_zittingsduur (uitzondering : Option (Grondslag × Nat)) : Nat :=
  match uitzondering with
  | some (g, n) => if bijDeWet g then n else 4
  | none => 4

/-- Wijkt de wet voor provinciale staten af, dan volgt de Eerste Kamer vanzelf (art. 52 lid 2). De Tweede Kamer volgt niet. -/
theorem art129_52_samen (n : Nat) :
    art52_zittingsduur (art129_lid4_zittingsduur (some (.wet, n))) .eerste = n ∧
      art52_zittingsduur (art129_lid4_zittingsduur (some (.wet, n))) .tweede = 4 := ⟨rfl, rfl⟩

/-- Art. 129 lid 5: onverenigbare betrekkingen moet de wet bepalen; beletselen door verwantschap of huwelijk en verlies door verboden
handelingen mag zij bepalen. -/
@[artikel "129" 5]
def art129_lid5_onverenigbaar : Opdracht := ⟨.wetZelf, true⟩

@[inherit_doc art129_lid5_onverenigbaar, artikel "129" 5]
def art129_lid5_verwantschapEnHandelingen : Opdracht := ⟨.wetZelf, false⟩

vereist Gemeentewet art "13" voor art129_lid5_onverenigbaar omdat "met het raadslidmaatschap onverenigbare betrekkingen"
vereist Provinciewet art "13" voor art129_lid5_onverenigbaar omdat "met het statenlidmaatschap onverenigbare betrekkingen"
vereist Gemeentewet art "15" voor art129_lid5_verwantschapEnHandelingen omdat "verboden handelingen"

/-- Art. 130 en 132a lid 2: voor welke organen de wet het kiesrecht aan niet-Nederlanders kan geven. Voor provinciale staten kan dat
niet, omdat art. 129 lid 1 Nederlanders vraagt en art. 130 alleen de gemeenteraad noemt. -/
@[artikel "130", artikel "132a" 2]
def art130_nietNederlanderMogelijk : Orgaan → Bool
  | .gemeenteraad | .eilandsraad => true
  | _ => false

/-- Art. 130: mag de wet aan deze niet-Nederlander kiesrecht voor de raad geven? Hij moet "tenminste voldoen aan de vereisten die
gelden voor ingezetenen die tevens Nederlander zijn". -/
@[artikel "130"]
def art130_toekenningToegestaan (o : Orgaan) (toegekendBij : Grondslag) (k : Kiezer) (ingezeteneVanLichaam : Bool)
    (op : Datum) : Bool :=
  art130_nietNederlanderMogelijk o && bijDeWet toegekendBij &&
    art129_lid1_kiesgerechtigd { k with nederlander := true } ingezeteneVanLichaam op

vereist Kieswet art "B 3" voor art130_toekenningToegestaan omdat "kiesrecht van niet-Nederlanders voor de raad"
vereist Gemeentewet art "10" voor art130_toekenningToegestaan omdat "raadslidmaatschap van niet-Nederlanders"

/-- Een niet-Nederlander kan nooit onder lichtere eisen stemmen dan een Nederlander: wie jonger is dan achttien of van het kiesrecht
is uitgesloten, kan het niet krijgen. -/
theorem art130_nietLichter (o : Orgaan) (g : Grondslag) (k : Kiezer) (i : Bool) (op : Datum)
    (h : art130_toekenningToegestaan o g k i op = true) :
    i = true ∧ Datum.leeftijdBereikt k.geboren op 18 = true ∧ k.uitgesloten = false := by
  simp only [art130_toekenningToegestaan, art129_lid1_kiesgerechtigd, art54_kiesgerechtigd, Bool.and_eq_true] at h
  obtain ⟨_, hi, ⟨⟨_, hl⟩, _⟩, hu⟩ := h
  exact ⟨hi, hl, by simpa [Kiezer.uitgesloten] using hu⟩

/-! ## Art. 131 en 132: aanstelling, inrichting, toezicht en geld -/

/-- Art. 131: aanstelling, schorsing en ontslag van commissaris en burgemeester "op een bij de wet te bepalen wijze"; nadere regels
over de procedures mogen "krachtens de wet". Sinds 2018 schrijft de Grondwet geen benoeming door de regering meer voor. -/
@[artikel "131"]
def art131_wijze : Opdracht := ⟨.wetZelf, true⟩

@[inherit_doc art131_wijze, artikel "131"]
def art131_procedureregels : Opdracht := ⟨.bijOfKrachtens, false⟩

vereist Gemeentewet art "61" voor art131_wijze omdat "benoeming van de burgemeester"
vereist Provinciewet art "61" voor art131_wijze omdat "benoeming van de commissaris van de Koning"

/-- Art. 132 lid 1 en 2: inrichting, samenstelling, bevoegdheid en toezicht. -/
@[artikel "132" 1]
def art132_lid1_inrichting : Opdracht := ⟨.regelen, true⟩

@[inherit_doc art132_lid1_inrichting, artikel "132" 2]
def art132_lid2_toezicht : Opdracht := ⟨.regelen, true⟩

/-- Art. 132 lid 3: voorafgaand toezicht (goedkeuring) alleen "in bij of krachtens de wet te bepalen gevallen". -/
@[artikel "132" 3]
def art132_lid3_goedkeuringVereist (gevalBepaaldBij : Grondslag) : Bool := bijOfKrachtensDeWet gevalBepaaldBij

vereist Gemeentewet art "259" voor art132_lid3_goedkeuringVereist omdat "goedkeuring van gemeentelijke besluiten"
vereist Provinciewet art "253" voor art132_lid3_goedkeuringVereist omdat "goedkeuring van provinciale besluiten"

/-- Waarom een besluit wordt vernietigd. -/
@[artikel "132" 4, artikel "133" 3, artikel "134" 3]
inductive Vernietigingsgrond where
  | strijdMetRecht | strijdMetAlgemeenBelang
  | andere
  deriving DecidableEq, Repr

/-- Art. 132 lid 4, 133 lid 3 en 134 lid 3: mag het besluit worden vernietigd? De gronden zijn overal gelijk. Alleen bij provincies,
gemeenten en (art. 132a lid 2) Caribische openbare lichamen moet het bij koninklijk besluit. -/
@[artikel "132" 4, artikel "133" 3, artikel "134" 3]
def vernietigingToegestaan (l : Lichaam) (bijKoninklijkBesluit : Bool) (g : Vernietigingsgrond) : Bool :=
  g != .andere &&
    match l with
    | .provincie | .gemeente | .caribisch => bijKoninklijkBesluit
    | .waterschap | .ander => true

vereist Gemeentewet art "268" voor vernietigingToegestaan omdat "vernietiging bij koninklijk besluit"
vereist Provinciewet art "261" voor vernietigingToegestaan omdat "vernietiging bij koninklijk besluit"
vereist WetOpenbareLichamenBES art "220" voor vernietigingToegestaan omdat "vernietiging bij koninklijk besluit"
vereist Waterschapswet art "156" voor vernietigingToegestaan omdat "vernietiging door gedeputeerde staten"

/-- Gedeputeerde staten kunnen een besluit van een waterschap vernietigen, maar niet dat van een gemeente. -/
theorem vernietiging_verschil :
    vernietigingToegestaan .waterschap false .strijdMetRecht = true ∧
      vernietigingToegestaan .gemeente false .strijdMetRecht = false := by decide

/-- Hoe een bestuur tekortschiet. -/
@[artikel "132" 5]
inductive Tekortkoming where
  /-- Gevorderde regeling of bestuur (medebewind) blijft uit. -/
  | inGebrekeBijMedebewind
  /-- Het bestuur "zijn taken grovelijk verwaarloost". -/
  | groveVerwaarlozing
  /-- Slecht bestuur binnen de eigen huishouding dat niet zo ver gaat. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 132 lid 5: wat de wet dan mag regelen: (een voorziening, afwijken van art. 125 en 127). -/
@[artikel "132" 5]
def art132_lid5_voorziening : Tekortkoming → Bool × Bool
  | .inGebrekeBijMedebewind => (true, false)
  | .groveVerwaarlozing => (true, true)
  | .andere => (false, false)

/-- Art. 132 lid 5: de eerste zin zegt "de wet regelt", de tweede "bij de wet". Het bestuur opzijzetten kan dus alleen een formele
wet. -/
@[artikel "132" 5]
def art132_lid5_term : Tekortkoming → Wetsterm
  | .groveVerwaarlozing => .wetZelf
  | _ => .regelen

vereist Gemeentewet art "124" voor art132_lid5_voorziening omdat "indeplaatsstelling bij medebewind"
vereist Provinciewet art "121" voor art132_lid5_voorziening omdat "indeplaatsstelling bij medebewind"

/-- Art. 132 lid 6: "De wet bepaalt welke belastingen" provincies en gemeenten kunnen heffen; hun financiële verhouding tot het Rijk
"regelt" zij. -/
@[artikel "132" 6]
def art132_lid6_belastingen : Opdracht := ⟨.wetZelf, true⟩

@[inherit_doc art132_lid6_belastingen, artikel "132" 6]
def art132_lid6_financieleVerhouding : Opdracht := ⟨.regelen, true⟩

vereist Provinciewet art "221" voor art132_lid6_belastingen omdat "gesloten stelsel van provinciale belastingen"
vereist FinancieleVerhoudingswet voor art132_lid6_financieleVerhouding omdat "gemeentefonds en provinciefonds"

/-- Een gemeente kan geen eigen belasting bedenken, ook niet als een lagere regeling dat zou toelaten. -/
example : art132_lid6_belastingen.nageleefd (some .krachtensWet) = false := rfl

/-! ## Art. 132a: Caribische openbare lichamen -/

/-- Art. 132a lid 2 en 3: welke artikelen "van overeenkomstige toepassing" zijn: "124, 125 en 127 tot en met 132". -/
@[artikel "132a" 2]
def art132a_lid2_vanToepassing (artikel : Nat) : Bool :=
  artikel == 124 || artikel == 125 || (127 ≤ artikel && artikel ≤ 132)

/-- Art. 123 en 126 ontbreken: instelling staat in lid 1 zelf, en een ambtsinstructie voor de gezaghebber noemt de Grondwet niet. -/
theorem art132a_ontbreekt :
    (List.range' 123 10).filter (fun a => !art132a_lid2_vanToepassing a) = [123, 126] := by decide

/-- Art. 132a lid 4: afwijkende regels en "andere specifieke maatregelen" voor Caribisch Nederland, "met het oog op bijzondere
omstandigheden waardoor deze openbare lichamen zich wezenlijk onderscheiden van het Europese deel van Nederland". Art. 1 blijft
gelden: bij gelijke omstandigheden is er geen grond voor verschil. -/
@[artikel "132a" 4]
def art132a_lid4_afwijkingToegestaan (bijzondereOmstandigheden wezenlijkOnderscheid : Bool) : Bool :=
  bijzondereOmstandigheden && wezenlijkOnderscheid

/-- Art. 132a lid 3: wie in een Caribisch openbaar lichaam het kiescollege voor de Eerste Kamer kiest. Art. 129 geldt
overeenkomstig, dus alleen Nederlanders; art. 130 noemt lid 3 niet. -/
@[artikel "132a" 3]
def art132a_lid3_kiescollege (k : Kiezer) (ingezeteneVanLichaam : Bool) (op : Datum) : Bool :=
  art129_lid1_kiesgerechtigd k ingezeteneVanLichaam op

/-- Een niet-Nederlander kan voor de eilandsraad stemmen als de wet dat bepaalt, maar niet voor het kiescollege. Daarom kiest de
eilandsraad de Eerste Kamer niet, anders dan provinciale staten. -/
theorem art132a_lid3_alleenNederlanders (k : Kiezer) (i : Bool) (op : Datum) (h : k.nederlander = false) :
    art132a_lid3_kiescollege k i op = false := by
  simp [art132a_lid3_kiescollege, art129_lid1_kiesgerechtigd, art54_kiesgerechtigd, h]

vereist WetOpenbareLichamenBES art "5" voor art132a_lid3_kiescollege omdat "in elk openbaar lichaam is een kiescollege"

/-! ## Art. 133–136: waterschappen, andere lichamen en geschillen -/

/-- Art. 133 lid 2 en 3 en 134 lid 2 en 3: de wet regelt bevoegdheden, openbaarheid en toezicht (bij de lichamen van art. 134 ook taken
en inrichting). -/
@[artikel "133" 2, artikel "133" 3, artikel "134" 2, artikel "134" 3]
def art133_134_regeling : Opdracht := ⟨.regelen, true⟩

vereist Waterschapswet art "35" voor art133_134_regeling omdat "openbaarheid van vergaderingen"
vereist Waterschapswet art "78" voor art133_134_regeling omdat "verordenende bevoegdheid"

/-- Art. 124 lid 1, 133 lid 2 en 134 lid 2: hoe een bestuur aan verordenende bevoegdheid komt. -/
@[artikel "124" 1, artikel "133" 2, artikel "134" 2]
inductive BronVerordenendeBevoegdheid where
  /-- De Grondwet zelf. -/
  | grondwet
  /-- Een regeling waarvoor deze formule geldt. -/
  | wettelijk (t : Wetsterm)
  deriving DecidableEq, Repr

/-- Provincies en gemeenten hebben haar uit de Grondwet, waterschappen en andere lichamen van de wetgever. -/
@[artikel "124" 1, artikel "132a" 2, artikel "133" 2, artikel "134" 2]
def verordenendeBevoegdheid : Lichaam → BronVerordenendeBevoegdheid
  | .provincie | .gemeente | .caribisch => .grondwet
  | .waterschap => .wettelijk .regelen
  | .ander => .wettelijk .bijOfKrachtens

/-- Art. 135: regels voor zaken waarbij twee of meer openbare lichamen zijn betrokken, eventueel met een nieuw openbaar lichaam. -/
@[artikel "135"]
def art135_samenwerking : Opdracht := ⟨.regelen, true⟩

vereist WetGemeenschappelijkeRegelingen art "1" voor art135_samenwerking omdat "samenwerking van gemeenten"

/-- Art. 135, slot: op zo'n nieuw lichaam zijn art. 134 lid 2 en 3 van toepassing; lid 1 niet, want art. 135 regelt de instelling
zelf. -/
@[artikel "135"]
def art135_art134Lid : Nat → Bool
  | 2 | 3 => true
  | _ => false

/-- Wie een geschil tussen openbare lichamen beslist. -/
@[artikel "136"]
inductive Geschilbeslechter where
  | koninklijkBesluit | rechterlijkeMacht | anderBijDeWet
  deriving DecidableEq, Repr

/-- Art. 136: "bij koninklijk besluit [...], tenzij deze behoren tot de kennisneming van de rechterlijke macht of hun beslissing bij de
wet aan anderen is opgedragen". -/
@[artikel "136"]
def art136_beslecht (kennisnemingRechterlijkeMacht : Bool) (aanAnderenOpgedragenBij : Grondslag) : Geschilbeslechter :=
  if kennisnemingRechterlijkeMacht then .rechterlijkeMacht
  else if bijDeWet aanAnderenOpgedragenBij then .anderBijDeWet
  else .koninklijkBesluit

/-- De regering beslist alleen wat overblijft: een civiel geschil tussen twee gemeenten gaat naar de rechter. -/
theorem art136_restbevoegdheid (r : Bool) (g : Grondslag) :
    art136_beslecht r g = .koninklijkBesluit ↔ r = false ∧ g ≠ .wet := by
  cases r <;> cases g <;> decide

vereist WetOpDeRaadVanState art "20" lid 1 voor art136_beslecht omdat "de Afdeling advisering stelt het ontwerpbesluit op"

end Wetgeving.Grondwet
