import Wetgeving.Rijk.Waterschapswet.H17.Watersysteemheffing

/-!
# Waterschapswet, hoofdstuk XVIIb: de zuiveringsheffing (art. 122c–122l en 166)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Een vervuilingseenheid (v.e.) staat hier in duizendsten, gewicht in gram. De wet is op 1 januari 2026 gewijzigd (Stb. 2025, 63): de methode met organische koolstof, klasse acht als uitgangspunt bij bedrijven, en het overgangsrecht van art. 166.
De verontreinigingsheffing, voor lozen op oppervlaktewater, staat in hoofdstuk 7 van de Waterwet en verwijst naar art. 122h–122k.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 122c en 122d: afvoeren, en wie betaalt -/

/-- Waarop iemand stoffen brengt (art. 122c). -/
@[artikel "122c"]
inductive Bestemmingsplaats where
  | openbaarVuilwaterriool
  /-- Een ander passend systeem (art. 2.16 lid 3 Omgevingswet); `vanWaterschap`: beheerd door of namens het waterschap. -/
  | anderSysteem (vanWaterschap : Bool)
  /-- Een sloot, rivier of plas: dat is lozen, waarvoor de verontreinigingsheffing van de Waterwet geldt. -/
  | oppervlaktewater
  deriving DecidableEq, Repr

/-- Art. 122c en 122d lid 1: is dit "afvoeren", het belastbare feit van de zuiveringsheffing? -/
@[artikel "122c", artikel "122d" 1]
def Bestemmingsplaats.isAfvoeren : Bestemmingsplaats → Bool
  | .openbaarVuilwaterriool => true
  | .anderSysteem vanWaterschap => vanWaterschap
  | .oppervlaktewater => false

/-- **Wie op de sloot loost, betaalt geen zuiveringsheffing**; daarvoor is er de verontreinigingsheffing. Ook wie een eigen systeem heeft dat niet van het waterschap is, voert niet af. -/
theorem afvoeren_grens (w : Bool) : Bestemmingsplaats.openbaarVuilwaterriool.isAfvoeren = true ∧ (Bestemmingsplaats.anderSysteem w).isAfvoeren = w ∧ Bestemmingsplaats.oppervlaktewater.isAfvoeren = false := ⟨rfl, rfl, rfl⟩

/-- Wat voor ruimte het is (art. 122c en 122h lid 5). -/
@[artikel "122c", artikel "122h" 5]
inductive Ruimte where
  /-- `opRecreatieterrein`: bestemd voor recreatie, op een geëxploiteerd terrein voor verblijfsrecreatie. -/
  | woonruimte (opRecreatieterrein : Bool)
  | bedrijfsruimte
  /-- Een zuiveringtechnisch werk of het riool zelf. -/
  | werk
  deriving DecidableEq, Repr

/-- Art. 122c en 122h lid 5: telt de ruimte als bedrijfsruimte? Recreatiewoningen op een park tellen samen als één bedrijfsruimte of een deel daarvan. -/
@[artikel "122c", artikel "122h" 5]
def Ruimte.alsBedrijfsruimte : Ruimte → Bool
  | .woonruimte opRecreatieterrein => opRecreatieterrein
  | .bedrijfsruimte => true
  | .werk => false

/-- Hoe stoffen worden afgevoerd, voor de vraag wie betaalt (art. 122d lid 2–4). `P`: personen. -/
@[artikel "122d" 2, artikel "122d" 3, artikel "122d" 4]
inductive Afvoersituatie (P : Type) where
  /-- Lid 2 onder a: één gebruiker van een woon- of bedrijfsruimte. -/
  | gebruiker (p : P)
  /-- Lid 3 onder a: een huishouden; de ambtenaar wijst een lid aan. -/
  | huishouden (aangewezen : P)
  /-- Lid 3 onder b: een deel van een bedrijfsruimte is aan een ander in gebruik gegeven. -/
  | deelInGebruikGegeven (gever nemer : P)
  /-- Lid 3 onder c: ter beschikking gesteld voor volgtijdig gebruik, zoals een vakantiehuis. -/
  | volgtijdig (aanbieder gebruiker : P)
  /-- Lid 2 onder b: afvoeren zonder ruimte, bijvoorbeeld uit een tankwagen. -/
  | anders (afvoerder : P)
  deriving DecidableEq, Repr

/-- Art. 122d lid 2 en 3: wie de aanslag krijgt. -/
@[artikel "122d" 2, artikel "122d" 3]
def Afvoersituatie.heffingplichtige {P : Type} : Afvoersituatie P → P
  | .gebruiker p | .huishouden p | .anders p => p
  | .deelInGebruikGegeven gever _ => gever
  | .volgtijdig aanbieder _ => aanbieder

/-- Art. 122d lid 3 onder b en c: op wie hij de heffing "als zodanig" kan verhalen. -/
@[artikel "122d" 3]
def Afvoersituatie.verhaalOp {P : Type} : Afvoersituatie P → Option P
  | .deelInGebruikGegeven _ nemer => some nemer
  | .volgtijdig _ gast => some gast
  | .gebruiker _ | .huishouden _ | .anders _ => none

/-- **De verhuurder van een vakantiehuis betaalt het waterschap, en mag het bedrag aan zijn gast doorrekenen.** -/
theorem afvoersituatie_verhaal (a b : Nat) : (Afvoersituatie.volgtijdig a b).heffingplichtige = a ∧ (Afvoersituatie.volgtijdig a b).verhaalOp = some b ∧ (Afvoersituatie.deelInGebruikGegeven a b).heffingplichtige = a ∧ (Afvoersituatie.deelInGebruikGegeven a b).verhaalOp = some b ∧
    (Afvoersituatie.gebruiker a).heffingplichtige = a ∧ (Afvoersituatie.huishouden a).verhaalOp = none ∧ (Afvoersituatie.huishouden a).heffingplichtige = a ∧ (Afvoersituatie.anders a).heffingplichtige = a := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Welke ambtenaar het lid van een huishouden aanwijst, met de letter van art. 123 lid 3: bij de watersysteemheffing onder b (art. 116), bij de zuiveringsheffing onder d (art. 122d lid 3 onder a). -/
@[artikel "116", artikel "122d" 3]
def huishoudenAangewezenDoor : Waterschapsbelasting → Option Char
  | .watersysteemheffing => some 'b'
  | .zuiveringsheffing => some 'd'
  | .precario | .rechten | .wegenheffing => none

/-- **Voor twee heffingen op één huis wijzen verschillende ambtenaren de betaler aan.** Onder b is de heffingsambtenaar, onder d iedere ambtenaar die met heffing of invordering is belast. Man en vrouw kunnen zo elk een aanslag krijgen. -/
theorem huishouden_tweeAmbtenaren : huishoudenAangewezenDoor .watersysteemheffing ≠ huishoudenAangewezenDoor .zuiveringsheffing := by decide

/-- Art. 122d lid 4: waarvoor de gemeente als beheerder van het riool betaalt: alleen wat zij er zelf op brengt. -/
@[artikel "122d" 4]
def rioolbeheerderBetaalt (totaal zelfGebracht : Nat) : Nat := min zelfGebracht totaal

/-- Waaraan de opbrengst van de zuiveringsheffing wordt besteed (art. 122d lid 1 en 5). -/
@[artikel "122d" 1, artikel "122d" 5]
inductive BestedingZuivering where
  | zuiveren
  /-- a: subsidie voor maatregelen rond het zuiveren aan wie ze moet nemen. -/
  | subsidieMaatregelen (tenBehoeveVanVerplichte : Bool)
  /-- b: subsidie aan heffingplichtigen om zuiveringswerken te blijven gebruiken; `voorkomtTariefstijging`: om een hoger tarief te voorkomen. -/
  | subsidieBehoudGebruik (aanHeffingplichtige voorkomtTariefstijging : Bool)
  /-- c: minder regenwater op riool of zuivering. -/
  | hemelwaterBeperken
  /-- d. In kWh. -/
  | hernieuwbareEnergie (onvermijdelijk : Bool) (opwek primairGebruik : Nat)
  | ander
  deriving DecidableEq, Repr

/-- Art. 122d lid 1 en 5: mag de opbrengst hieraan worden besteed? -/
@[artikel "122d" 1, artikel "122d" 5]
def BestedingZuivering.mag : BestedingZuivering → Bool
  | .zuiveren | .hemelwaterBeperken => true
  | .subsidieMaatregelen tenBehoeve => tenBehoeve
  | .subsidieBehoudGebruik aan voorkomt => aan && voorkomt
  | .hernieuwbareEnergie onvermijdelijk opwek gebruik => onvermijdelijk && decide (opwek ≤ energieMaximum gebruik .zuiveringsheffing)
  | .ander => false

/-- Een waterschap mag een grote fabriek subsidie geven om aangesloten te blijven: vertrekt zij, dan gaat het tarief voor iedereen omhoog. -/
theorem bestedingZuivering_grenzen (a b o : Bool) (t z : Nat) : (BestedingZuivering.subsidieBehoudGebruik a b).mag = (a && b) ∧ (BestedingZuivering.subsidieMaatregelen a).mag = a ∧ (BestedingZuivering.hernieuwbareEnergie o 3000 1000).mag = o ∧ (BestedingZuivering.hernieuwbareEnergie true 3001 1000).mag = false ∧
    BestedingZuivering.zuiveren.mag = true ∧ BestedingZuivering.hemelwaterBeperken.mag = true ∧ BestedingZuivering.ander.mag = false ∧ rioolbeheerderBetaalt t z ≤ z := by
  refine ⟨rfl, rfl, by cases o <;> decide, by decide, rfl, rfl, rfl, Nat.min_le_left ..⟩

/-- Art. 122d lid 6: hoe het waterschap voor het zuiveren van dit afvalwater geld krijgt: heffing voor stedelijk afvalwater dat wordt afgevoerd, een overeenkomst voor ander afvalwater. `true`: overeenkomst. -/
@[artikel "122d" 6]
def bijOvereenkomst (t : Taak) : Bool := t.heffing != some .zuiveringsheffing

/-- Alleen de twee zuiveringstaken van art. 1 lid 2 lopen via de heffing; ander afvalwater, zoals van een tankschip, op contract. -/
theorem bijOvereenkomst_grens : bijOvereenkomst .zuivering = false ∧ bijOvereenkomst .zuiveringAnderSysteem = false ∧ bijOvereenkomst .andere = true := by decide

/-! ## Art. 122e en 122f: de vervuilingseenheid -/

/-- De stofgroepen van art. 122f lid 2. -/
@[artikel "122f" 2]
inductive Stof where
  /-- a: zuurstofverbruik. -/
  | zuurstof
  /-- b: chroom, koper, lood, nikkel, zilver en zink. -/
  | zwareMetalen
  /-- c: arseen, kwik en cadmium. -/
  | giftigeMetalen
  | chloride | sulfaat | fosfor
  deriving DecidableEq, Repr

/-- Art. 122f lid 2: het gewicht in gram dat per jaar één vervuilingseenheid is. -/
@[artikel "122f" 2]
def Stof.gramPerEenheid : Stof → Nat
  | .zuurstof => 54800
  | .zwareMetalen => 1000
  | .giftigeMetalen => 100
  | .chloride | .sulfaat => 650000
  | .fosfor => 20000

/-- Hoe de verordening één stof behandelt (art. 122f lid 3). Eenheden in duizendsten. -/
@[artikel "122f" 3]
structure Stofregel where
  /-- a: een hoger gewicht per eenheid, in gram. -/
  gewicht : Option Nat := none
  /-- b onder 1°: de stof is niet belast. -/
  vrij : Bool := false
  /-- b onder 2°: een aantal eenheden dat onbelast blijft. -/
  aftrek : Nat := 0
  /-- b onder 3°: blijft het aantal daarna hieronder of gelijk, dan is er geen heffing. -/
  drempel : Nat := 0
  /-- b onder 4°: het deel dat door een lage concentratie onbelast blijft, in procenten. -/
  onbelastProcent : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 122f lid 3: mag de verordening deze regel geven? Voor zuurstofverbruik niet, en een gewicht alleen hoger. -/
@[artikel "122f" 3]
def Stofregel.toegestaan (r : Stofregel) (s : Stof) : Bool := if s == .zuurstof then r == {} else r.gewicht.all (s.gramPerEenheid ≤ ·) && decide (r.onbelastProcent ≤ 100)

/-- Art. 122e en 122f: het aantal vervuilingseenheden in duizendsten, van wat in een kalenderjaar is afgevoerd, naar beneden afgerond. -/
@[artikel "122e", artikel "122f" 1, artikel "122f" 2, artikel "122f" 3]
def Stofregel.eenheden (r : Stofregel) (s : Stof) (gram : Nat) : Nat :=
  if r.vrij then 0 else
    let na := gram * 1000 / r.gewicht.getD s.gramPerEenheid * (100 - r.onbelastProcent) / 100 - r.aftrek
    if na ≤ r.drempel then 0 else na

/-- **Honderd gram kwik telt even zwaar als 54,8 kilo zuurstofverbruik**, of 650 kilo zout. Eén eenheid is ongeveer wat één mens per jaar afvoert. -/
theorem stof_eenheden : [Stof.zuurstof, .zwareMetalen, .giftigeMetalen, .chloride, .sulfaat, .fosfor].map (fun s => Stofregel.eenheden {} s s.gramPerEenheid) = [1000, 1000, 1000, 1000, 1000, 1000] ∧
    [Stof.zuurstof, .zwareMetalen, .giftigeMetalen, .chloride, .sulfaat, .fosfor].map (·.gramPerEenheid) = [54800, 1000, 100, 650000, 650000, 20000] := by decide

/-- De verordening kan alleen milder zijn. -/
theorem stofregel_grenzen (s : Stof) (g : Nat) : (Stofregel.toegestaan {} s) = true ∧ Stofregel.toegestaan { vrij := true } .zuurstof = false ∧ Stofregel.toegestaan { gewicht := some 1500 } .zwareMetalen = true ∧ Stofregel.toegestaan { gewicht := some 900 } .zwareMetalen = false ∧
    Stofregel.eenheden { vrij := true } s g = 0 ∧ Stofregel.eenheden { aftrek := 2000, drempel := 500 } .fosfor 50000 = 0 ∧ Stofregel.eenheden { aftrek := 2000, drempel := 499 } .fosfor 50000 = 500 ∧ Stofregel.eenheden { onbelastProcent := 40 } .fosfor 50000 = 1500 ∧
    Stofregel.toegestaan { onbelastProcent := 101 } .chloride = false ∧ Stofregel.eenheden { gewicht := some 25000 } .fosfor 50000 = 2000 := by cases s <;> exact ⟨rfl, by decide, by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Art. 122g: meten -/

/-- Een meting van zuurstofbindende stoffen over een jaar, in gram (art. 122g lid 3 en 4). -/
@[artikel "122g" 3, artikel "122g" 4]
structure Meting where
  /-- De totale hoeveelheid organische koolstof. -/
  organischeKoolstof : Nat
  /-- Het zuurstofverbruik door omzetting van stikstof, zonder nitriet- en nitraatstikstof. -/
  zuurstofStikstof : Nat
  /-- Lid 4: de bewezen verhouding tussen chemisch zuurstofverbruik en organische koolstof, in honderdsten. -/
  verhouding : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 122g lid 4: heeft de bewezen verhouding gevolg? Alleen lager dan 2,5 of hoger dan 3,5. -/
@[artikel "122g" 4]
def verhoudingTelt (verhouding : Nat) : Bool := decide (verhouding < 250) || decide (350 < verhouding)

/-- Art. 122g lid 3 en 4: het chemisch zuurstofverbruik: drie keer de organische koolstof. Bij een afwijkende verhouding: die gedeeld door 2,5 of 3,5, keer drie. -/
@[artikel "122g" 3, artikel "122g" 4]
def Meting.chemischZuurstofverbruik (m : Meting) : Nat :=
  match m.verhouding with
  | none => 3 * m.organischeKoolstof
  | some v => if v < 250 then m.organischeKoolstof * v * 3 / 250 else if 350 < v then m.organischeKoolstof * v * 3 / 350 else 3 * m.organischeKoolstof

/-- Art. 122g lid 1 en 3: het totale zuurstofverbruik in gram. -/
@[artikel "122g" 1, artikel "122g" 3]
def Meting.zuurstofverbruik (m : Meting) : Nat := m.chemischZuurstofverbruik + m.zuurstofStikstof

/-- **Een kleine afwijking van de vaste factor drie levert niets op.** Wie een verhouding van 2,5 of 3,5 aantoont, blijft op drie; bij 2,0 zakt de factor naar 2,4 en bij 4,2 stijgt zij naar 3,6. -/
theorem meting_verhouding : let m (v : Option Nat) := (Meting.mk 1000 500 v).zuurstofverbruik
    m none = 3500 ∧ m (some 250) = 3500 ∧ m (some 350) = 3500 ∧ m (some 200) = 2900 ∧ m (some 420) = 4100 ∧ [249, 250, 300, 350, 351].map verhoudingTelt = [true, false, false, false, true] := by decide

/-- Art. 122g lid 1 en 2: op hoeveel dagen moet worden gemeten? Elk etmaal van het jaar, tenzij de heffingsambtenaar op aanvraag bij beschikking minder toestaat omdat dat volstaat. -/
@[artikel "122g" 1, artikel "122g" 2]
def meetdagen (jaar : Nat) (beperktToegestaan : Option Nat) : Nat := (beperktToegestaan.map (min (Kalender.jaarLengte jaar))).getD (Kalender.jaarLengte jaar)

/-- Art. 122g lid 5: wordt de uitkomst gecorrigeerd? Als stoffen die niet biologisch afbreken haar in belangrijke mate beïnvloeden, volgens de belastingverordening. -/
@[artikel "122g" 5]
def art122g_lid5_correctie (belangrijkeInvloedNietAfbreekbaar : Bool) : Bool := belangrijkeInvloedNietAfbreekbaar

theorem meetdagen_grenzen (b : Bool) : meetdagen 2026 none = 365 ∧ meetdagen 2028 none = 366 ∧ meetdagen 2026 (some 48) = 48 ∧ art122g_lid5_correctie b = b := ⟨by decide, by decide, by decide, rfl⟩

/-! ## Art. 122h: woonruimten -/

/-- Art. 122h lid 1 en 6: het aantal eenheden van een woonruimte in duizendsten: drie, of één voor wie alleen woont, naar rato van de dagen dat hij er in dat jaar woonde. -/
@[artikel "122h" 1, artikel "122h" 6]
def woonruimteEenheden (bewoners dagen jaar : Nat) : Nat := (if bewoners == 1 then 1000 else 3000) * min dagen (Kalender.jaarLengte jaar) / Kalender.jaarLengte jaar

/-- **Een stel betaalt evenveel als een gezin van acht, en drie keer zoveel als iemand alleen.** Wie halverwege het jaar vertrekt, betaalt een evenredig deel. -/
theorem woonruimte_forfait : woonruimteEenheden 1 365 2026 = 1000 ∧ woonruimteEenheden 2 365 2026 = 3000 ∧ woonruimteEenheden 8 365 2026 = 3000 ∧ woonruimteEenheden 2 73 2026 = 600 ∧ woonruimteEenheden 1 400 2026 = 1000 := by decide

/-- Hoe een woonruimte wordt aangeslagen (art. 122h). -/
@[artikel "122h" 1, artikel "122h" 2, artikel "122h" 5]
inductive Woonmethode where
  | forfait
  /-- Lid 2: naar het geleverde drinkwater en warm tapwater; dat kan ook voor een deel. -/
  | waterverbruik
  /-- Lid 5: als (deel van een) bedrijfsruimte. -/
  | bedrijfsruimte
  deriving DecidableEq, Repr

/-- Art. 122h lid 1, 2 en 5: welke methode geldt. Waterverbruik alleen als de verordening daarvoor kiest. -/
@[artikel "122h" 1, artikel "122h" 2, artikel "122h" 5]
def woonmethode (r : Ruimte) (verordeningKiestWaterverbruik : Bool) : Option Woonmethode :=
  match r with
  | .woonruimte true => some .bedrijfsruimte
  | .woonruimte false => some (if verordeningKiestWaterverbruik then .waterverbruik else .forfait)
  | .bedrijfsruimte | .werk => none

/-- Een vakantiepark betaalt als één bedrijf, niet drie eenheden per huisje. -/
theorem woonmethode_recreatie (v : Bool) : woonmethode (.woonruimte true) v = some .bedrijfsruimte ∧ (Ruimte.woonruimte true).alsBedrijfsruimte = true ∧ woonmethode (.woonruimte false) v = some (if v then .waterverbruik else .forfait) ∧ (Ruimte.woonruimte false).alsBedrijfsruimte = false ∧
    (woonmethode .bedrijfsruimte v = none ∧ Ruimte.bedrijfsruimte.alsBedrijfsruimte = true) ∧ Ruimte.werk.alsBedrijfsruimte = false := by cases v <;> decide

/-- Art. 122h lid 3 en 4: de heffing naar waterverbruik loopt over de twaalf maanden van de watermeter. Valt dat tijdvak in twee jaren, dan gelden beide tarieven naar tijdsevenredigheid. Bedragen in centen; `dagenEerst`: dagen in het eerste jaar. -/
@[artikel "122h" 3, artikel "122h" 4]
def heffingOverTweeJaren (eenheden tariefEerst tariefTweede dagenEerst dagenTotaal : Nat) : Nat := eenheden * (tariefEerst * dagenEerst + tariefTweede * (dagenTotaal - dagenEerst)) / dagenTotaal

theorem heffingOverTweeJaren_voorbeeld : heffingOverTweeJaren 2 7000 7300 73 365 = 14480 ∧ heffingOverTweeJaren 2 7000 7300 365 365 = 14000 ∧ heffingOverTweeJaren 2 7000 7300 0 365 = 14600 := by decide

/-! ## Art. 122i–122k: bedrijfsruimten -/

/-- Art. 122i lid 1 en 4: afronding voor kleine lozers: minder dan vijf eenheden wordt drie, één of minder wordt één. In duizendsten. -/
@[artikel "122i" 1, artikel "122i" 4]
def kleineLozer (eenheden : Nat) : Nat := if eenheden ≤ 1000 then 1000 else if eenheden < 5000 then 3000 else eenheden

/-- **Een bedrijf met anderhalve eenheid betaalt er drie, een met 4,9 ook**; bij vijf telt het echte aantal. Minder dan één betaalt niemand met een aansluiting. -/
theorem kleineLozer_trap (n : Nat) : [0, 1000, 1001, 4999, 5000, 7200].map kleineLozer = [1000, 1000, 3000, 3000, 5000, 7200] ∧ 1000 ≤ kleineLozer n := by
  refine ⟨by decide, ?_⟩
  unfold kleineLozer; split <;> (try split) <;> omega

/-- Art. 122i lid 2–4: het aantal eenheden van een kas: drie per hectare teeltoppervlak, naar rato van de dagen gebruik, en daarna de afronding voor kleine lozers. Oppervlak in vierkante meter. -/
@[artikel "122i" 2, artikel "122i" 3, artikel "122i" 4]
def glastuinbouwEenheden (m2 dagen jaar : Nat) : Nat := kleineLozer (3 * m2 / 10 * min dagen (Kalender.jaarLengte jaar) / Kalender.jaarLengte jaar)

/-- Een kas van vier hectare telt voor twaalf eenheden, een van anderhalve hectare voor drie. -/
theorem glastuinbouw_voorbeeld : glastuinbouwEenheden 40000 365 2026 = 12000 ∧ glastuinbouwEenheden 15000 365 2026 = 3000 ∧ glastuinbouwEenheden 40000 73 2026 = 3000 ∧ glastuinbouwEenheden 3000 365 2026 = 1000 ∧ glastuinbouwEenheden 20000 365 2026 = 6000 := by decide

/-- Een klasse uit de tabel van art. 122k lid 3. Grenzen en coëfficiënt in tienduizendsten van een eenheid per m³ ingenomen water; de ondergrens telt niet mee, de bovengrens wel. -/
@[artikel "122k" 3]
structure Klasse where
  boven : Option Nat
  coefficient : Nat
  deriving DecidableEq, Repr

/-- Art. 122k lid 3: de vijftien klassen. -/
@[artikel "122k" 3]
def klassen : List Klasse :=
  [⟨some 13, 10⟩, ⟨some 20, 16⟩, ⟨some 31, 25⟩, ⟨some 48, 39⟩, ⟨some 75, 60⟩, ⟨some 120, 94⟩, ⟨some 180, 150⟩, ⟨some 290, 230⟩, ⟨some 450, 360⟩, ⟨some 700, 560⟩, ⟨some 1100, 880⟩, ⟨some 1700, 1400⟩, ⟨some 2700, 2100⟩, ⟨some 4200, 3300⟩, ⟨none, 5000⟩]

/-- Art. 122k lid 1 en 3: de coëfficiënt bij een vervuilingswaarde per m³: die van de eerste klasse waarvan de bovengrens niet is overschreden. -/
@[artikel "122k" 1, artikel "122k" 3]
def coefficientBij (perM3 : Nat) : Nat := ((klassen.find? fun k => k.boven.all (perM3 ≤ ·)).map (·.coefficient)).getD 0

/-- De tabel van art. 122k lid 3 cijfer voor cijfer: bovengrenzen en coëfficiënten als decimalen achter "0,". Elke klasse is ruwweg anderhalf keer zo zwaar als de vorige. -/
theorem klassen_cijfers : klassen.map (·.boven) = [[0, 0, 1, 3], [0, 0, 2, 0], [0, 0, 3, 1], [0, 0, 4, 8], [0, 0, 7, 5], [0, 1, 2], [0, 1, 8], [0, 2, 9], [0, 4, 5], [0, 7, 0], [1, 1], [1, 7], [2, 7], [4, 2]].map (fun c => some (decimaal c / 1000)) ++ [none] ∧
    klassen.map (·.coefficient) = [[0, 0, 1, 0], [0, 0, 1, 6], [0, 0, 2, 5], [0, 0, 3, 9], [0, 0, 6, 0], [0, 0, 9, 4], [0, 1, 5], [0, 2, 3], [0, 3, 6], [0, 5, 6], [0, 8, 8], [1, 4], [2, 1], [3, 3], [5]].map (decimaal · / 1000) := by decide

/-- **De tabel is geen gemiddelde maar een trap**: elke coëfficiënt ligt binnen zijn eigen klasse, en precies op een bovengrens geldt nog de lagere klasse. Klasse acht hoort bij 0,023. -/
theorem klassen_tabel : klassen.length = 15 ∧ klassen.all (fun k => coefficientBij k.coefficient == k.coefficient) = true ∧ klassen[7]? = some ⟨some 290, 230⟩ ∧ [13, 14, 180, 181, 290, 291, 4200, 4201, 9999].map coefficientBij = [10, 16, 150, 230, 230, 360, 3300, 5000, 5000] := by decide

/-- De gegevens van een bedrijf bij de methode naar ingenomen water (art. 122k lid 1 en 4). -/
@[artikel "122k" 1, artikel "122k" 4]
structure Waterinname where
  /-- A: m³ ingenomen water in het kalenderjaar. -/
  m3 : Nat
  /-- De vervuilingswaarde per m³ die heffingplichtige of ambtenaar doet blijken, in tienduizendsten; `none`: klasse acht. -/
  geblekenPerM3 : Option Nat := none
  /-- Lid 1: het aantal eenheden, in duizendsten, dat aannemelijk is. -/
  aannemelijk : Nat
  /-- Lid 1: het is aan de hand van het ingenomen water te bepalen. -/
  bepaalbaarUitWater : Bool
  /-- Lid 4: op verzoek, en de uitkomst is niet lager dan die van meten. -/
  verzoek : Bool := false
  nietLagerDanMeten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 122k lid 1 en 4: mag met de tabel worden gerekend? Tot en met duizend eenheden, en daarboven op verzoek als het geen lager aantal geeft. -/
@[artikel "122k" 1, artikel "122k" 4]
def Waterinname.tabelMag (w : Waterinname) : Bool := w.bepaalbaarUitWater && (decide (w.aannemelijk ≤ 1000000) || (w.verzoek && w.nietLagerDanMeten))

/-- Art. 122k lid 1: A × B, in duizendsten van een eenheid. Zonder bewijs van iets anders geldt klasse acht. -/
@[artikel "122k" 1]
def Waterinname.eenheden (w : Waterinname) : Nat := w.m3 * (w.geblekenPerM3.map coefficientBij).getD 230 / 10

vereist Waterwet art "7.5" lid 6 voor Waterinname.eenheden omdat "de verontreinigingsheffing gebruikt dezelfde tabel en hetzelfde overgangsrecht"

/-- **Sinds 2026 begint elk bedrijf in klasse acht en moet wie minder vervuilt dat bewijzen.** Duizend kuub is dan 23 eenheden, voor een kantoor in klasse zeven 15 en voor een slachterij in klasse twaalf 140. -/
theorem waterinname_klasseAcht (b v n : Bool) : (Waterinname.mk 1000 none 23000 true false false).eenheden = 23000 ∧ (Waterinname.mk 1000 (some 150) 15000 true false false).eenheden = 15000 ∧ (Waterinname.mk 1000 (some 1500) 140000 true false false).eenheden = 140000 ∧
    (Waterinname.mk 1000 none 1000000 b v n).tabelMag = b ∧ (Waterinname.mk 1000 none 1000001 b v n).tabelMag = (b && (v && n)) ∧ (coefficientBij 230 = 230) := by cases b <;> cases v <;> cases n <;> decide

/-- Art. 122k lid 2: over de bepaling van de vervuilingswaarde per m³ moeten er bij algemene maatregel van bestuur regels zijn; delegeren kan niet. -/
@[artikel "122k" 2]
def art122k_lid2_regelsMogelijk (bijAmvb _krachtensAmvb : Bool) : Bool := bijAmvb

/-- Waarom het aantal eenheden niet te berekenen is (art. 122j). -/
@[artikel "122j"]
structure Schattingsgrond where
  /-- a: meting, bemonstering of analyse ging niet volgens de regels. -/
  metingGebrekkig : Bool
  /-- b: er is niet gemeten, en geen forfait of tabel is toe te passen. -/
  geenAndereMethode : Bool
  /-- c: de tabel had op verzoek gekund, maar het verzoek is in het heffingsjaar niet gedaan. -/
  verzoekVerzuimd : Bool
  deriving DecidableEq, Repr

/-- Art. 122j: mag het aantal worden geschat? -/
@[artikel "122j"]
def Schattingsgrond.mag (s : Schattingsgrond) : Bool := s.metingGebrekkig || s.geenAndereMethode || s.verzoekVerzuimd

/-- Art. 122l: wie nadere regels over de zuiveringsheffing geeft: het algemeen bestuur, bij verordening. -/
@[artikel "122l"]
def nadereRegelsDoor : Orgaan := .algemeenBestuur

/-- Elke grond is genoeg voor een schatting; wie goed meet, wordt niet geschat. De verordening kan het dagelijks bestuur niet overnemen. -/
theorem schatting_gronden (a b c k : Bool) : (Schattingsgrond.mk a b c).mag = (a || b || c) ∧ (Schattingsgrond.mk false false false).mag = false ∧ art110_geldig nadereRegelsDoor true = true ∧ art122k_lid2_regelsMogelijk a k = a := by cases a <;> cases b <;> cases c <;> cases k <;> decide

/-! ## Art. 166: overgangsrecht van 2026 -/

/-- De positie van een bedrijf bij de overgang op 1 januari 2026 (art. 166). -/
@[artikel "166" 1, artikel "166" 2, artikel "166" 3]
structure Overgangsbedrijf where
  /-- Lid 1: zijn vervuilingswaarde per m³ was bepaald volgens art. 2 van het Besluit vervuilingswaarde ingenomen water 2009. -/
  bepaaldVolgensBesluit2009 : Bool
  /-- Lid 1: de klasse waarin die waarde viel, 1 tot en met 15. -/
  klasse : Nat
  /-- Lid 2: de dag waarop de ambtenaar een individuele coëfficiënt vaststelde. -/
  individueel : Option Dag := none
  /-- Lid 3: de dag waarop door een verandering in het bedrijf een nieuwe coëfficiënt nodig werd. -/
  veranderdeOmstandigheden : Option Dag := none
  deriving DecidableEq, Repr

/-- De inwerkingtreding van art. 166 en het nieuwe art. 122k. -/
@[artikel "166" 1]
def overgang2026 : Datum := ⟨2026, 1, 1⟩

/-- Art. 166: geldt voor dit bedrijf op deze dag nog het oude art. 122k? Ten hoogste tien jaar, voor wie niet in klasse acht zat, tot de individuele vaststelling of een verandering in het bedrijf. -/
@[artikel "166" 1, artikel "166" 2, artikel "166" 3]
def Overgangsbedrijf.oudRecht (b : Overgangsbedrijf) (dag : Dag) : Bool :=
  b.bepaaldVolgensBesluit2009 && b.klasse != 8 && decide (overgang2026.nr ≤ dag) && decide (dag < Kalender.jarenLater overgang2026.nr 10) && !b.individueel.any (· ≤ dag) && !b.veranderdeOmstandigheden.any (· ≤ dag)

/-- **Wie voor 2026 al in een andere klasse zat, houdt die hooguit tot 2036**, en is haar kwijt zodra het bedrijf verandert. Een nieuw bedrijf valt meteen onder de nieuwe regels. -/
theorem overgang_elkeEis (b : Bool) : let d (j m g : Nat) := Datum.nr ⟨j, m, g⟩
    (Overgangsbedrijf.mk b 5 none none).oudRecht (d 2026 12 26) = b ∧ (Overgangsbedrijf.mk true 8 none none).oudRecht (d 2026 12 26) = false ∧ (Overgangsbedrijf.mk true 5 none none).oudRecht (d 2035 12 31) = true ∧ (Overgangsbedrijf.mk true 5 none none).oudRecht (d 2036 1 1) = false ∧
    (Overgangsbedrijf.mk true 5 (some (d 2028 1 1)) none).oudRecht (d 2028 1 1) = false ∧ (Overgangsbedrijf.mk true 5 (some (d 2028 1 1)) none).oudRecht (d 2027 12 31) = true ∧ (Overgangsbedrijf.mk true 5 none (some (d 2027 6 1))).oudRecht (d 2027 6 1) = false ∧
    (Overgangsbedrijf.mk true 5 none (some (d 2027 6 1))).oudRecht (d 2027 5 31) = true ∧ (Overgangsbedrijf.mk true 5 none none).oudRecht (d 2025 12 31) = false := by cases b <;> decide +kernel

end Wetgeving.Waterschapswet
