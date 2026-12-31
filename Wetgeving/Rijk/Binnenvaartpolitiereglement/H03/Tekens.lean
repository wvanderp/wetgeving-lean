import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.Begrippen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 3 afdeling I en II: optische tekens, varende schepen

Bron en keuzes: zie `H01/Begrippen`. Bijlage 3 bevat schetsen die "slechts een verduidelijkend
karakter" hebben (bijlage 3 onder I.1); zij zijn niet apart gemodelleerd.

Keuzes:
* Een licht is een kleur, een sterkte, een boog van de horizon (art. 3.01a) en een karakter
  (vast, flikkerend of snel flikkerend). Een dagteken is een vorm met een kleur.
* De voorgeschreven tekens van een artikel(lid) zijn een lijst lichten voor 's nachts en een
  lijst dagtekens voor overdag (`Tekens`). Hoogte, plaats en onderlinge afstand staan in de
  docstrings; alleen waar het reglement er een rekenregel voor geeft, zijn ze gemodelleerd.
* Waar het reglement een keuze laat ("helder of gewoon", "hetzij … hetzij"), is dat een
  parameter of een opsomming van de toegestane varianten.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Lichten en dagtekens -/

/-- Art. 3.01a onder a–d: de boog van de horizon waarover een licht schijnt. -/
@[artikel "3.01a"]
inductive Boog where
  /-- Toplicht: 225°, van recht vooruit tot 22°30' achterlijker dan dwars aan beide zijden. -/
  | top
  /-- Boordlicht stuurboord (groen) of bakboord (rood): 112°30' elk. -/
  | boordStuurboord
  | boordBakboord
  /-- Heklicht: 135°, 67°30' aan elke zijde van recht achteruit. -/
  | hek
  /-- Rondom schijnend licht: 360°. -/
  | rondom
  deriving DecidableEq, Repr

/-- De boog in boogminuten. -/
def Boog.minuten : Boog → Nat
  | .top => 225 * 60
  | .boordStuurboord | .boordBakboord => 112 * 60 + 30
  | .hek => 135 * 60
  | .rondom => 360 * 60

/-- Art. 3.01a: de twee boordlichten bestrijken samen precies de boog van het toplicht, en
toplicht en heklicht samen de hele horizon. Een oploper (art. 6.01 lid 1 onder b: meer dan
22°30' achterlijker dan dwars) ziet daardoor alleen het heklicht. -/
theorem art3_01a_bogen :
    Boog.boordStuurboord.minuten + Boog.boordBakboord.minuten = Boog.top.minuten ∧
      Boog.top.minuten + Boog.hek.minuten = Boog.rondom.minuten := by decide

/-- Art. 1.01 onder C.5 en C.6 en art. 3.27–3.28: het karakter van een licht. -/
@[artikel "1.01"]
inductive Karakter where
  | vast | flikker | snelFlikker
  /-- Art. 3.18 onder a en 3.30: een licht waarmee wordt gezwaaid. -/
  | gezwaaid
  deriving DecidableEq, Repr

/-- Een licht. -/
structure Licht where
  kleur : Kleur
  sterkte : Sterkte
  boog : Boog := .rondom
  karakter : Karakter := .vast
  deriving DecidableEq, Repr

/-- Art. 3.01a onder a: toplicht, wit krachtig. -/
@[artikel "3.01a"]
def toplicht : Licht := { kleur := .wit, sterkte := .krachtig, boog := .top }

/-- Art. 3.01a onder b: boordlichten, groen stuurboord en rood bakboord, helder. Waar het
reglement gewone boordlichten toelaat, is de sterkte een parameter. -/
@[artikel "3.01a"]
def boordlichten (s : Sterkte := .helder) : List Licht :=
  [{ kleur := .groen, sterkte := s, boog := .boordStuurboord },
   { kleur := .rood, sterkte := s, boog := .boordBakboord }]

/-- Art. 3.01a onder c: heklicht, wit helder of gewoon. -/
@[artikel "3.01a"]
def heklicht (s : Sterkte := .helder) : Licht := { kleur := .wit, sterkte := s, boog := .hek }

/-- Art. 3.01a onder d: een rondom schijnend licht. -/
@[artikel "3.01a"]
def rondom (k : Kleur) (s : Sterkte) (kar : Karakter := .vast) : Licht :=
  { kleur := k, sterkte := s, karakter := kar }

/-- De vormen van dagtekens (art. 3.03 en 3.04). -/
inductive Vorm where
  | bol | cilinder | kegelPuntBeneden | ruit
  /-- Art. 3.37: twee kegels met de punten tegen elkaar. -/
  | diabolo
  | vlag | bord | wimpel
  /-- Art. 3.25 en 3.29: bovenste helft rood, onderste wit (of twee borden of vlaggen). -/
  | bordRoodWit
  /-- Art. 3.08 lid 3 en 3.09 lid 1 onder b: gele cilinder met zwart-witte banden. -/
  | cilinderMetBanden
  /-- Art. 3.31–3.33 en 3.38: borden of vlaggen met een afbeelding. -/
  | bordVerbodToegang | bordVerbodRoken | bordVerbodLigplaats | seinvlagA | seinvlagB
  | vlagLetterL
  /-- Art. 3.26: een boei met radarreflector. -/
  | boeiMetRadarreflector
  /-- Art. 6.04a lid 3 en 6.05 lid 4: lichtblauw bord met witte rand. -/
  | lichtblauwBord
  deriving DecidableEq, Repr

/-- Een dagteken. -/
structure Dagteken where
  vorm : Vorm
  kleur : Kleur
  deriving DecidableEq, Repr

/-- De tekens die een artikel(lid) voorschrijft. -/
structure Tekens where
  nacht : List Licht := []
  dag : List Dagteken := []
  deriving DecidableEq, Repr

instance : Append Tekens := ⟨fun a b => ⟨a.nacht ++ b.nacht, a.dag ++ b.dag⟩⟩

/-- Het aantal lichten van een kleur. -/
def Tekens.aantalLichten (t : Tekens) (k : Kleur) : Nat := (t.nacht.filter (·.kleur == k)).length

/-! ## Art. 3.01: toepassing -/

/-- Art. 3.01 lid 1–3: de artikelen van dit hoofdstuk (afdeling II en III) die van toepassing
zijn op een object in een toestand. -/
@[artikel "3.01"]
def art3_01_toepasselijk : Object → Toestand → List String
  | .schip _, .varend =>
      ["3.08", "3.09", "3.10", "3.11", "3.12", "3.13", "3.14", "3.15", "3.16", "3.17", "3.18"]
  | .schip _, .tenAnker | .schip _, .gemeerd =>
      ["3.20", "3.21", "3.22", "3.24", "3.25", "3.26"]
  | .drijvendVoorwerp, .varend | .drijvendeInrichting, .varend => ["3.19"]
  | .drijvendVoorwerp, _ | .drijvendeInrichting, _ => ["3.23", "3.26"]
  | .schip _, .vastgevaren => ["3.21", "3.25", "3.26"]

/-- Lid 3: een vastgevaren schip voert dezelfde tekens als een vastgevaren drijvend voorwerp
of drijvende inrichting, plus de bijkomende tekens voor gevaarlijke stoffen. Lid 3 noemt ook
art. 3.23 (drijvende voorwerpen); op een schip is dat zonder inhoud. -/
theorem art3_01_lid3_vastgevaren :
    art3_01_toepasselijk .drijvendVoorwerp .vastgevaren = ["3.23", "3.26"] := rfl

/-- Lid 4: bij slecht zicht moeten de nachtlichten ook overdag worden gevoerd. -/
@[artikel "3.01" 4]
def art3_01_lid4_lichtenVereist (t : Tijdstip) (zichtVereistLichten : Bool) : Bool :=
  art1_01_C1_snachts t || zichtVereistLichten

/-- Lid 5: bij het doorvaren van een brug of ander kunstwerk mogen de tekens zoveel lager als
nodig. Lid 6: wie voor een sluis of beweegbare brug wacht, mag de tekens van een varend schip
blijven voeren. -/
@[artikel "3.01" 6]
def art3_01_lid6_magVarendeTekensHouden (wachtVoorSluisOfBrug : Bool) (t : Toestand) : Bool :=
  art1_01_D3_stilliggend t && wachtVoorSluisOfBrug

/-! ## Art. 3.02–3.07: algemene eisen en verboden tekens -/

/-- Art. 3.02 lid 2: een navigatielantaarn mag worden gebruikt als lantaarnhuis, uitrusting en
lichtbron het keurmerk of certificaat (krachtens art. 1.01 onder C.3° en C.4°) hebben en de
uitstraling, kleur en sterkte aan het reglement voldoen. Lid 3: lichten van een stilliggend schip
zonder motor hoeven daar niet aan te voldoen, maar moeten bij goed zicht ongeveer 1000 m
zichtbaar zijn. -/
@[artikel "3.02" 2]
def art3_02_lantaarnToegestaan (gekeurd uitstralingKleurSterkte stilliggendZonderMotor : Bool)
    (zichtbaarheid : Meter) : Bool :=
  (gekeurd && uitstralingKleurSterkte) || (stilliggendZonderMotor && decide (1000 ≤ zichtbaarheid))

/-- Art. 3.03 lid 3 en 3.04 lid 3: minimummaten in cm van borden, vlaggen, wimpels, cilinders,
bollen, kegels en ruiten. `(hoogte of verticale middellijn, breedte of middellijn)`. -/
@[artikel "3.03" 3]
structure Maten where
  hoogte : Nat
  breedte : Nat
  deriving DecidableEq, Repr

/-- Art. 3.03 lid 3 en 3.04 lid 3: de maten voldoen voor een groot schip. Lid 4 van beide
artikelen staat voor kleine schepen kleinere maten toe, in verhouding tot het schip en met goede
zichtbaarheid (open norm, `kleinEnZichtbaar`). -/
@[artikel "3.03", artikel "3.04"]
def art3_03_04_maten (v : Vorm) (m : Maten) (kleinEnZichtbaar : Bool) : Bool :=
  kleinEnZichtbaar ||
  match v with
  | .vlag | .bord => decide (100 ≤ m.hoogte) && decide (100 ≤ m.breedte)
  | .wimpel => decide (50 ≤ m.hoogte) && decide (100 ≤ m.breedte)
  | .cilinder | .cilinderMetBanden => decide (80 ≤ m.hoogte) && decide (50 ≤ m.breedte)
  | .bol => decide (60 ≤ m.breedte)
  | .kegelPuntBeneden | .diabolo =>
      decide (60 ≤ m.hoogte) && decide (60 ≤ m.breedte) && decide (m.breedte ≤ m.hoogte)
  | .ruit => decide (80 ≤ m.hoogte) && decide (50 ≤ m.breedte) && decide (m.breedte ≤ m.hoogte)
  | .bordVerbodToegang | .bordVerbodRoken =>
      -- Art. 3.31 lid 1 en 3.32 lid 1: doorsnede "ongeveer 0,60 m". Sinds 2025 heten het symbolen en geen borden meer; 3.03 lid 3 geldt dus niet.
      decide (55 ≤ m.breedte ∧ m.breedte ≤ 65)
  | _ => true

/-- Bevinding: art. 3.04 lid 3 onder c eist voor een kegel een hoogte en middellijn van 60 cm
"zodanig dat de middellijn van het grondvlak niet meer is dan de hoogte". De minimumkegel heeft
dus precies even hoge als brede maten; een kegel van 70 cm breed moet ten minste 70 cm hoog zijn.
-/
theorem art3_04_kegel :
    art3_03_04_maten .kegelPuntBeneden ⟨60, 60⟩ false = true ∧
      art3_03_04_maten .kegelPuntBeneden ⟨65, 70⟩ false = false := by decide

/-- Art. 3.03 lid 2 en 3.04 lid 2: niet vervuild en niet verbleekt. -/
@[artikel "3.03" 2]
def art3_03_lid2_staat (vervuild verbleekt : Bool) : Bool := !vervuild && !verbleekt

/-- Art. 3.05 lid 1: geen andere tekens dan die van het reglement, en niet onder andere
omstandigheden. Lid 2: geen tekens die tot verwarring kunnen leiden voor berichten. Art. 3.07:
geen lichten of voorwerpen die tot verwarring leiden of de waarneming bemoeilijken, en geen
verblinding. -/
@[artikel "3.05", artikel "3.07"]
def art3_05_07_overtreding (nietVoorgeschrevenTeken anderOmstandigheden verwarring
    waarneemsbaarheidBemoeilijkt verblinding : Bool) : Bool :=
  nietVoorgeschrevenTeken || anderOmstandigheden || verwarring || waarneemsbaarheidBemoeilijkt ||
    verblinding

/-- Art. 3.06: een noodlicht mag één trap zwakker zijn dan het voorgeschreven licht (krachtig
door helder, helder door gewoon). -/
@[artikel "3.06"]
def art3_06_noodlichtToegestaan (voorgeschreven nood : Sterkte) : Bool :=
  decide (voorgeschreven.rang ≤ nood.rang + 1)

/-- Een gewoon noodlicht voor een krachtig licht is te zwak. -/
theorem art3_06_tweeTrappen : art3_06_noodlichtToegestaan .krachtig .gewoon = false := rfl

/-! ## Art. 3.08: grote motorschepen -/

/-- Art. 3.08 lid 1 onder a, 3.09, 3.10 en 3.11: de minimumhoogte van het (bovenste) toplicht in
cm. 5 m, of 4 m als het schip niet langer is dan 40 m. -/
@[artikel "3.08" 1]
def art3_08_minHoogteToplicht (lengte : Cm) : Cm := if lengte ≤ 4000 then 400 else 500

/-- Art. 3.08 lid 1: alleenvarend groot motorschip 's nachts. Lid 2: een tweede, hoger toplicht
op het achterschip is toegestaan. -/
@[artikel "3.08" 1]
def art3_08_lid1 (tweedeToplicht : Bool := false) : Tekens :=
  { nacht := [toplicht] ++ (if tweedeToplicht then [toplicht] else []) ++ boordlichten ++
      [heklicht] }

/-- Art. 3.08 lid 3: een groot motorschip dat wordt geassisteerd: 's nachts de lichten van lid 1
en 2, overdag een gele bol op ten minste 5 m. Een zeegaand schip mag de bol weglaten. -/
@[artikel "3.08" 3]
def art3_08_lid3 (tweedeToplicht zeegaandZonderBol : Bool) : Tekens :=
  art3_08_lid1 tweedeToplicht ++
    { dag := if zeegaandZonderBol then [] else [⟨.bol, .geel⟩] }

/-- Art. 3.08 lid 4: een snel schip voert dag en nacht bovendien twee gele krachtige rondom
schijnende snelle flikkerlichten boven elkaar (ongeveer 1 m). -/
@[artikel "3.08" 4]
def art3_08_lid4 : List Licht :=
  [rondom .geel .krachtig .snelFlikker, rondom .geel .krachtig .snelFlikker]

/-- Art. 3.08 lid 5 en 3.13 lid 7: wie zeilt en tegelijk de motor gebruikt, voert overdag een
zwarte kegel met de punt naar beneden. -/
@[artikel "3.08" 5]
def art3_08_lid5_motorzeilen : Dagteken := ⟨.kegelPuntBeneden, .zwart⟩

/-- Art. 3.08 lid 6: niet voor een veerpont, een vissersschip of een loodsboot (die hebben eigen
tekens in art. 3.16, 3.37 en 3.36). -/
@[artikel "3.08" 6]
def art3_08_lid6_vanToepassing (v : Vaartuig) (loodsdienst : Bool) : Bool :=
  !art1_01_A14_veerpont v && !art1_01_A13_vissersschip v && !loodsdienst

/-- Een alleenvarend groot motorschip voert 's nachts vier lichten: een wit toplicht, twee
boordlichten en een wit heklicht. -/
theorem art3_08_vierLichten :
    (art3_08_lid1).nacht.length = 4 ∧ (art3_08_lid1).aantalLichten .wit = 2 := by decide

/-! ## Art. 3.09: slepen en assisterende motorschepen -/

/-- Art. 3.09 lid 1 en 2: het motorschip aan de kop van een sleep van grote schepen of een
assisterend motorschip. Het gele licht achter is helder of gewoon (lid 1 onder a, 3°). Lid 2: met meer motorschepen naast elkaar of samen assisterend, drie in
plaats van twee toplichten. -/
@[artikel "3.09" 1]
def art3_09_lid1 (meerMotorschepenNietInKiellinie : Bool) (achter : Sterkte := .helder) : Tekens :=
  { nacht := List.replicate (if meerMotorschepenNietInKiellinie then 3 else 2) toplicht ++
      boordlichten ++ [{ kleur := .geel, sterkte := achter, boog := .hek }],
    dag := [⟨.cilinderMetBanden, .geel⟩] }

/-- Art. 3.09 lid 3: een gesleept groot schip. 's Nachts een wit helder rondom licht (twee bij een
lengte van meer dan 110 m), overdag een gele bol. Bij meer dan twee schepen langszij voeren
alleen de buitenste. Lid 4: de laatste lengte voert bovendien een heklicht. -/
@[artikel "3.09" 3]
def art3_09_lid3_4 (lengteVanDeLengte : Cm) (buitenste laatsteLengte : Bool) : Tekens :=
  if !buitenste then {} else
  { nacht := List.replicate (if 11000 < lengteVanDeLengte then 2 else 1) (rondom .wit .helder) ++
      (if laatsteLengte then [heklicht] else []),
    dag := [⟨.bol, .geel⟩] }

/-- Art. 3.09 lid 5: een gesleept zeegaand schip mag in plaats daarvan boordlichten en een
heklicht voeren; de gele bol mag. -/
@[artikel "3.09" 5]
def art3_09_lid5_zeegaand (metBol : Bool) : Tekens :=
  { nacht := boordlichten ++ [heklicht], dag := if metBol then [⟨.bol, .geel⟩] else [] }

/-- Een sleepboot sleept overdag met een gele cilinder; 's nachts is het gele heklicht het
kenmerk voor wie hem oploopt. -/
theorem art3_09_geelHeklicht : (art3_09_lid1 false).aantalLichten .geel = 1 := by decide

/-! ## Art. 3.10: duwstellen -/

/-- Art. 3.10 lid 1 onder a: drie toplichten in een gelijkzijdige driehoek op het voorste schip,
plus een toplicht op elk ander van voren over de volle breedte zichtbaar schip. Onder b:
boordlichten. Onder c: drie heklichten op de duwboot (geel als het duwstel wordt geassisteerd,
lid 2) en een heklicht op elk ander van achteren zichtbaar schip (bij meer dan twee alleen de
buitenste). -/
@[artikel "3.10" 1]
def art3_10_lid1_2 (andereVoorsteSchepen andereAchtersteSchepen : Nat) (geassisteerd : Bool) :
    Tekens :=
  let hekDuwboot : Licht :=
    { kleur := if geassisteerd then .geel else .wit, sterkte := .helder, boog := .hek }
  { nacht := List.replicate (3 + andereVoorsteSchepen) toplicht ++ boordlichten ++
      List.replicate 3 hekDuwboot ++
      List.replicate (if 2 < andereAchtersteSchepen then 2 else andereAchtersteSchepen) heklicht,
    dag := if geassisteerd then [⟨.bol, .geel⟩] else [] }

/-- Art. 3.10 lid 4 en 3.11 lid 4: een duwstel van ten hoogste 110 m lang en 12 m breed geldt
als één motorschip; een gekoppeld samenstel langer dan 140 m als een duwstel. -/
@[artikel "3.10" 4]
inductive TekenCategorie where
  | motorschip | duwstel | gekoppeld
  deriving DecidableEq, Repr

@[artikel "3.10" 4, artikel "3.11" 4]
def art3_10_11_lid4_categorie (s : Samenstel) (lengte breedte : Cm) : TekenCategorie :=
  match s with
  | .duwstel => if lengte ≤ 11000 && breedte ≤ 1200 then .motorschip else .duwstel
  | .gekoppeld => if 14000 < lengte then .duwstel else .gekoppeld
  | _ => .motorschip

/-- Een klein duwstel (een duwboot met één bak, 85 m) voert de tekens van een motorschip. -/
example : art3_10_11_lid4_categorie .duwstel 8500 1140 = .motorschip := rfl

/-! ## Art. 3.11 en 3.12: gekoppelde samenstellen en grote zeilschepen -/

/-- Art. 3.11 lid 1: gekoppeld samenstel van grote schepen 's nachts: een toplicht op elk schip
(of een wit helder rondom licht op een schip zonder motor), boordlichten aan de buitenzijden en
een heklicht op elk schip. Lid 2: geassisteerd, overdag een gele bol. -/
@[artikel "3.11" 1]
def art3_11 (schepen : Nat) (geassisteerd : Bool) : Tekens :=
  { nacht := List.replicate schepen toplicht ++ boordlichten ++ List.replicate schepen heklicht,
    dag := if geassisteerd then [⟨.bol, .geel⟩] else [] }

/-- Art. 3.12: groot zeilschip 's nachts: boordlichten (mogen gewoon), een heklicht en in de mast
rood boven groen rondom (helder of gewoon). -/
@[artikel "3.12"]
def art3_12 (s : Sterkte) : Tekens :=
  { nacht := boordlichten s ++ [heklicht s, rondom .rood s, rondom .groen s] }

/-- Een groot zeilschip voert geen toplicht: daaraan is het 's nachts te onderscheiden van een
motorschip. -/
theorem art3_12_geenToplicht (s : Sterkte) : ((art3_12 s).nacht.filter (·.boog == .top)) = [] := by
  cases s <;> decide

/-! ## Art. 3.13: kleine schepen -/

/-- Art. 3.13 lid 1: de lichtvoering van een alleenvarend klein motorschip. -/
@[artikel "3.13" 1]
inductive Art3_13_Lid1 where
  /-- Onder a: helder toplicht op de hoogte van en 1 m voor de boordlichten (die gewoon mogen),
  plus heklicht. -/
  | a
  /-- Onder b: toplicht 1 m hoger, boordlichten naast elkaar of in één lantaarn aan de boeg,
  heklicht. -/
  | b
  /-- Onder b, 3°: toplicht en heklicht vervangen door één wit rondom licht. -/
  | bRondom
  deriving DecidableEq, Repr

@[artikel "3.13" 1]
def art3_13_lid1 : Art3_13_Lid1 → Tekens
  | .a | .b => { nacht := [{ toplicht with sterkte := .helder }] ++ boordlichten .gewoon ++
      [heklicht .gewoon] }
  | .bRondom => { nacht := boordlichten .gewoon ++ [rondom .wit .helder] }

/-- Art. 3.13 lid 2: een klein open motorschip korter dan 7 m dat ten hoogste 13 km per uur
haalt, mag volstaan met één wit gewoon rondom licht. -/
@[artikel "3.13" 2]
def art3_13_lid2_vanToepassing (v : Vaartuig) : Bool :=
  art1_01_A4_kleinSchip v && art1_01_A2_motorschip v && v.open_ && decide (v.lengte < 700) &&
    decide (v.maximumSnelheid ≤ kmPerUur 13)

@[artikel "3.13" 2]
def art3_13_lid2 : Tekens := { nacht := [rondom .wit .gewoon] }

/-- Art. 3.13 lid 4: een gesleept of langszij meegevoerd klein schip voert een wit gewoon rondom
licht (niet de bijboot). Lid 6: een klein door spierkracht voortbewogen schip ook. -/
@[artikel "3.13" 4]
def art3_13_lid4_6 : Tekens := { nacht := [rondom .wit .gewoon] }

/-- Art. 3.13 lid 5: een klein zeilschip, drie varianten. -/
@[artikel "3.13" 5]
inductive Art3_13_Lid5 where
  /-- Boordlichten aan de boeg (gewoon mogen) en heklicht achter. -/
  | boegEnHek
  /-- Boordlichten en heklicht in één lantaarn in de top van de mast (driekleurenlicht). -/
  | driekleurenTop
  /-- Korter dan 7 m: een wit gewoon rondom licht; bij naderen van een ander schip met gevaar
  voor aanvaring een tweede wit gewoon licht tonen. -/
  | witRondom
  deriving DecidableEq, Repr

@[artikel "3.13" 5]
def art3_13_lid5_toegestaan (v : Vaartuig) : Art3_13_Lid5 → Bool
  | .witRondom => decide (v.lengte < 700)
  | _ => true

@[artikel "3.13" 5]
def art3_13_lid5 : Art3_13_Lid5 → Tekens
  | .boegEnHek => { nacht := boordlichten .gewoon ++ [heklicht .gewoon] }
  | .driekleurenTop => { nacht := boordlichten .gewoon ++ [heklicht .gewoon] }
  | .witRondom => { nacht := [rondom .wit .gewoon] }

/-- Bevinding: art. 3.13 lid 6 laat een roeiboot volstaan met één wit gewoon rondom licht, ook
als hij 19 m lang is; een kleine motorboot van 7 m die 14 km per uur haalt, moet toplicht,
boordlichten en heklicht voeren. -/
theorem art3_13_roeiboot : art3_13_lid4_6.nacht.length = 1 ∧ (art3_13_lid1 .a).nacht.length = 4 :=
  by decide

/-! ## Art. 3.14: gevaarlijke stoffen -/

/-- Art. 3.14 lid 1–3: de categorie gevaarlijke stoffen (ADN 7.1.5.0 of 7.2.5.0). -/
@[artikel "3.14" 1]
inductive GevaarlijkeStof where
  /-- Lid 1: bepaalde brandbare stoffen: één blauw licht of één blauwe kegel. -/
  | brandbaar
  /-- Lid 2: bepaalde voor de gezondheid schadelijke stoffen: twee. -/
  | schadelijk
  /-- Lid 3: bepaalde ontplofbare stoffen: drie. -/
  | ontplofbaar
  deriving DecidableEq, Repr

/-- Het aantal blauwe lichten of kegels. -/
def GevaarlijkeStof.aantalBlauw : GevaarlijkeStof → Nat
  | .brandbaar => 1 | .schadelijk => 2 | .ontplofbaar => 3

/-- Art. 3.14 lid 6: bij verschillende stoffen alleen de tekens voor de stof met het grootste
aantal blauwe lichten of kegels. -/
@[artikel "3.14" 6]
def art3_14_lid6_aantal (stoffen : List GevaarlijkeStof) : Nat :=
  stoffen.foldl (fun m s => max m s.aantalBlauw) 0

/-- Art. 3.14 lid 1–3, 6 en 8: de bijkomende tekens. De blauwe lichten zijn ten minste zo sterk
als blauwe gewone lichten (lid 8). -/
@[artikel "3.14"]
def art3_14 (stoffen : List GevaarlijkeStof) : Tekens :=
  let n := art3_14_lid6_aantal stoffen
  { nacht := List.replicate n (rondom .blauw .gewoon),
    dag := List.replicate n ⟨.kegelPuntBeneden, .blauw⟩ }

/-- Een schip met brandbare en ontplofbare stoffen voert drie blauwe lichten, niet vier. -/
theorem art3_14_lid6 : (art3_14 [.brandbaar, .ontplofbaar]).aantalLichten .blauw = 3 := by decide

/-- Art. 3.14 lid 4 en 5: in een duwstel of gekoppeld samenstel voert de duwboot (bij twee
duwboten naast elkaar die aan stuurboord) of het voortbewegende schip de tekens, niet de bak
zelf. -/
@[artikel "3.14" 4]
def art3_14_lid4_voerder (s : Option Samenstel) (isDuwbootOfVoortbewegend
    isStuurboordDuwboot tweeDuwbotenNaastElkaar : Bool) : Bool :=
  match s with
  | some .duwstel => isDuwbootOfVoortbewegend && (!tweeDuwbotenNaastElkaar || isStuurboordDuwboot)
  | some .gekoppeld => isDuwbootOfVoortbewegend
  | _ => true

/-- Art. 3.14 lid 7: een schip met een certificaat van goedkeuring volgens ADN 1.16.1.1.1 dat aan de eisen voor een
schip van lid 1 voldoet, mag bij het naderen van een sluis het teken van lid 1 voeren om samen te
worden geschut met een schip dat dat teken moet voeren (zie art. 6.28 lid 11). -/
@[artikel "3.14" 7]
def art3_14_lid7_mag (certificaat voldoetAanEisenLid1 naderenSluisSamenMetLid1Schip : Bool) :
    Bool :=
  certificaat && voldoetAanEisenLid1 && naderenSluisSamenMetLid1Schip

/-! ## Art. 3.15–3.19 -/

/-- Art. 3.15: een varend passagiersschip korter dan 20 m voert overdag een gele ruit, behalve op
vaarwegen die de bevoegde autoriteit heeft aangewezen (lid 2). -/
@[artikel "3.15"]
def art3_15 (v : Vaartuig) (vrijgesteldeVaarweg : Bool) : Tekens :=
  if art1_01_A6_passagiersschip v && decide (v.lengte < 2000) && !vrijgesteldeVaarweg
  then { dag := [⟨.ruit, .geel⟩] } else {}

/-- Art. 3.16 lid 1: een niet-vrijvarende veerpont: wit helder rondom op ten minste 5 m (lager
als de pont niet langer is dan 15 m) en een groen helder rondom 1 m daarboven. Lid 2: de
bovenstroomse ankerschuit of drijver van een pont aan een langskabel een wit helder rondom licht
op ten minste 3 m. Lid 3: een vrijvarende veerpont bovendien boordlichten en heklicht. -/
@[artikel "3.16" 1]
def art3_16 (vrijvarend : Bool) : Tekens :=
  { nacht := [rondom .wit .helder, rondom .groen .helder] ++
      (if vrijvarend then boordlichten ++ [heklicht] else []) }

@[artikel "3.16" 2]
def art3_16_lid2_ankerschuit : Tekens := { nacht := [rondom .wit .helder] }

/-- Art. 3.17: een schip met recht van voorrang dat dat wil gebruiken, voert overdag een rode
wimpel op het voorschip. -/
@[artikel "3.17"]
def art3_17 : Tekens := { dag := [⟨.wimpel, .rood⟩] }

/-- Bevinding: art. 3.17 kent alleen een dagteken. 's Nachts kan een schip met recht van voorrang
dat recht niet kenbaar maken, terwijl art. 6.26 lid 3 onder d en 6.28b lid 2 de voorrang
afhankelijk maken van "de rode wimpel". -/
theorem art3_17_geenNachtteken : art3_17.nacht = [] := rfl

/-- Art. 3.18: een schip dat onmanoeuvreerbaar wordt, toont zo nodig 's nachts een gezwaaid rood
licht (bij een klein schip mag wit) of twee rode gewone rondom lichten, overdag een gezwaaide
rode vlag (of bord) of twee zwarte bollen. Lid 2: dit vervangt of vult aan het sein "Ik kan niet
manoeuvreren" van bijlage 6 onder A. -/
@[artikel "3.18"]
inductive Art3_18_Variant where
  | gezwaaid | vast
  deriving DecidableEq, Repr

@[artikel "3.18"]
def art3_18 (klein : Bool) : Art3_18_Variant → Tekens
  | .gezwaaid => { nacht := [rondom (if klein then .wit else .rood) .gewoon .gezwaaid],
                   dag := [⟨.vlag, .rood⟩] }
  | .vast => { nacht := [rondom .rood .gewoon, rondom .rood .gewoon],
               dag := [⟨.bol, .zwart⟩, ⟨.bol, .zwart⟩] }

/-- Art. 3.19: een varend drijvend voorwerp of drijvende inrichting voert 's nachts witte heldere
rondom lichten in voldoend aantal om de omtrek aan te duiden (`n`, open norm), onverminderd de
voorschriften bij een vergunning voor een bijzonder transport (art. 1.21). -/
@[artikel "3.19"]
def art3_19 (n : Nat) : Tekens := { nacht := List.replicate n (rondom .wit .helder) }

end Wetgeving.Binnenvaartpolitiereglement
