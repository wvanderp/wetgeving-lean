import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.Tekens
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H05.Verkeerstekens

/-!
# Binnenvaartpolitiereglement, art. 6.01–6.22: vaarregels

Bron en keuzes: zie `H01/Begrippen`. Art. 6.01a, 6.03a en 6.29a zijn vervallen; art. 6.06 is
"niet overgenomen".

Keuzes:
* Een ontmoeting is een paar schepen (`eerste`, `tweede`). Een voorrangsregel geeft als uitkomst
  wie voorrang verleent, of dat beide naar stuurboord uitwijken; `geenRegel` als het artikel het
  geval niet regelt.
* "zodanig ... dat gevaar voor aanvaring bestaat" is de voorwaarde van elk lid; de functies gaan
  ervan uit dat die vervuld is.
* Art. 6.01 lid 2: een samenstel van uitsluitend kleine schepen en een amfibievoertuig zijn een
  klein schip. **Interpretatie:** een ander samenstel geldt in hoofdstuk 6 als groot motorschip.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Art. 6.01: begrippen -/

/-- Art. 6.01 lid 1 onder a–d: de soorten ontmoeting. -/
@[artikel "6.01" 1]
inductive Ontmoeting where
  /-- a: recht of vrijwel recht tegengestelde koersen. -/
  | tegengesteld
  /-- b: naderen uit meer dan 22°30' achterlijker dan dwars. -/
  | oplopen
  /-- d: kruisende koersen, alle overige. -/
  | kruisen
  deriving DecidableEq, Repr

/-- Art. 6.01 lid 1 onder b en d: de soort ontmoeting naar de peiling van het naderende schip,
in boogminuten vanaf recht vooruit van het andere schip (0–10800, aan één zijde), en de
koershoek tussen beide (0 = gelijk, 10800 = tegengesteld). Onder d: bij twijfel geldt het als
tegengesteld of oplopen. **Interpretatie:** "vrijwel recht tegengesteld" is een koersverschil van
ten hoogste `marge` boogminuten; twijfel is invoer. -/
@[artikel "6.01" 1]
def art6_01_soort (peiling koersverschil marge : Nat) (twijfel : Bool) : Ontmoeting :=
  if 90 * 60 + 22 * 60 + 30 < peiling then .oplopen
  else if 10800 - marge ≤ koersverschil || twijfel then .tegengesteld
  else .kruisen

/-- Een schip dat van recht achteruit nadert, loopt op; een schip dat precies dwars nadert, kruist.
-/
example : art6_01_soort 10800 0 600 false = .oplopen := rfl
example : art6_01_soort 5400 5400 600 false = .kruisen := rfl

/-- Art. 6.01 lid 1 onder f en g: op- en afvarend. -/
@[artikel "6.01" 1]
inductive Vaarrichting where
  /-- Naar de bronnen van de rivier. -/
  | opvarend
  /-- Vanaf de bronnen. -/
  | afvarend
  deriving DecidableEq, Repr

/-- Art. 6.01 lid 1 onder c: voorbijlopen, de manoeuvre die volgt uit oplopen tot de schepen vrij
zijn. Onder e: vertrekkend schip, dat gaat varen na stilliggen of vastvaren. -/
@[artikel "6.01" 1]
def art6_01_vertrekkend (voorheen nu : Toestand) : Bool :=
  !art1_01_D4_varend voorheen && art1_01_D4_varend nu

/-- Een schip in de zin van hoofdstuk 6. -/
inductive Aandrijving where
  | motor | zeil | spierkracht
  deriving DecidableEq, Repr

/-- Een deelnemer aan een ontmoeting. -/
structure Deelnemer where
  groot : Bool
  aandrijving : Aandrijving
  /-- Volgt de stuurboordszijde van het vaarwater. -/
  stuurboordzijde : Bool := false
  /-- Bij een zeilschip: ligt over stuurboordsboeg (wind van stuurboord). -/
  stuurboordsboeg : Bool := false
  /-- Bij kruisende zeilschepen over dezelfde boeg: het loefwaartse schip. -/
  loefwaarts : Bool := false
  /-- Art. 1.01 onder A.5. -/
  snel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6.01 lid 2: een deelnemer bij een vaartuig of samenstel. -/
@[artikel "6.01" 2]
def Deelnemer.van (v : Vaartuig) (samenstelVanKleineSchepen amfibievoertuig : Bool) :
    Deelnemer :=
  { groot := art1_01_A3_grootSchip v && !samenstelVanKleineSchepen && !amfibievoertuig,
    aandrijving := match v.voortbeweging with
      | .zeil => .zeil | .spierkracht => .spierkracht | _ => .motor,
    snel := art1_01_A5_snelSchip v }

/-- De uitkomst van een voorrangsregel. -/
inductive Uitkomst where
  | eersteVerleent
  | tweedeVerleent
  /-- Beide wijken naar stuurboord uit en varen bakboord op bakboord voorbij. -/
  | beideNaarStuurboord
  | geenRegel
  deriving DecidableEq, Repr

def Uitkomst.wissel : Uitkomst → Uitkomst
  | .eersteVerleent => .tweedeVerleent
  | .tweedeVerleent => .eersteVerleent
  | u => u

/-! ## Art. 6.02 en 6.03: snelle schepen en algemene beginselen -/

/-- Art. 6.02: een snel schip verleent voorrang aan andere schepen. -/
@[artikel "6.02"]
def art6_02 (a b : Deelnemer) : Uitkomst :=
  if a.snel && !b.snel then .eersteVerleent
  else if b.snel && !a.snel then .tweedeVerleent
  else .geenRegel

/-- Art. 6.03 lid 1: voorbijvaren en voorbijlopen alleen als het vaarwater voldoende ruimte biedt
(open norm). -/
@[artikel "6.03" 1]
def art6_03_lid1_toegestaan (voldoendeRuimte : Bool) : Bool := voldoendeRuimte

/-- Art. 6.03 lid 4 en 5: wie voorrang verleent, laat tijdig ruimte en verlangt geen koers- of
snelheidswijziging; de ander behoudt koers en snelheid, maar grijpt in als aanvaring door de
eerste alleen niet meer te vermijden is. -/
@[artikel "6.03" 5]
def art6_03_lid5_moetBehouden (krijgtVoorrang aanvaringAlleenNietTeVermijden : Bool) : Bool :=
  krijgtVoorrang && !aanvaringAlleenNietTeVermijden

/-! ## Art. 6.04: tegengestelde koersen, hoofdregel -/

/-- Art. 6.04 lid 3–9: de regel als geen van beide de stuurboordszijde volgt. -/
@[artikel "6.04"]
def art6_04_zonderStuurboordzijde (a b : Deelnemer) : Uitkomst :=
  match a.groot, b.groot with
  -- Lid 3: een klein schip verleent voorrang aan een groot schip.
  | true, false => .tweedeVerleent
  | false, true => .eersteVerleent
  | true, true =>
    match a.aandrijving, b.aandrijving with
    -- Lid 4: twee grote motorschepen, of een groot motorschip en een groot zeilschip.
    | .motor, .motor | .motor, .zeil | .zeil, .motor => .beideNaarStuurboord
    -- Lid 5: twee grote zeilschepen: wie over stuurboordsboeg ligt, verleent voorrang.
    | .zeil, .zeil =>
        if a.stuurboordsboeg && !b.stuurboordsboeg then .eersteVerleent
        else if b.stuurboordsboeg && !a.stuurboordsboeg then .tweedeVerleent
        else .geenRegel
    | _, _ => .geenRegel
  | false, false =>
    match a.aandrijving, b.aandrijving with
    -- Lid 6: twee kleine zeilschepen.
    | .zeil, .zeil =>
        if a.stuurboordsboeg && !b.stuurboordsboeg then .eersteVerleent
        else if b.stuurboordsboeg && !a.stuurboordsboeg then .tweedeVerleent
        else .geenRegel
    -- Lid 7 en 9: twee kleine motorschepen of twee spierkrachtschepen.
    | .motor, .motor | .spierkracht, .spierkracht => .beideNaarStuurboord
    -- Lid 8: het motorschip verleent voorrang aan het andere; spierkracht aan zeil.
    | .motor, _ => .eersteVerleent
    | _, .motor => .tweedeVerleent
    | .spierkracht, .zeil => .eersteVerleent
    | .zeil, .spierkracht => .tweedeVerleent

/-- Art. 6.04 lid 2: wie niet de stuurboordszijde volgt, verleent voorrang aan wie dat wel doet.
Volgen beide de stuurboordszijde, dan varen zij vanzelf bakboord op bakboord voorbij en regelt
het artikel niets. -/
@[artikel "6.04" 2]
def art6_04 (a b : Deelnemer) : Uitkomst :=
  match a.stuurboordzijde, b.stuurboordzijde with
  | true, false => .tweedeVerleent
  | false, true => .eersteVerleent
  | true, true => .geenRegel
  | false, false => art6_04_zonderStuurboordzijde a b

/-- De regel hangt niet af van wie "eerste" heet. -/
theorem art6_04_symmetrisch (a b : Deelnemer) : art6_04 b a = (art6_04 a b).wissel := by
  cases a with | mk ga aa sa ba la na =>
  cases b with | mk gb ab sb bb lb nb =>
  cases sa <;> cases sb <;> cases ga <;> cases gb <;> cases aa <;> cases ab <;>
    cases ba <;> cases bb <;> rfl

/-- Bevinding: art. 6.04 regelt de ontmoeting van een groot motorschip en een groot schip dat
door spierkracht wordt voortbewogen niet (lid 4 noemt alleen motor- en zeilschepen). Een groot
spierkrachtschip bestaat: een roeiboot van 6 m met 13 passagiers is groot (art. 1.01 A.4 onder b).
-/
theorem art6_04_leemte :
    art6_04 { groot := true, aandrijving := .motor } { groot := true, aandrijving := .spierkracht }
      = .geenRegel := rfl

/-- Bevinding: art. 6.02 en 6.04 lid 3 spreken elkaar tegen. Een snel schip (altijd groot) dat
een klein schip ontmoet, moet volgens 6.02 voorrang verlenen; volgens 6.04 lid 3 moet het kleine
schip dat. Art. 6.05 lid 1 sluit het snelle schip voor de Maas en de IJssel uitdrukkelijk uit;
art. 6.04 doet dat niet. Als bijzondere regel gaat 6.02 voor. -/
theorem art6_02_6_04_tegenstrijdig :
    let snel : Deelnemer := { groot := true, aandrijving := .motor, snel := true }
    let klein : Deelnemer := { groot := false, aandrijving := .motor }
    art6_02 snel klein = .eersteVerleent ∧ art6_04 snel klein = .tweedeVerleent := ⟨rfl, rfl⟩

/-- Tegengestelde koersen met art. 6.02 als bijzondere regel. -/
@[artikel "6.02", artikel "6.04"]
def art6_tegengesteld (a b : Deelnemer) : Uitkomst :=
  match art6_02 a b with
  | .geenRegel => art6_04 a b
  | u => u

/-- Een kano verleent voorrang aan een kleine zeilboot, en een kleine motorboot aan de kano
(art. 6.04 lid 8). -/
example : art6_tegengesteld { groot := false, aandrijving := .spierkracht }
    { groot := false, aandrijving := .zeil } = .eersteVerleent := rfl
example : art6_tegengesteld { groot := false, aandrijving := .motor }
    { groot := false, aandrijving := .spierkracht } = .eersteVerleent := rfl

/-! ## Art. 6.04a: afwijking, stuurboord op stuurboord -/

/-- Art. 6.04a lid 2: wanneer een groot schip mag vragen stuurboord op stuurboord voorbij te
varen: als het naar een bestemming aan zijn bakboordszijde wil (vaarwater, haven, laad- of
losplaats, sluis, brug, aanlegplaats, ligplaats) of van een ligplaats aan bakboord vertrekt, en
het zich ervan heeft vergewist dat het veilig kan. Lid 1: niet op de Maas en IJssel van art.
6.05. Art. 10.08 lid 3: niet tegenover een bovenmaats zeegaand schip met de tekens van 10.03. -/
@[artikel "6.04a" 2]
def art6_04a_magVerlangen (groot bestemmingOfVertrekBakboord vergewist maasOfIJssel
    tegenoverBovenmaats : Bool) : Bool :=
  groot && bestemmingOfVertrekBakboord && vergewist && !maasOfIJssel && !tegenoverBovenmaats

/-- Art. 6.04a lid 3 en 6.05 lid 4: het teken dat het verlangen kenbaar maakt, tot het
voorbijvaren heeft plaatsgehad: 's nachts een wit helder rondom flikkerlicht (eventueel met
lichtblauw bord), overdag een lichtblauw bord met wit flikkerlicht. -/
@[artikel "6.04a"]
def art6_04a_teken : Tekens :=
  { nacht := [rondom .wit .helder .flikker], dag := [⟨.lichtblauwBord, .lichtblauw⟩] }

/-- Art. 6.04a lid 4–6: het antwoord van het andere schip. -/
@[artikel "6.04a"]
inductive Art6_04a_Antwoord where
  /-- Lid 4: een groot schip voldoet (en toont zo mogelijk dezelfde tekens). -/
  | voldoet
  /-- Lid 4: een klein schip verleent voorrang aan het grote schip, bij voorkeur door te
  voldoen. -/
  | kleinVerleentVoorrang
  /-- Lid 6: kan niet voldoen, en geeft een reeks zeer korte stoten. -/
  | kanNiet
  deriving DecidableEq, Repr

/-- Art. 6.04a lid 4 en 6: het toegestane antwoord. -/
@[artikel "6.04a"]
def art6_04a_antwoordToegestaan (antwoorderGroot : Bool) : Art6_04a_Antwoord → Bool
  | .voldoet => true
  | .kleinVerleentVoorrang => !antwoorderGroot
  | .kanNiet => true

/-! ## Art. 6.05: Geldersche IJssel en Maas -/

/-- Art. 6.05 lid 1: het gebied, in kilometerraaien. -/
@[artikel "6.05" 1]
inductive Art6_05_Vaarweg where
  /-- Geldersche IJssel van de IJsselkop (kmr. 878,6) tot de stadsbrug Kampen (kmr. 995,5). -/
  | geldersheIJssel (kmr10 : Nat)
  /-- De Maas met aansluitend de Bergsche Maas tot Heusden (kmr. 231). -/
  | maas (kmr10 : Nat)
  | anders
  deriving DecidableEq, Repr

@[artikel "6.05" 1]
def art6_05_lid1_gebied : Art6_05_Vaarweg → Bool
  | .geldersheIJssel k => decide (8786 ≤ k ∧ k ≤ 9955)
  | .maas k => decide (k ≤ 2310)
  | .anders => false

/-- Een deelnemer op de Maas of IJssel. -/
structure RivierDeelnemer where
  d : Deelnemer
  richting : Vaarrichting
  deriving DecidableEq, Repr

/-- Art. 6.05 lid 2–13: wie de weg vrijlaat of voorrang verleent. Lid 1: niet als een van beide
een snel schip is. Lid 2: het opvarende grote schip laat het afvarende schip een geschikte weg
vrij; lid 6: een afvarend groot schip vaart aan de vrijgelaten zijde. Lid 7: een afvarend klein
schip verleent voorrang aan een opvarend groot schip; lid 8: een opvarend klein schip aan een
afvarend groot schip. Lid 9–13: twee kleine schepen als in art. 6.04 lid 2 en 6–9. -/
@[artikel "6.05"]
def art6_05 (a b : RivierDeelnemer) : Uitkomst :=
  if a.d.snel || b.d.snel then .geenRegel
  else match a.d.groot, b.d.groot with
  | true, true =>
      if a.richting == .opvarend && b.richting == .afvarend then .eersteVerleent
      else if b.richting == .opvarend && a.richting == .afvarend then .tweedeVerleent
      else .geenRegel
  | true, false => .tweedeVerleent
  | false, true => .eersteVerleent
  | false, false => art6_04 a.d b.d

/-- Bevinding: op de Maas verleent een opvarend groot schip "voorrang" aan een afvarend groot
schip, maar de opvarende kiest de zijde (lid 3 en 4) en de afvarende moet daaraan gehoorzamen
(lid 6). Het opvarende schip regelt dus de ontmoeting waarin het voorrang moet verlenen. -/
theorem art6_05_opvarend :
    art6_05 ⟨{ groot := true, aandrijving := .motor }, .opvarend⟩
      ⟨{ groot := true, aandrijving := .motor }, .afvarend⟩ = .eersteVerleent := rfl

/-! ## Art. 6.07 en 6.08: engten -/

/-- Art. 6.07 lid 1: een engte is een plaats waar het vaarwater niet voldoende ruimte biedt voor
twee schepen of samenstellen, een vak met teken A.4 of A.4.1, een geopende brug, of een sluis of
stuw die aan beide zijden openstaat met twee groene lichten (E.1). Art. 6.24 lid 1: ook de
doorvaartopening van een brug of stuw zonder ruimte om elkaar te passeren. -/
@[artikel "6.07" 1]
def art6_07_lid1_engte (onvoldoendeRuimte tekenA4 geopendeBrug openSluisMetTweeGroen : Bool) :
    Bool :=
  onvoldoendeRuimte || tekenA4 || geopendeBrug || openSluisMetTweeGroen

/-- Feiten bij een ontmoeting in een engte zonder tekenregeling (art. 6.07 lid 2). -/
structure EngteDeelnemer where
  d : Deelnemer
  /-- Lid 5: vaart voor (met de) stroom. -/
  voorStroom : Bool := false
  /-- Lid 7 en 8 onder a: komt aan stuurboord een hindernis tegen of heeft de binnenbocht aan
  stuurboord. -/
  hindernisOfBinnenbochtStuurboord : Bool := false
  /-- Lid 7 en 8: (zeilschip) heeft de engte bezeild. -/
  bezeild : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6.07 lid 5–8: wie voorrang verleent bij het doorvaren van een engte. -/
@[artikel "6.07"]
def art6_07 (stroom : Bool) (a b : EngteDeelnemer) : Uitkomst :=
  if stroom then
    -- Lid 5: tegen stroom verleent voorrang aan voor stroom.
    if !a.voorStroom && b.voorStroom then .eersteVerleent
    else if !b.voorStroom && a.voorStroom then .tweedeVerleent
    else .geenRegel
  else
  let verleent (x y : EngteDeelnemer) : Bool :=
    match x.d.groot, y.d.groot with
    -- Lid 6: klein voor groot.
    | false, true => true
    | true, false => false
    -- Lid 7: twee grote schepen.
    | true, true =>
      match x.d.aandrijving, y.d.aandrijving with
      | .motor, .zeil => x.hindernisOfBinnenbochtStuurboord || y.bezeild   -- a, b
      | .motor, _ => x.hindernisOfBinnenbochtStuurboord        -- a: tegenover elk groot schip
      | .zeil, _ => !x.bezeild ||                              -- c, d
          (y.d.aandrijving == .zeil && x.bezeild && y.bezeild &&
            x.d.stuurboordsboeg && !y.d.stuurboordsboeg)
      | _, _ => false
    -- Lid 8: twee kleine schepen.
    | false, false =>
      match x.d.aandrijving, y.d.aandrijving with
      | .motor, .motor | .spierkracht, .spierkracht => x.hindernisOfBinnenbochtStuurboord -- a, b
      | .motor, .zeil | .spierkracht, .zeil => y.bezeild                                 -- c
      | .motor, .spierkracht => true                                                     -- d
      | .zeil, _ => !x.bezeild ||                                                        -- e, f
          (y.d.aandrijving == .zeil && x.bezeild && y.bezeild &&
            x.d.stuurboordsboeg && !y.d.stuurboordsboeg)
      | _, _ => false
  match verleent a b, verleent b a with
  | true, false => .eersteVerleent
  | false, true => .tweedeVerleent
  | _, _ => .geenRegel

/-- Bevinding: in een engte zonder stroom regelt art. 6.07 lid 7 onder a de ontmoeting van twee
grote motorschepen alleen als één van beide een hindernis of de binnenbocht aan stuurboord heeft.
Op een recht stuk zonder hindernis is er geen regel, terwijl voorbijvaren in een engte per
definitie niet past. -/
theorem art6_07_rechtStuk :
    art6_07 false ⟨{ groot := true, aandrijving := .motor }, false, false, false⟩
      ⟨{ groot := true, aandrijving := .motor }, false, false, false⟩ = .geenRegel := rfl

/-- **Lid 7 onder a geldt tegenover elk groot schip, ook een zeilschip.** Heeft dat zeilschip de engte niet bezeild, dan moet het volgens onder c
zelf ook voorrang verlenen. Bevinding: beide schepen moeten dan wachten. Lid 8 onder a beperkt de regel wel tot twee motorschepen: bij kleine
schepen verleent alleen het zeilschip voorrang. -/
theorem art6_07_lid7a_zeilschip :
    let motor (groot : Bool) : EngteDeelnemer :=
      { d := { groot := groot, aandrijving := .motor }, hindernisOfBinnenbochtStuurboord := true }
    let zeil (groot : Bool) : EngteDeelnemer := { d := { groot := groot, aandrijving := .zeil } }
    art6_07 false (motor true) (zeil true) = .geenRegel ∧ art6_07 false (motor false) (zeil false) = .tweedeVerleent ∧
      art6_07 false (motor true) { d := { groot := true, aandrijving := .spierkracht } } = .eersteVerleent := ⟨rfl, rfl, rfl⟩

/-- Bevinding: twee kleine zeilschepen die de engte beide niet bezeild hebben, moeten volgens lid
8 onder e elk voorrang verlenen aan de ander. -/
theorem art6_07_wederzijds :
    art6_07 false ⟨{ groot := false, aandrijving := .zeil }, false, false, false⟩
      ⟨{ groot := false, aandrijving := .zeil }, false, false, false⟩ = .geenRegel := rfl

/-- Art. 6.07 lid 3: een engte wordt zonder onnodig oponthoud doorvaren; voorbijlopen is er
verboden. Lid 4: zonder vrij uitzicht een lange stoot voor het binnenvaren (en zo nodig
herhalen). -/
@[artikel "6.07" 3]
def art6_07_lid3_4_overtreding (voorbijlopen onnodigOponthoud uitzichtNietVrij
    langeStootGegeven : Bool) : Bool :=
  voorbijlopen || onnodigOponthoud || (uitzichtNietVrij && !langeStootGegeven)

/-- Art. 6.08: de bevoegde autoriteit die de scheepvaart afwisselend in één richting toelaat,
duidt het verbod aan met A.1 en de toestemming met E.1. -/
@[artikel "6.08"]
def art6_08_mag (tekenA1 tekenE1 : Bool) : Bool := !tekenA1 && tekenE1

/-! ## Art. 6.09–6.11: voorbijlopen -/

/-- Art. 6.09 lid 2: wie het voorbijlopen moet vergemakkelijken. Een groot schip dat door een
groot schip wordt opgelopen, en elk klein schip dat wordt opgelopen. Art. 10.08 lid 2: niet een
schip met de tekens van art. 10.03. -/
@[artikel "6.09" 2]
def art6_09_lid2_moetVergemakkelijken (opgelopeneGroot oploperGroot tekens10_03 : Bool) : Bool :=
  !tekens10_03 && (!opgelopeneGroot || oploperGroot)

/-- Bevinding: een groot schip dat door een klein schip wordt opgelopen, hoeft het voorbijlopen
niet te vergemakkelijken. -/
example : art6_09_lid2_moetVergemakkelijken true false false = false := rfl

/-- Art. 6.10 lid 1: aan welke zijde wordt voorbijgelopen. In beginsel aan bakboord van de
opgelopene; aan stuurboord als daar ruimte is. Lid 2: een zeilschip dat een zeilschip oploopt
(twee grote, of een klein en een willekeurig) loopt zo mogelijk aan loef voorbij. -/
@[artikel "6.10" 1]
inductive Voorbijloopzijde where
  | bakboord | stuurboord | loef
  deriving DecidableEq, Repr

@[artikel "6.10"]
def art6_10_toegestaneZijden (oploper opgelopene : Deelnemer) (ruimteStuurboord loefMogelijk :
    Bool) : List Voorbijloopzijde :=
  let zeilOpZeil := oploper.aandrijving == .zeil && opgelopene.aandrijving == .zeil &&
    ((oploper.groot && opgelopene.groot) || !oploper.groot)
  if zeilOpZeil && loefMogelijk then [.loef]
  else [.bakboord] ++ (if ruimteStuurboord then [.stuurboord] else [])

/-- Art. 6.11: voorbijlopen verboden in een vak met A.2, of met A.4 of A.4.1; met A.3 alleen voor
samenstellen onderling. Het verbod onder b en c (A.3, A.4, A.4.1) geldt niet als een van de
samenstellen een duwstel is van ten hoogste 110 m bij 12 m. -/
@[artikel "6.11"]
def art6_11_verboden (teken : String) (beideSamenstel kleinDuwstelBetrokken : Bool) : Bool :=
  match teken with
  | "A.2" => true
  | "A.3" => beideSamenstel && !kleinDuwstelBetrokken
  | "A.4" | "A.4.1" => !kleinDuwstelBetrokken
  | _ => false

/-- Bevinding: art. 6.11 zegt dat het verbod "in de aanhef en onder b en c" niet geldt bij een
klein duwstel. Bij A.4 (ontmoeten en voorbijlopen verboden, voor iedereen) zou dat betekenen dat
een klein duwstel er wél mag voorbijlopen, terwijl bijlage 7 de uitzondering alleen bij A.3 en
A.4.1 noemt, en art. 6.07 lid 3 in een engte (A.4) voorbijlopen hoe dan ook verbiedt. -/
theorem art6_11_A4_duwstel : art6_11_verboden "A.4" false true = false := rfl

/-! ## Art. 6.12–6.16: voorgeschreven weg, keren, vertrek, havens -/

/-- Art. 6.12: in een vak met B.1–B.4 volgt het schip de aangegeven weg. -/
@[artikel "6.12"]
def art6_12_overtreding (teken : String) (volgtAangegevenWeg : Bool) : Bool :=
  (teken == "B.1" || teken == "B.2" || teken == "B.3" || teken == "B.4") && !volgtAangegevenWeg

/-- Een manoeuvre van art. 6.13 (keren), 6.14 (vertrekken) en 6.16 (havens en nevenvaarwateren
in- of uitvaren). -/
inductive Manoeuvre where
  | keren | vertrekken | havenUitOfIn
  deriving DecidableEq, Repr

/-- Art. 6.13, 6.14 en 6.16 lid 1–4: een groot schip mag medewerking verlangen van een ander schip
(lid 2), een klein schip verleent voorrang aan een groot schip (lid 3) en mag medewerking verlangen
van een ander klein schip (lid 4). Niet voor en tegenover veerponten (6.13 lid 5, 6.14 lid 5, 6.16
lid 11). `true`: de manoeuvrerende mag medewerking verlangen van de ander. -/
@[artikel "6.13"]
def art6_13_magMedewerkingVerlangen (_ : Manoeuvre) (manoeuvrerendGroot anderGroot
    veerpontBetrokken : Bool) : Bool :=
  !veerpontBetrokken && (manoeuvrerendGroot || !anderGroot)

@[artikel "6.13"]
def art6_13_moetVoorrangVerlenen (_ : Manoeuvre) (manoeuvrerendGroot anderGroot
    veerpontBetrokken : Bool) : Bool :=
  !veerpontBetrokken && !manoeuvrerendGroot && anderGroot

/-- Art. 6.13 lid 6 en 7: keren verboden bij A.8; E.8 geeft een plaats om te keren aan. -/
@[artikel "6.13" 6]
def art6_13_lid6_kerenVerboden (teken : String) : Bool := teken == "A.8"

/-- Art. 6.16 lid 5–10: bijzondere regels bij havens en nevenvaarwateren. -/
@[artikel "6.16"]
structure Art6_16_Feiten where
  /-- Lid 5: binnenvaren van een lateraal gemarkeerd hoofdvaarwater, niet vanuit een lateraal
  gemarkeerd nevenvaarwater. -/
  binnenvarenLateraalHoofdvaarwater : Bool := false
  /-- Lid 5: de ander volgt in dat hoofdvaarwater de stuurboordszijde. -/
  anderVolgtStuurboordzijde : Bool := false
  /-- Lid 6 en 7: tegen stroom invarend, de ander voor stroom zonder op te draaien. -/
  tegenStroomInvaren : Bool := false
  anderVoorStroomZonderOpdraaien : Bool := false
  /-- Lid 8: bij de uitmonding staat B.9. -/
  tekenB9 : Bool := false
  komtUitHaven : Bool := false
  /-- Lid 11: een van beide is een veerpont; dan geldt het hele artikel niet. -/
  veerpontBetrokken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6.16 lid 5–8: het manoeuvrerende schip moet voorrang verlenen. -/
@[artikel "6.16"]
def art6_16_moetVoorrangVerlenen (f : Art6_16_Feiten) (manoeuvrerendGroot anderGroot : Bool) :
    Bool :=
  !f.veerpontBetrokken && ((f.binnenvarenLateraalHoofdvaarwater && f.anderVolgtStuurboordzijde) ||
    (f.tegenStroomInvaren && f.anderVoorStroomZonderOpdraaien && (anderGroot || !manoeuvrerendGroot)) ||
    (f.tekenB9 && f.komtUitHaven) ||
    art6_13_moetVoorrangVerlenen .havenUitOfIn manoeuvrerendGroot anderGroot false)

/-- Art. 6.16 lid 2 en 4: medewerking verlangen bij het in- of uitvaren. Lid 5 en 8 gelden "in afwijking van" die leden: wie voorrang
moet verlenen, mag geen medewerking verlangen. -/
@[artikel "6.16" 2, artikel "6.16" 4]
def art6_16_magMedewerkingVerlangen (f : Art6_16_Feiten) (manoeuvrerendGroot anderGroot : Bool) : Bool :=
  art6_13_magMedewerkingVerlangen .havenUitOfIn manoeuvrerendGroot anderGroot f.veerpontBetrokken &&
    !art6_16_moetVoorrangVerlenen f manoeuvrerendGroot anderGroot

/-- **Voorrang verlenen of medewerking verlangen: zonder veerpont is het altijd precies een van de twee.** Met een veerpont zegt art. 6.16 niets. -/
theorem art6_16_eenVanBeide (f : Art6_16_Feiten) (g a : Bool) :
    (art6_16_magMedewerkingVerlangen f g a = !art6_16_moetVoorrangVerlenen f g a ↔ f.veerpontBetrokken = false) ∧
      (f.veerpontBetrokken = true → art6_16_magMedewerkingVerlangen f g a = false ∧ art6_16_moetVoorrangVerlenen f g a = false) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, v⟩ := f
  cases v <;> cases g <;> cases a <;>
    simp [art6_16_magMedewerkingVerlangen, art6_16_moetVoorrangVerlenen, art6_13_magMedewerkingVerlangen, art6_13_moetVoorrangVerlenen]

/-- **Teken B.9 draait de verhouding om.** Zonder dat bord verlangt een groot schip dat de haven uitkomt medewerking van een klein schip;
met het bord moet het zelf voorrang verlenen (lid 8). -/
theorem art6_16_lid8_B9 :
    art6_16_magMedewerkingVerlangen { komtUitHaven := true } true false = true ∧
      art6_16_moetVoorrangVerlenen { komtUitHaven := true, tekenB9 := true } true false = true := ⟨rfl, rfl⟩

/-- Lid 6 en 7: wie tegen stroom invaart, wacht op wie met de stroom mee invaart; alleen een groot schip hoeft niet op een klein te wachten. -/
theorem art6_16_lid6_7 (g a : Bool) :
    art6_16_moetVoorrangVerlenen { tegenStroomInvaren := true, anderVoorStroomZonderOpdraaien := true } g a = (!g || a) := by
  cases g <;> cases a <;> rfl

/-- Art. 6.16 lid 9: rode lichten (A.1) met lichtpijl (F.2 onder b) bij de uitmonding verbieden het in- of uitvaren. Lid 10 noemt groene lichten
(E.1) met lichtpijl als toestemming, maar heft een rood licht niet op. -/
@[artikel "6.16" 9, artikel "6.16" 10]
def art6_16_lid9_10_mag (rodeLichtenMetPijl : Bool) : Bool := !rodeLichtenMetPijl

/-! ## Art. 6.17: kruisende koersen -/

/-- Art. 6.17 lid 3–9: kruisen als geen van beide de stuurboordszijde volgt. `vanStuurboord`: het
eerste schip nadert van stuurboord (gezien vanaf het tweede). -/
@[artikel "6.17"]
def art6_17_zonderStuurboordzijde (a b : Deelnemer) (vanStuurboord : Bool) : Uitkomst :=
  let bakboordVerleent := if vanStuurboord then Uitkomst.tweedeVerleent else .eersteVerleent
  let zeilen : Uitkomst :=
    if a.stuurboordsboeg != b.stuurboordsboeg then
      -- a: verschillende boeg: stuurboordsboeg verleent voorrang.
      if a.stuurboordsboeg then .eersteVerleent else .tweedeVerleent
    -- b: dezelfde boeg: de loefwaartse verleent voorrang.
    else if a.loefwaarts && !b.loefwaarts then .eersteVerleent
    else if b.loefwaarts && !a.loefwaarts then .tweedeVerleent
    else .geenRegel
  match a.groot, b.groot with
  | true, false => .tweedeVerleent                                     -- lid 3
  | false, true => .eersteVerleent
  | true, true =>
    match a.aandrijving, b.aandrijving with
    | .motor, .motor | .motor, .zeil | .zeil, .motor => bakboordVerleent   -- lid 4
    | .zeil, .zeil => zeilen                                              -- lid 5
    | _, _ => .geenRegel
  | false, false =>
    match a.aandrijving, b.aandrijving with
    | .zeil, .zeil => zeilen                                              -- lid 6
    | .motor, .motor | .spierkracht, .spierkracht => bakboordVerleent     -- lid 7 en 8
    | .motor, _ => .eersteVerleent                                        -- lid 9
    | _, .motor => .tweedeVerleent
    | .spierkracht, .zeil => .eersteVerleent
    | .zeil, .spierkracht => .tweedeVerleent

/-- Art. 6.17 lid 1 en 2. Lid 1: niet bij keren, vertrekken, de samenkomst van hoofd- en
nevenvaarwater, of een veerpont. Lid 2: wie niet de stuurboordszijde volgt, verleent voorrang. -/
@[artikel "6.17"]
def art6_17 (a b : Deelnemer) (vanStuurboord uitgezonderd : Bool) : Uitkomst :=
  if uitgezonderd then .geenRegel else
  match a.stuurboordzijde, b.stuurboordzijde with
  | true, false => .tweedeVerleent
  | false, true => .eersteVerleent
  | true, true => .geenRegel
  | false, false => art6_17_zonderStuurboordzijde a b vanStuurboord

/-- Bevinding: lid 4 geeft een groot motorschip voorrang boven een groot zeilschip dat van
bakboord nadert, maar ook een groot zeilschip boven een groot motorschip dat van bakboord nadert.
Anders dan op zee (BVA) wijkt een motorschip in de binnenvaart niet uit voor een groot zeilschip.
-/
theorem art6_17_motorVoorZeil :
    art6_17 { groot := true, aandrijving := .zeil } { groot := true, aandrijving := .motor }
      false false = .eersteVerleent := rfl

/-- Lid 5 onder c: een lijwaarts schip over stuurboordsboeg dat niet weet over welke boeg het
loefwaartse schip zeilt, verleent voorrang. -/
@[artikel "6.17" 5]
def art6_17_lid5c (lijwaartsStuurboordsboegOnzeker : Bool) : Bool := lijwaartsStuurboordsboegOnzeker

/-! ## Art. 6.18–6.22 -/

/-- Art. 6.18 lid 2: buiten voorbijlopen en voorbijvaren niet binnen 50 m van een schip met de
tekens van art. 3.14 lid 2 of 3 (twee of drie blauwe). Lid 3: zo mogelijk niet dichter dan
1000 m bij een mijnenveger (art. 3.35). Art. 10.09: 50 m bij de tekens van art. 10.04. -/
@[artikel "6.18" 2]
def art6_18_lid2_overtreding (aantalBlauw : Nat) (afstand : Meter) (voorbijlopenOfVaren : Bool) :
    Bool :=
  decide (2 ≤ aantalBlauw) && decide (afstand < 50) && !voorbijlopenOfVaren

@[artikel "6.18" 3]
def art6_18_lid3_minimaleAfstand : Meter := 1000

/-- Art. 6.18 lid 4: niet langszij komen, vastmaken of in het kielzog meevaren zonder toestemming
van de schipper, behalve schepen van toezicht of opsporing. -/
@[artikel "6.18" 4]
def art6_18_lid4_overtreding (langszijOfKielzog toestemming toezicht : Bool) : Bool :=
  langszijOfKielzog && !toestemming && !toezicht

/-- Art. 6.18 lid 5: geen anker, kabel of ketting laten slepen, behalve bij verplaatsen op een
ligplaats of manoeuvreren, mits niet binnen 100 m van brug, sluis, stuw, veerpont of werkend
drijvend werktuig en niet in een vak met A.6. -/
@[artikel "6.18" 5]
def art6_18_lid5_overtreding (slepen verplaatsenOfManoeuvre : Bool) (afstandKunstwerk : Meter)
    (tekenA6 : Bool) : Bool :=
  slepen && (!verplaatsenOfManoeuvre || decide (afstandKunstwerk < 100) || tekenA6)

/-- Art. 6.18 lid 6: niet zonder voortbeweging met de stroom laten meedrijven. Lid 1: alleen op
gelijke hoogte varen als de ruimte dat zonder hinder toelaat. -/
@[artikel "6.18" 6]
def art6_18_lid6_overtreding (meedrijven voortbewegingInGebruik : Bool) : Bool :=
  meedrijven && !voortbewegingInGebruik

/-- Art. 6.19 lid 1: bij het blijf-weg-sein (ook vanaf de wal, lid 5): richting het gevaar zover
mogelijk weg blijven en zo nodig keren; voorbij het gevaar met zo groot mogelijke snelheid door.
Lid 2: ramen sluiten, vuur doven, niet roken, hulpmotoren af, vonken vermijden. Lid 3: ook voor een
stilliggend schip in de buurt; zo nodig het schip verlaten. Lid 6: de bevoegde autoriteit
inlichten. -/
@[artikel "6.19" 1]
inductive Art6_19_Maatregel where
  | wegblijvenOfKeren | doorvarenMetVolleSnelheid | openingenSluiten | vuurDoven | nietRoken
  | hulpmotorenAf | vonkenVermijden | motorenAfBijLigplaats | schipVerlaten | autoriteitInlichten
  deriving DecidableEq, Repr

@[artikel "6.19"]
def art6_19_maatregelen (gepasseerd stilliggend ligplaatsNemen verlatenNodig : Bool) :
    List Art6_19_Maatregel :=
  (if stilliggend then [] else [if gepasseerd then .doorvarenMetVolleSnelheid else .wegblijvenOfKeren]) ++
  [.openingenSluiten, .vuurDoven, .nietRoken, .hulpmotorenAf, .vonkenVermijden] ++
  (if ligplaatsNemen then [.motorenAfBijLigplaats] else []) ++
  (if stilliggend && verlatenNodig then [.schipVerlaten] else []) ++ [.autoriteitInlichten]

/-- Art. 6.20 lid 1 onder a–e: waar een schip tijdig snelheid vermindert om hinderlijke
waterbeweging te vermijden (niet onder de snelheid voor veilig sturen). Lid 2 en 3: ook bij
schepen met de tekens van art. 3.29 of 3.38, en aan de beschermde zijde van een schip van art.
3.25; daar zover mogelijk wegblijven. -/
@[artikel "6.20" 1]
inductive Art6_20_Plaats where
  | havenmond | gemeerdOfLadendSchip | gebruikelijkeLigplaats | veerpontInDienst | tekenA9
  | tekens3_29of3_38 | beschermdeZijde3_25
  deriving DecidableEq, Repr

@[artikel "6.20"]
def art6_20_snelheidVerminderen (plaatsen : List Art6_20_Plaats) (hinderlijk : Bool) : Bool :=
  hinderlijk || !plaatsen.isEmpty

/-- Art. 6.21 lid 2 en 6.21a lid 5: eisen aan lange of niet kerende schepen en samenstellen
(meer dan 110 m, of voor stroom niet kunnen keren): tijdig zonder keren kunnen stilhouden en
manoeuvreerbaar blijven; bij meer dan 110 m een spreekverbinding met de kop. -/
@[artikel "6.21"]
def art6_21_nageleefd (lengte : Cm) (kanKerenVoorStroom kanStilhouden spreekverbinding :
    Bool) : Bool :=
  (!(11000 < lengte || !kanKerenVoorStroom) || kanStilhouden) &&
    (!decide (11000 < lengte) || spreekverbinding)

/-- Art. 6.21a lid 2–4: duwstellen en gekoppelde samenstellen. Geen sleepdienst (lid 2); een
duwstel bevat alleen duwbakken, behalve langszij van de duwboot met één of twee bakken ervoor
(lid 3); niet met alleen een zeeschipbak zonder kopbak aan de kop, tenzij ontheffing (lid 4). -/
@[artikel "6.21a"]
def art6_21a_overtreding (sleepdienst andereSchepenNietLangszij zeeschipbakZonderKopbak
    ontheffing : Bool) : Bool :=
  sleepdienst || andereSchepenNietLangszij || (zeeschipbakZonderKopbak && !ontheffing)

/-- Art. 6.21b: een duwbak buiten een duwstel alleen verplaatsen als het veilig kan. Art. 6.21c:
een sleep van grote schepen heeft een telefoonverbinding tussen de stuurstellingen; de marifoon
alleen op de kanalen voor verkeer aan boord. -/
@[artikel "6.21c"]
def art6_21c_nageleefd (sleepVanGroteSchepen telefoon marifoonOpBoordkanaal : Bool) : Bool :=
  !sleepVanGroteSchepen || telefoon || marifoonOpBoordkanaal

/-- Art. 6.22 lid 1: stilhouden voor A.1 (gestremd). Lid 2: niet varen bij A.1a, behalve een
klein schip zonder motor. Lid 3: niet langs de rode zijde van een schip van art. 3.25 of 3.34. -/
@[artikel "6.22" 1]
def art6_22_overtreding (tekenA1 voorbijgevaren tekenA1a gevaren kleinZonderMotor
    langsRodeZijde : Bool) : Bool :=
  (tekenA1 && voorbijgevaren) || (tekenA1a && gevaren && !kleinZonderMotor) || langsRodeZijde

end Wetgeving.Binnenvaartpolitiereglement
