import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 3, titel 4, afdeling 3: verkrijging en verlies door verjaring (art. 3:99–3:106)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Er zijn twee wegen: na drie of tien jaar bezit te goeder trouw (art. 3:99), of als de vordering van de rechthebbende is verjaard, meestal na twintig jaar, ook te kwader trouw (art. 3:105). De tweede rekent met `Bezitsaanspraak`: een `Vordering` uit `Verjaring.lean`, of een uitspraak waarbij de eis is toegewezen.
Steeds geeft de definitie de laatste dag van de termijn; de verkrijging volgt als die dag voorbij is.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Te goeder trouw (art. 3:99 en 3:101–3:104) -/

/-- Art. 3:99 lid 1: drie jaar voor rechten op roerende zaken en voor rechten aan toonder of order, tien jaar voor andere goederen. Voor een beperkt recht of aandeel telt het goed waar het op rust ("rechten op"). -/
@[artikel "3:99" 1]
def art3_99_jaren (g : Goed) : Nat := if g.kern.roerendOfToonder then 3 else 10

/-- Een verlies van het bezit, met de terugkeer als die er kwam (art. 3:103 en 3:105 lid 2). -/
@[artikel "3:103", artikel "3:105" 2]
structure Bezitsonderbreking where
  onvrijwillig : Bool := true
  verlorenOp : Dag
  /-- De dag waarop hij het bezit terugkreeg; `none`: niet. -/
  terugOp : Option Dag := none
  /-- De dag waarop hij een rechtsvordering tot terugverkrijging instelde. -/
  vorderingIngesteldOp : Option Dag := none
  /-- Hij kreeg het bezit terug uit hoofde van die vordering, en niet doordat de ander het uit zichzelf teruggaf. -/
  terugDoorVordering : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:103 en 3:105 lid 2: onvrijwillig verlies telt niet als het bezit binnen het jaar terug is, of terugkomt door een vordering die binnen het jaar is ingesteld. -/
@[artikel "3:103", artikel "3:105" 2]
def Bezitsonderbreking.teltNiet (o : Bezitsonderbreking) : Bool :=
  o.onvrijwillig && o.terugOp.any fun terug => decide (terug ≤ jarenLater o.verlorenOp 1) || (o.terugDoorVordering && o.vorderingIngesteldOp.any (· ≤ jarenLater o.verlorenOp 1))

/-- **Een eis die wordt afgewezen, redt de verjaring niet, ook al geeft de vinder de fiets later uit zichzelf terug** (art. 3:103). Verloren op 1 maart 2020: terug op 1 maart 2021 is op tijd, een dag later niet, tenzij door een eis die uiterlijk op 1 maart 2021 is ingesteld. Wie zijn bezit vrijwillig opgaf of het nooit terugkreeg, is het kwijt. -/
theorem art3_103_terug : let o (terug : Datum) (eis : Option Datum) (erdoor : Bool) : Bezitsonderbreking := { verlorenOp := Datum.nr ⟨2020, 3, 1⟩, terugOp := some terug.nr, vorderingIngesteldOp := eis.map (·.nr), terugDoorVordering := erdoor }
    (o ⟨2021, 3, 1⟩ none false).teltNiet = true ∧ (o ⟨2021, 3, 2⟩ none false).teltNiet = false ∧ (o ⟨2023, 3, 1⟩ (some ⟨2020, 6, 1⟩) false).teltNiet = false ∧ (o ⟨2023, 3, 1⟩ (some ⟨2021, 3, 1⟩) true).teltNiet = true ∧ (o ⟨2023, 3, 1⟩ (some ⟨2021, 3, 2⟩) true).teltNiet = false ∧
    { o ⟨2021, 3, 1⟩ none false with onvrijwillig := false }.teltNiet = false ∧ { o ⟨2023, 3, 1⟩ (some ⟨2020, 6, 1⟩) true with terugOp := none }.teltNiet = false := by decide +kernel

/-- Hoe het bezit van deze fase zich verhoudt tot dat van de vorige (art. 3:102). -/
@[artikel "3:102" 1, artikel "3:102" 2]
inductive Bezitsopvolging where
  /-- Lid 1: onder algemene titel, zoals een erfgenaam. -/
  | algemeneTitel
  /-- Lid 2: van de vorige bezitter verkregen, zoals door een koper. -/
  | anderszinsVerkregen
  /-- Zelf in bezit genomen: het eerste bezit, of bezit dat niet van de vorige komt. -/
  | zelfGenomen
  deriving DecidableEq, Repr

/-- Een periode van bezit door één persoon (art. 3:102). -/
@[artikel "3:102" 1, artikel "3:102" 2]
structure Bezitsfase where
  van : Dag
  opvolging : Bezitsopvolging := .zelfGenomen
  /-- Te goeder trouw bij het begin van deze fase. Leeskeuze: art. 3:101 rekent vanaf het begin van het bezit, dus wie pas later te goeder trouw wordt (art. 3:118 lid 2), begint daarmee geen verjaring van art. 3:99. Andere lezing: de termijn loopt dan vanaf die dag. -/
  teGoederTrouw : Bool := true
  /-- Elk verlies van het bezit in deze fase, op volgorde. -/
  onderbrekingen : List Bezitsonderbreking := []
  deriving DecidableEq, Repr

/-- De dag waarop het bezit van deze fase werkelijk ophield: het eerste verlies dat telt. -/
@[artikel "3:99" 1, artikel "3:103"]
def Bezitsfase.verlorenOp (f : Bezitsfase) : Option Dag := (f.onderbrekingen.find? fun o => !o.teltNiet).map (·.verlorenOp)

/-- Art. 3:102 en 3:116: vanaf welk bezit loopt de verjaring in deze fase, als `loopt` bij de voorganger liep? Een opvolger onder algemene titel zet voort wat er liep, ook als er niets liep. Wie het bezit anders verkreeg, zet het voort als hij te goeder trouw is. Wie het zelf nam, begint opnieuw. -/
@[artikel "3:99" 1, artikel "3:102" 1, artikel "3:102" 2]
def Bezitsfase.verjaringVanaf (f : Bezitsfase) (loopt : Option Dag) : Option Dag := match f.opvolging with
  | .algemeneTitel => loopt
  | .anderszinsVerkregen => if f.teGoederTrouw then loopt.or (some f.van) else none
  | .zelfGenomen => if f.teGoederTrouw then some f.van else none

/-- Een onafgebroken verjaring van art. 3:99. -/
@[artikel "3:99" 1]
structure Verjaringsloop where
  /-- Het begin van het bezit. -/
  van : Dag
  /-- De dag waarop zij werd afgebroken; `none`: niet. -/
  afgebrokenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- De verjaringen die achtereenvolgens liepen in een reeks fasen; `loopt`: het begin van wat al liep. -/
@[artikel "3:99" 1, artikel "3:102" 1, artikel "3:102" 2, artikel "3:103"]
def verjaringslopen (loopt : Option Dag := none) : List Bezitsfase → List Verjaringsloop
  | [] => loopt.toList.map ({ van := · })
  | f :: rest =>
    let nu := f.verjaringVanaf loopt
    let eerder := if nu == loopt then [] else loopt.toList.map ({ van := ·, afgebrokenOp := some f.van })
    eerder ++ match f.verlorenOp with
      | none => verjaringslopen nu rest
      | some weg => nu.toList.map ({ van := ·, afgebrokenOp := some weg }) ++ verjaringslopen none rest

/-- Art. 3:99 lid 2: lid 1 geldt niet voor een beschermd cultuurgoed als het bezit begon na de aanwijzing, of terwijl het deel uitmaakte van de openbare collectie of de inventarislijst. `Erfgoedbescherming.goldBijVerlies` toetst voor art. 3:310b hetzelfde op de dag van het verlies.
Leeskeuze: wordt een verjaring voortgezet (art. 3:102), dan telt het begin van het bezit waarmee zij begon. -/
@[artikel "3:99" 2]
def art3_99_uitgesloten (bescherming : Option Erfgoedbescherming) (bezitBegonnen : Dag) : Bool := bescherming.any (·.goldBijVerlies bezitBegonnen)

/-- Art. 3:99 lid 1 en 2 en 3:101: de laatste dag van de termijn; hij begint de dag na het begin van het bezit. Het bezit moet tot en met die dag onafgebroken zijn; verlies van daarna deert niet. `none`: er is langs deze weg geen verkrijging te verwachten.
Stuiting en verlenging van de vordering van de rechthebbende werken door (art. 3:104). Leeskeuze: een verlengingsgrond wordt getoetst aan het einde van deze termijn van drie of tien jaar, want de verkrijgende verjaring wordt "dienovereenkomstig" verlengd. Andere lezing: aan het einde van de termijn van de vordering zelf, meestal twintig jaar, zodat een huwelijk in het tiende jaar niets verlengt. -/
@[artikel "3:99" 1, artikel "3:99" 2, artikel "3:101", artikel "3:104" 1]
def art3_99_laatsteDag (g : Goed) (fasen : List Bezitsfase) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) (bescherming : Option Erfgoedbescherming := none) : Option Dag :=
  (verjaringslopen none fasen).findSome? fun loop =>
    if art3_99_uitgesloten bescherming loop.van then none
    else (verjaringMet (termijnEinde loop.van (art3_99_jaren g)) (art3_99_jaren g) stuitingen verlengingen).filter fun einde => loop.afgebrokenOp.all (einde < ·)

/-- **Een erfgenaam die van niets weet, erft de kwade trouw.** Zijn eigen goede trouw begint geen nieuwe verjaring van art. 3:99; hij moet op de twintig jaar wachten. Een koper te goeder trouw van diezelfde bezitter begint wel. -/
theorem art3_102_erfgenaam (g : Goed) (d e : Dag) : art3_99_laatsteDag g [{ van := d, teGoederTrouw := false }, { van := e, opvolging := .algemeneTitel }] = none ∧
    verjaringslopen none [{ van := d, teGoederTrouw := false }, { van := e, opvolging := .anderszinsVerkregen }] = [{ van := e }] := ⟨rfl, rfl⟩

/-- **Wie van een bezitter te goeder trouw koopt of erft, telt diens jaren mee; wie de strook zelf inneemt, begint opnieuw** (art. 3:102). Vier jaar de een en zes jaar de ander is genoeg voor een huis. Een koper te kwader trouw zet niets voort, een erfgenaam te kwader trouw wel. -/
theorem art3_102_optellen : let na (o : Bezitsopvolging) (goed : Bool) := art3_99_laatsteDag voorbeeldGrond [{ van := Datum.nr ⟨2014, 2, 8⟩ }, { van := Datum.nr ⟨2018, 2, 8⟩, opvolging := o, teGoederTrouw := goed }]
    na .anderszinsVerkregen true = some (Datum.nr ⟨2024, 2, 8⟩) ∧ na .algemeneTitel false = some (Datum.nr ⟨2024, 2, 8⟩) ∧ na .zelfGenomen true = some (Datum.nr ⟨2028, 2, 8⟩) ∧ na .anderszinsVerkregen false = none ∧ na .zelfGenomen false = none := by decide +kernel

/-- **Wie de grond na twee jaar voorgoed kwijtraakt, verkrijgt niets, ook niet als de tien jaar om zijn** (art. 3:99 lid 1). Verlies op de laatste dag, 8 februari 2024, is nog te vroeg; een dag later is hij al rechthebbende. Was het bezit binnen het jaar terug, dan loopt de verjaring door (art. 3:103).
Kwam het te laat terug, dan begint een nieuwe termijn, en een erfgenaam van wie het bezit kwijt was, zet niets voort. -/
theorem art3_99_onafgebroken : let begin_ := Datum.nr ⟨2014, 2, 8⟩; let einde := some (Datum.nr ⟨2024, 2, 8⟩)
    let met (os : List Bezitsonderbreking) (verder : List Bezitsfase) := art3_99_laatsteDag voorbeeldGrond ({ van := begin_, onderbrekingen := os } :: verder)
    let weg (op : Datum) : Bezitsonderbreking := { verlorenOp := op.nr }; let even : Bezitsonderbreking := { verlorenOp := Datum.nr ⟨2016, 1, 1⟩, terugOp := some (Datum.nr ⟨2016, 6, 1⟩) }
    met [weg ⟨2016, 1, 1⟩] [] = none ∧ met [weg ⟨2024, 2, 8⟩] [] = none ∧ met [weg ⟨2024, 2, 9⟩] [] = einde ∧ met [even] [] = einde ∧ met [even, weg ⟨2017, 1, 1⟩] [] = none ∧
    met [weg ⟨2016, 1, 1⟩] [{ van := Datum.nr ⟨2018, 2, 8⟩ }] = some (Datum.nr ⟨2028, 2, 8⟩) ∧ met [weg ⟨2016, 1, 1⟩] [{ van := Datum.nr ⟨2018, 2, 8⟩, opvolging := .algemeneTitel }] = none ∧
    met [] [{ van := Datum.nr ⟨2024, 2, 9⟩, teGoederTrouw := false }] = einde ∧ met [] [{ van := Datum.nr ⟨2024, 2, 8⟩, teGoederTrouw := false }] = none := by decide +kernel

/-- **Bezit dat op 28 februari begint, telt vanaf 1 maart** (art. 3:101): een fiets in bezit sinds 28 februari 2025 is verkregen na 29 februari 2028. -/
theorem art3_101_schrikkeldag : art3_99_laatsteDag voorbeeldFiets [{ van := Datum.nr ⟨2025, 2, 28⟩ }] = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- **Stuit de eigenaar zijn vordering, dan wacht ook de verkrijging** (art. 3:104 lid 1). Bezit van grond sinds 8 februari 2014, een erkenning op 1 februari 2024: vijf jaar erbij. Een huwelijk met de eigenaar houdt de verjaring open. -/
theorem art3_104_lid1_doorwerking : let op := Datum.nr ⟨2024, 2, 1⟩; let fasen : List Bezitsfase := [{ van := Datum.nr ⟨2014, 2, 8⟩ }]
    art3_99_laatsteDag voorbeeldGrond fasen (stuitingenVan false [(op, .erkenning)]) = some (Datum.nr ⟨2029, 2, 1⟩) ∧ art3_99_laatsteDag voorbeeldGrond fasen [] [{ grond := .echtgenotenOfPartners, van := op }] = none := by decide +kernel

/-- **Een museumstuk wordt niet door drie jaar bezit verkregen, maar wel als het de collectie al had verlaten toen het bezit begon** (art. 3:99 lid 2). Bezit sinds 1 maart 2010. Ook een aanwijzing van na het begin van het bezit houdt de verjaring niet tegen. -/
theorem art3_99_lid2_museumstuk : let bezit := Datum.nr ⟨2010, 3, 1⟩; let met (b : Erfgoedbescherming) := art3_99_laatsteDag voorbeeldFiets [{ van := bezit }] [] [] (some b); let om := some (Datum.nr ⟨2013, 3, 1⟩)
    met (.collectieOfInventarislijst (bezit - 9) none) = none ∧ met (.collectieOfInventarislijst (bezit - 9) (some bezit)) = none ∧ met (.collectieOfInventarislijst (bezit - 9) (some (bezit - 1))) = om ∧
    met (.aanwijzing bezit) = none ∧ met (.aanwijzing (bezit + 1)) = om := by decide +kernel

/-- Art. 3:99 lid 3: kan wie door lid 1 verkreeg, dat aan deze eiser tegenwerpen? Niet aan de vorderingen van art. 3:86a lid 1 en 3:86b lid 1; tegenover ieder ander werkt de verkrijging gewoon. De eigenaar van art. 3:86a lid 2 noemt lid 3 niet; hem beschermt lid 2. -/
@[artikel "3:99" 3]
def art3_99_lid3_tegenwerpbaar (verkregen : Bool) (eiser : Cultuurgoedeiser) : Bool := verkregen && match eiser with
  | .eerStaat .. | .unesco _ => !eiser.doorbreektBescherming
  | .eigenaarErfgoedwet _ => true

/-- **Een beeld uit Frankrijk of Peru kan na drie jaar van de bezitter zijn, en toch moet hij het aan die staat teruggeven.** Voldoet de vordering niet aan art. 3:86a lid 1 of 3:86b lid 1, dan niet. Een Nederlandse eigenaar kan de verkrijging wel worden tegengeworpen. Wie niets verkreeg, heeft niets tegen te werpen. -/
theorem art3_99_lid3_perEiser (b : Bool) (e : Cultuurgoedeiser) : art3_99_lid3_tegenwerpbaar true (.eerStaat true true) = false ∧ art3_99_lid3_tegenwerpbaar true (.unesco true) = false ∧ art3_99_lid3_tegenwerpbaar true (.eerStaat true false) = true ∧ art3_99_lid3_tegenwerpbaar true (.unesco false) = true ∧
    art3_99_lid3_tegenwerpbaar true (.eigenaarErfgoedwet b) = true ∧ art3_99_lid3_tegenwerpbaar false e = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

vereist Erfgoedwet art "3.7" voor art3_99_uitgesloten omdat "art. 3:99 lid 2: aanwijzing als beschermd cultuurgoed"
vereist Erfgoedwet art "4.22" lid 2 voor art3_99_uitgesloten omdat "art. 3:99 lid 2: openbare collecties en inventarislijsten"

/-! ## Als de vordering van de rechthebbende verjaart (art. 3:100 en 3:104–3:106) -/

/-- Waarmee de rechthebbende de toestand kan beëindigen. Art. 3:104 lid 2: is zijn eis toegewezen, dan geldt in art. 3:104–3:106 de verjaring van de tenuitvoerlegging van die uitspraak. -/
@[artikel "3:104" 2, artikel "3:105" 1, artikel "3:106"]
inductive Bezitsaanspraak where
  /-- De rechtsvordering: `Vordering.beeindigingBezit`, of voor een cultuurgoed `opeisingCultuurgoed` (art. 3:310b). -/
  | vordering (v : Vordering)
  /-- De uitspraak waarbij de eis is toegewezen. -/
  | toegewezen (u : Tenuitvoerlegging)

/-- De laatste dag van die verjaring, met stuiting en verlenging: voor een vordering volgens art. 3:316–3:321, voor een uitspraak volgens art. 3:325. `none`: er loopt (nog) geen termijn. -/
@[artikel "3:104" 1, artikel "3:104" 2]
def Bezitsaanspraak.laatsteDag (a : Bezitsaanspraak) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag := match a with
  | .vordering v => v.laatsteDag.bind fun einde => verjaringMet einde v.duur stuitingen verlengingen
  | .toegewezen u => u.laatsteDag stuitingen verlengingen

/-- Art. 3:100: wie een nalatenschap in bezit nam, verkrijgt die niet eerder dan nadat de vordering tot opeising is verjaard (art. 3:315: twintig jaar na het overlijden), met haar stuiting en verlenging. `gewoon`: de laatste dag volgens art. 3:99 of 3:105. `none`: er loopt nog geen termijn af. -/
@[artikel "3:100"]
def art3_100_laatsteDag (gewoon : Option Dag) (overlijden : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag :=
  gewoon.bind fun e => ((Bezitsaanspraak.vordering (.nalatenschap overlijden)).laatsteDag stuitingen verlengingen).map (max e)

/-- **Een valse erfgenaam te goeder trouw wordt pas na twintig jaar eigenaar van het huis, niet na tien**, en na een stuiting op 1 juni 2023 pas na 1 juni 2028. Zolang een eis van de echte erfgenaam loopt, gebeurt er niets. Begon zijn bezit pas vijftien jaar na het overlijden, dan moet hij ook de tien jaar volmaken. -/
theorem art3_100_twintig : let dood := Datum.nr ⟨2004, 2, 8⟩; let tien (d : Dag) := art3_99_laatsteDag voorbeeldGrond [{ van := d }]; let op := Datum.nr ⟨2023, 6, 1⟩
    art3_100_laatsteDag (tien dood) dood = some (Datum.nr ⟨2024, 2, 8⟩) ∧ art3_100_laatsteDag (tien dood) dood (stuitingenVan false [(op, .erkenning)]) = some (Datum.nr ⟨2028, 6, 1⟩) ∧ art3_100_laatsteDag (tien dood) dood (stuitingenVan false [(op, .eis .looptNog)]) = none ∧
    art3_100_laatsteDag (tien (Datum.nr ⟨2019, 2, 8⟩)) dood = some (Datum.nr ⟨2029, 2, 8⟩) := by decide +kernel

/-- Art. 3:105 lid 1 en 2: bezit deze persoon het goed op het tijdstip waarop de verjaring wordt voltooid, dus als dag `laatste` om is? Wie het voor dat tijdstip onvrijwillig verloor en het erna op de wijze van lid 2 terugkreeg, wordt als bezitter aangemerkt. -/
@[artikel "3:105" 1, artikel "3:105" 2]
def Bezitsfase.bezitterBijVoltooiing (f : Bezitsfase) (laatste : Dag) : Bool :=
  decide (f.van ≤ laatste) && f.onderbrekingen.all fun o => decide (laatste < o.verlorenOp) || o.terugOp.any (· ≤ laatste) || o.teltNiet

/-- Art. 3:105: is de bezitter op dag `op` rechthebbende? Hij moet het goed bezitten op het tijdstip waarop de verjaring wordt voltooid; goede trouw doet er niet toe. `bezit`: zijn bezit, `none` als hij geen bezitter is. -/
@[artikel "3:105" 1, artikel "3:105" 2]
def art3_105_verkrijgt (laatste : Option Dag) (bezit : Option Bezitsfase) (op : Dag) : Bool := isVerjaard laatste op && laatste.any fun l => bezit.any (·.bezitterBijVoltooiing l)

/-- Het bezit van iemand die het goed vanaf een dag onder zich heeft; `none` als hij het voor een ander houdt (art. 3:107 lid 1). -/
@[artikel "3:107" 1, artikel "3:105" 1]
def Houdfeiten.bezit (h : Houdfeiten) (f : Bezitsfase) : Option Bezitsfase := if h.voorZichzelf then some f else none

/-- **Wie bewust een strook grond van de buren inpikt, is na twintig jaar eigenaar.** Bezit sinds 8 februari 2004 is op 9 februari 2024 genoeg, een dag later begonnen niet. -/
theorem art3_105_landje : let na (begin_ : Datum) := art3_105_verkrijgt (Bezitsaanspraak.vordering (.beeindigingBezit begin_.nr)).laatsteDag (some { van := begin_.nr, teGoederTrouw := false }) (Datum.nr ⟨2024, 2, 9⟩)
    na ⟨2004, 2, 8⟩ = true ∧ na ⟨2004, 2, 9⟩ = false := by decide +kernel

/-- **Wie een onrechtmatige toestand later tot bezit maakt, wordt eerder eigenaar dan twintig jaar na het begin van dat bezit** (art. 3:314 lid 2). De toestand kon vanaf 8 februari 2000 worden bestreden, het bezit begon op 8 februari 2005. -/
theorem art3_105_voortzetting : let bezit := Datum.nr ⟨2005, 2, 8⟩; let na (toestand : Option Dag) := art3_105_verkrijgt (Bezitsaanspraak.vordering (.beeindigingBezit bezit toestand)).laatsteDag (some { van := bezit }) (Datum.nr ⟨2020, 2, 9⟩)
    na (some (Datum.nr ⟨2000, 2, 8⟩)) = true ∧ na none = false := by decide +kernel

/-- **Wie het goed kwijt is als de twintig jaar om zijn, krijgt niets, tenzij hij het op tijd terughaalt** (art. 3:105 lid 2). De termijn eindigt met dag 5000. Verloren op dag 4900: terug op dag 5000 of binnen het jaar is goed, twee jaar later alleen door een eis van binnen het jaar.
Verlies op dag 5001 deert niet meer, op dag 5000 wel. Wie op dag 5000 nog bezitter wordt, is op tijd, een dag later niet. Een verlies van lang geleden dat voor het einde is goedgemaakt, telt niet, hoe lang het ook duurde. -/
theorem art3_105_lid2_terug : let krijgt (os : List Bezitsonderbreking) := art3_105_verkrijgt (some 5000) (some { van := 100, onderbrekingen := os }) 9999
    krijgt [] = true ∧ krijgt [{ verlorenOp := 4900 }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5000, onvrijwillig := false }] = true ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5001, onvrijwillig := false }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5100 }] = true ∧
    krijgt [{ verlorenOp := 4900, terugOp := some 5700 }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5700, vorderingIngesteldOp := some 5000 }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5700, vorderingIngesteldOp := some 5000, terugDoorVordering := true }] = true ∧
    krijgt [{ verlorenOp := 5000 }] = false ∧ krijgt [{ verlorenOp := 5001 }] = true ∧ krijgt [{ verlorenOp := 1000, terugOp := some 3000 }, { verlorenOp := 4900 }] = false ∧ krijgt [{ verlorenOp := 1000, terugOp := some 3000 }] = true ∧
    art3_105_verkrijgt (some 5000) (some { van := 5000 }) 9999 = true ∧ art3_105_verkrijgt (some 5000) (some { van := 5001 }) 9999 = false ∧ art3_105_verkrijgt none (some { van := 100 }) 9999 = false := by decide +kernel

/-- **Een dief van een beschermd schilderij wordt pas na dertig jaar eigenaar** (art. 3:105 met 3:310b), van een gewone fiets na twintig. Bezit sinds 1 januari 2000, de eigenaar weet niet waar het is: de laatste dag is 31 december 2029. -/
theorem art3_105_cultuurgoed : let weg := Datum.nr ⟨2000, 1, 1⟩; let tot (b : Option Erfgoedbescherming) := (Bezitsaanspraak.vordering (opeisingCultuurgoed b weg none weg)).laatsteDag
    tot (some (.aanwijzing (weg - 1))) = some (Datum.nr ⟨2029, 12, 31⟩) ∧ tot none = some (Datum.nr ⟨2020, 1, 1⟩) ∧
    art3_105_verkrijgt (tot (some (.aanwijzing (weg - 1)))) (some { van := weg, teGoederTrouw := false }) (Datum.nr ⟨2029, 12, 31⟩) = false ∧ art3_105_verkrijgt (tot (some (.aanwijzing (weg - 1)))) (some { van := weg, teGoederTrouw := false }) (Datum.nr ⟨2030, 1, 1⟩) = true := by decide +kernel

/-- **Een toegewezen eis tot afgifte die niet wordt uitgevoerd, maakt de bezitter alsnog eigenaar**, twintig jaar na de uitspraak (art. 3:104 lid 2). Loopt er nog hoger beroep, dan niet. Een aanmaning op 1 juni 2022 geeft de eigenaar tot en met 1 juni 2027 (art. 3:325). -/
theorem art3_104_lid2_nietUitgevoerd : let u : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2004, 2, 1⟩ }; let brief := Datum.nr ⟨2022, 6, 1⟩; let stuiting : List Stuiting := [⟨brief, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg brief⟩]
    let na (a : Bezitsaanspraak) (ss : List Stuiting) (op : Datum) := art3_105_verkrijgt (a.laatsteDag ss) (some { van := Datum.nr ⟨2000, 1, 1⟩, teGoederTrouw := false }) op.nr
    na (.toegewezen u) [] ⟨2024, 2, 1⟩ = false ∧ na (.toegewezen u) [] ⟨2024, 2, 2⟩ = true ∧ na (.toegewezen { u with aantasting := some { ingesteld := u.uitspraak + 30 } }) [] ⟨2024, 2, 2⟩ = false ∧
    na (.toegewezen u) stuiting ⟨2027, 6, 1⟩ = false ∧ na (.toegewezen u) stuiting ⟨2027, 6, 2⟩ = true := by decide +kernel

/-- **Een huurder wordt nooit eigenaar door verjaring, hoe lang hij er ook woont**: hij houdt voor een ander en bezit dus niet (art. 3:111). Spreekt hij het recht van de verhuurder tegen, dan bezit hij vanaf dan wel. -/
theorem art3_105_huurder (l : Option Dag) (f : Bezitsfase) (op : Dag) : art3_105_verkrijgt l (Houdfeiten.bezit { begonnenAlsHouder := true } f) op = false ∧ Houdfeiten.bezit { begonnenAlsHouder := true, verandering := some .tegenspraak } f = some f := by
  cases l <;> simp [art3_105_verkrijgt, Houdfeiten.bezit, Houdfeiten.voorZichzelf, Titelverandering.voorZichzelf]

/-- **Goede trouw maakt bij roerende zaken zeventien jaar verschil met de vordering van art. 3:306, bij grond tien.** -/
theorem art3_99_verschil (d : Dag) : (Bezitsaanspraak.vordering (.beeindigingBezit d)).laatsteDag = some (termijnEinde d (art3_99_jaren voorbeeldFiets + 17)) ∧ (Bezitsaanspraak.vordering (.beeindigingBezit d)).laatsteDag = some (termijnEinde d (art3_99_jaren voorbeeldGrond + 10)) := ⟨rfl, rfl⟩

/-- **Huur, pacht en bruikleen verjaren in tien jaar, ook die van een fiets**: zij rusten niet op de zaak. Het vruchtgebruik van een fiets rust er wel op en volgt haar drie jaar. -/
theorem art3_99_huur (g : Goed) : art3_99_jaren (.beperktRecht .huur g) = 10 ∧ art3_99_jaren (.beperktRecht .pacht g) = 10 ∧ art3_99_jaren (.beperktRecht .bruikleen g) = 10 ∧
    art3_99_jaren (.beperktRecht .vruchtgebruik voorbeeldFiets) = 3 := ⟨rfl, rfl, rfl, by decide⟩

/-- Art. 3:105 en 3:102 bij opeenvolgende bezitters: elke fase met de dag waarop een niet-rechthebbende bezitter werd (art. 3:314 lid 2). Hoe de een na de ander aan het bezit kwam, maakt niet uit; pas na een verlies dat telt, begint het opnieuw. -/
@[artikel "3:105" 1, artikel "3:314" 2]
def bezitZonderRecht (vanaf : Option Dag := none) : List Bezitsfase → List (Dag × Bezitsfase)
  | [] => []
  | f :: rest => let begin_ := vanaf.getD f.van; (begin_, f) :: bezitZonderRecht (if f.verlorenOp.isSome then none else some begin_) rest

/-- **Ook dieven tellen elkaars jaren op**, want de vordering van de eigenaar loopt door; had hij het goed tussendoor terug, dan niet. -/
theorem art3_105_opvolgers : let eerste_ : Bezitsfase := { van := 10, teGoederTrouw := false }; let kwijt := { eerste_ with onderbrekingen := [{ verlorenOp := 400 }] }; let tweede : Bezitsfase := { van := 900, teGoederTrouw := false }
    bezitZonderRecht none [eerste_, tweede] = [(10, eerste_), (10, tweede)] ∧ bezitZonderRecht none [kwijt, tweede] = [(10, kwijt), (900, tweede)] := by decide +kernel

/-- Art. 3:106: is de vordering van een beperkt gerechtigde tegen de hoofdgerechtigde tot opheffing van een strijdige toestand op dag `op` verjaard, dan is zijn recht teniet voor zover die toestand de uitoefening belette. Is zijn eis toegewezen, dan telt de verjaring van de tenuitvoerlegging (art. 3:104 lid 2). Delen in willekeurige eenheden. -/
@[artikel "3:106"]
def art3_106_resterend (omvangRecht belet : Nat) (aanspraak : Bezitsaanspraak) (op : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Nat :=
  if isVerjaard (aanspraak.laatsteDag stuitingen verlengingen) op then omvangRecht - belet else omvangRecht

/-- **Laat de buurman een muur over een deel van het pad twintig jaar staan, dan is het recht van overpad daar weg, en voor de rest niet** (art. 3:106). Een pad van vier meter, een meter versperd sinds 1 maart 2004. Een erkenning in 2023 geeft vijf jaar erbij, en met een vonnis van 1 maart 2010 zijn het twintig jaar vanaf dat vonnis. -/
theorem art3_106_overpad : let muur := Datum.nr ⟨2004, 3, 1⟩; let v := Bezitsaanspraak.vordering (.algemeen muur); let vonnis := Bezitsaanspraak.toegewezen { uitspraak := Datum.nr ⟨2010, 3, 1⟩ }; let na := Datum.nr ⟨2024, 3, 2⟩
    art3_106_resterend 4 1 v (Datum.nr ⟨2024, 3, 1⟩) = 4 ∧ art3_106_resterend 4 1 v na = 3 ∧ art3_106_resterend 4 1 v na (stuitingenVan false [(Datum.nr ⟨2023, 3, 1⟩, .erkenning)]) = 4 ∧
    art3_106_resterend 4 1 vonnis (Datum.nr ⟨2030, 3, 1⟩) = 4 ∧ art3_106_resterend 4 1 vonnis (Datum.nr ⟨2030, 3, 2⟩) = 3 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
