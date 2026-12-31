import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 3, titel 4, afdeling 3: verkrijging en verlies door verjaring (art. 3:99–3:106)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Er zijn twee wegen: na drie of tien jaar bezit te goeder trouw (art. 3:99), of als de vordering van de rechthebbende na twintig jaar is verjaard, ook te kwader trouw (art. 3:105). De tweede leunt op `Vordering.beeindigingBezit` in `Verjaring.lean`. Steeds geeft de definitie de laatste dag van de termijn; de
verkrijging volgt als die dag voorbij is.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Te goeder trouw (art. 3:99–3:103) -/

/-- Art. 3:99 lid 1: drie jaar voor rechten op roerende zaken en voor rechten aan toonder of order, tien jaar voor andere goederen. Voor een beperkt recht of aandeel telt het goed waar het op rust ("rechten op"). -/
@[artikel "3:99" 1]
def art3_99_jaren (g : Goed) : Nat := if g.kern.roerendOfToonder then 3 else 10

/-- Een periode van bezit door één persoon (art. 3:102). -/
@[artikel "3:102" 1, artikel "3:102" 2]
structure Bezitsfase where
  van : Dag
  /-- Onder algemene titel verkregen, zoals door een erfgenaam. -/
  algemeneTitel : Bool := false
  teGoederTrouw : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:102 (en 3:116): vanaf welk bezit loopt de verjaring, na opeenvolgende bezitters? Een opvolger onder algemene titel zet voort wat er liep, ook als er niets liep. Een andere opvolger zet alleen voort als hij te goeder trouw is; is hij dat niet, dan loopt er niets meer. -/
@[artikel "3:99" 1, artikel "3:102" 1, artikel "3:102" 2]
def loopendeVerjaring (fasen : List Bezitsfase) : Option Dag :=
  fasen.foldl (fun loopt f => if f.algemeneTitel then loopt else if f.teGoederTrouw then loopt.or (some f.van) else none) none

/-- Art. 3:99 lid 1 en 3:101: de laatste dag van de verjaringstermijn; hij begint de dag na het begin van het bezit. Stuiting en verlenging van de vordering van de rechthebbende werken door (art. 3:104). `none`: er loopt geen verjaring. -/
@[artikel "3:99" 1, artikel "3:101", artikel "3:104" 1]
def art3_99_laatsteDag (g : Goed) (fasen : List Bezitsfase) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag :=
  (loopendeVerjaring fasen).bind fun b => verjaringMet (termijnEinde b (art3_99_jaren g)) (art3_99_jaren g) stuitingen verlengingen

/-- **Een erfgenaam die van niets weet, erft de kwade trouw.** Zijn eigen goede trouw begint geen nieuwe verjaring van art. 3:99; hij moet op de twintig jaar wachten. Een koper te goeder trouw van diezelfde bezitter begint wel. -/
theorem art3_102_erfgenaam (g : Goed) (d e : Dag) : art3_99_laatsteDag g [{ van := d, teGoederTrouw := false }, { van := e, algemeneTitel := true }] = none ∧
    loopendeVerjaring [{ van := d, teGoederTrouw := false }, { van := e }] = some e := ⟨rfl, rfl⟩

/-- **Twee bezitters te goeder trouw tellen hun jaren op**: vier jaar de een en zes jaar de ander is genoeg voor een huis. -/
theorem art3_102_optellen : (art3_99_laatsteDag voorbeeldGrond [{ van := Datum.nr ⟨2014, 2, 8⟩ }, { van := Datum.nr ⟨2018, 2, 8⟩ }]) = some (Datum.nr ⟨2024, 2, 8⟩) := by decide +kernel

/-- **Bezit dat op 28 februari begint, telt vanaf 1 maart** (art. 3:101): een fiets in bezit sinds 28 februari 2025 is verkregen na 29 februari 2028. -/
theorem art3_101_schrikkeldag : art3_99_laatsteDag voorbeeldFiets [{ van := Datum.nr ⟨2025, 2, 28⟩ }] = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- Of een cultuurgoed onder de Erfgoedwet valt, en sinds wanneer (art. 3:99 lid 2). -/
@[artikel "3:99" 2, artikel "3:99" 3]
def art3_99_uitgesloten (beschermdSinds : Option Dag) (bezitBegonnen : Dag) (vorderingArt86aLid1Of86b : Bool) : Bool := beschermdSinds.any (· ≤ bezitBegonnen) || vorderingArt86aLid1Of86b

/-- **Bescherming van een schilderij ná het begin van het bezit houdt de verjaring niet tegen.** -/
theorem art3_99_laterBeschermd (b s : Dag) (h : b < s) : art3_99_uitgesloten (some s) b false = false := by simp [art3_99_uitgesloten]; omega

vereist Erfgoedwet art "3.7" voor art3_99_uitgesloten omdat "art. 3:99 lid 2: aanwijzing als beschermd cultuurgoed"
vereist Erfgoedwet art "4.22" lid 2 voor art3_99_uitgesloten omdat "art. 3:99 lid 2: openbare collecties en inventarislijsten"

/-- Art. 3:100: wie een nalatenschap in bezit nam, verkrijgt die niet eerder dan nadat de vordering tot opeising is verjaard (art. 3:315: twintig jaar na het overlijden). -/
@[artikel "3:100"]
def art3_100_laatsteDag (gewoon : Dag) (overlijden : Dag) : Dag := (Vordering.nalatenschap overlijden).laatsteDag.elim gewoon (max gewoon)

/-- **Een valse erfgenaam te goeder trouw wordt pas na twintig jaar eigenaar van het huis, niet na tien.** -/
theorem art3_100_twintig : art3_100_laatsteDag (termijnEinde (Datum.nr ⟨2004, 2, 8⟩) 10) (Datum.nr ⟨2004, 2, 8⟩) = Datum.nr ⟨2024, 2, 8⟩ := by decide +kernel

/-- Art. 3:103 en 3:105 lid 2: onvrijwillig verlies van het bezit onderbreekt niet als het bezit binnen een jaar terug is, of door een binnen dat jaar ingestelde vordering terugkomt. -/
@[artikel "3:103", artikel "3:105" 2]
def onderbrekingTeltNiet (onvrijwillig : Bool) (verlorenOp : Dag) (terugOp : Option Dag) (vorderingIngesteldOp : Option Dag := none) : Bool :=
  onvrijwillig && terugOp.isSome && (terugOp.any (· ≤ jarenLater verlorenOp 1) || vorderingIngesteldOp.any (· ≤ jarenLater verlorenOp 1))

/-! ## Als de vordering van de rechthebbende verjaart (art. 3:104–3:106) -/

/-- Art. 3:104 lid 1 en 3:105 lid 1: de laatste dag van de vordering tot beëindiging van het bezit (art. 3:306 met 3:314 lid 2), met stuiting en verlenging. Goede trouw doet er niet toe. `toestandVanaf`: de dag waarop al opheffing kon worden gevorderd van de toestand die dit bezit voortzet; die telt als zij eerder is. -/
@[artikel "3:104" 1, artikel "3:105" 1]
def art3_105_laatsteDag (bezitVanaf : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) (toestandVanaf : Option Dag := none) : Option Dag :=
  let v := Vordering.beeindigingBezit bezitVanaf toestandVanaf
  v.laatsteDag.bind fun l => verjaringMet l v.duur stuitingen verlengingen

/-- Art. 3:104 lid 2: is de eis tot afgifte toegewezen, dan geldt in art. 3:104–3:106 de verjaring van de tenuitvoerlegging (art. 3:324), met haar stuiting en verlenging (art. 3:325). `none`: er loopt nog geen termijn. -/
@[artikel "3:104" 2]
def art3_104_lid2_laatsteDag (u : Tenuitvoerlegging) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag := u.laatsteDag stuitingen verlengingen

/-- Art. 3:105: wordt de bezitter op dag `op` rechthebbende? Hij moet het goed bezitten op het tijdstip waarop de verjaring voltooid wordt. -/
@[artikel "3:105" 1]
def art3_105_verkrijgt (laatste : Option Dag) (bezitBijVoltooiing : Bool) (op : Dag) : Bool := isVerjaard laatste op && bezitBijVoltooiing

/-- **Wie bewust een strook grond van de buren inpikt, is na twintig jaar eigenaar.** Bezit sinds 8 februari 2004 is op 9 februari 2024 genoeg, een dag later begonnen niet. -/
theorem art3_105_landje : art3_105_verkrijgt (art3_105_laatsteDag (Datum.nr ⟨2004, 2, 8⟩)) true (Datum.nr ⟨2024, 2, 9⟩) = true ∧ art3_105_verkrijgt (art3_105_laatsteDag (Datum.nr ⟨2004, 2, 9⟩)) true (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- **Wie een onrechtmatige toestand later tot bezit maakt, wordt eerder eigenaar dan twintig jaar na het begin van dat bezit** (art. 3:314 lid 2). De toestand kon vanaf 8 februari 2000 worden bestreden, het bezit begon op 8 februari 2005. -/
theorem art3_105_voortzetting : art3_105_verkrijgt (art3_105_laatsteDag (Datum.nr ⟨2005, 2, 8⟩) [] [] (some (Datum.nr ⟨2000, 2, 8⟩))) true (Datum.nr ⟨2020, 2, 9⟩) = true ∧ art3_105_verkrijgt (art3_105_laatsteDag (Datum.nr ⟨2005, 2, 8⟩)) true (Datum.nr ⟨2020, 2, 9⟩) = false := by decide +kernel

/-- **Een toegewezen eis tot afgifte die niet wordt uitgevoerd, maakt de bezitter alsnog eigenaar**, twintig jaar na de uitspraak (art. 3:104 lid 2). Loopt er nog hoger beroep, dan niet, en een betekening op 1 maart 2020 geeft de eigenaar vijf jaar erbij. -/
theorem art3_104_lid2_nietUitgevoerd : let u : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2004, 2, 8⟩ }; let op := Datum.nr ⟨2024, 2, 9⟩; let brief := Datum.nr ⟨2020, 3, 1⟩
    art3_105_verkrijgt (art3_104_lid2_laatsteDag u) true op = true ∧ art3_105_verkrijgt (art3_104_lid2_laatsteDag { u with aantasting := some { ingesteld := u.uitspraak + 30 } }) true op = false ∧
    art3_104_lid2_laatsteDag u [⟨brief, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg brief⟩] = some (Datum.nr ⟨2025, 3, 1⟩) := by decide +kernel

/-- **Een huurder wordt nooit eigenaar door verjaring, hoe lang hij er ook woont**: hij houdt voor een ander en bezit dus niet (art. 3:111). -/
theorem art3_105_huurder (l : Option Dag) (op : Dag) : art3_105_verkrijgt l (Houdfeiten.voorZichzelf { begonnenAlsHouder := true }) op = false := by simp [art3_105_verkrijgt, Houdfeiten.voorZichzelf]

/-- **Goede trouw maakt bij roerende zaken zeventien jaar verschil, bij grond tien.** -/
theorem art3_99_verschil : 20 - art3_99_jaren voorbeeldFiets = 17 ∧ 20 - art3_99_jaren voorbeeldGrond = 10 := by decide

/-- **Huur, pacht en bruikleen verjaren in tien jaar, ook die van een fiets**: zij rusten niet op de zaak. Het vruchtgebruik van een fiets rust er wel op en volgt haar drie jaar. -/
theorem art3_99_huur (g : Goed) : art3_99_jaren (.beperktRecht .huur g) = 10 ∧ art3_99_jaren (.beperktRecht .pacht g) = 10 ∧ art3_99_jaren (.beperktRecht .bruikleen g) = 10 ∧
    art3_99_jaren (.beperktRecht .vruchtgebruik voorbeeldFiets) = 3 := ⟨rfl, rfl, rfl, by decide⟩

/-- Art. 3:106: laat een beperkt gerechtigde de hoofdgerechtigde begaan tot zijn vordering is verjaard, dan gaat zijn recht teniet voor zover de toestand de uitoefening belette. Delen in willekeurige eenheden. -/
@[artikel "3:106"]
def art3_106_resterend (omvangRecht belet : Nat) (verjaard : Bool) : Nat := if verjaard then omvangRecht - belet else omvangRecht

end Wetgeving.BurgerlijkWetboek
