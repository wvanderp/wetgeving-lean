import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnrechtmatigeDaad
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schadevergoeding

/-!
# Burgerlijk Wetboek Boek 6: onrechtmatige daad, algemene bepalingen (art. 6:163–6:168)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Wat onrechtmatig is, staat in `OnrechtmatigeDaad.lean` (art. 6:162). `Dader` beslist over de toerekening aan jonge of zieke daders en `OnrechtmatigeDaad.vergoedingsplicht` telt alle eisen op.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Toerekening aan kinderen en zieken (art. 6:164 en 6:165) -/

/-- Wie de gedraging verrichtte, met wat voor de toerekening telt. -/
@[artikel "6:164", artikel "6:165" 1]
structure Dader where
  geboren : Datum
  /-- Er is schuld, afgezien van zijn leeftijd en van een geestelijke of lichamelijke tekortkoming. -/
  schuld : Bool := true
  /-- De oorzaak komt krachtens de wet of de verkeersopvattingen voor zijn rekening (art. 6:162 lid 3). -/
  voorZijnRekening : Bool := false
  /-- De gedraging is als een doen te beschouwen, niet als een nalaten. -/
  doen : Bool := true
  /-- Zij is verricht onder invloed van een geestelijke of lichamelijke tekortkoming. -/
  tekortkoming : Bool := false
  /-- De tekortkoming neemt de schuld weg (oordeel). Telt alleen bij een nalaten: bij een doen is zij volgens art. 6:165 lid 1 geen beletsel. -/
  neemtSchuldWeg : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:165 lid 1: toerekening, nog zonder te letten op de leeftijd. Bij een doen is de tekortkoming geen beletsel. Over een nalaten zegt de tekst niets: daar beslist het oordeel of zij de schuld wegneemt. -/
@[artikel "6:165" 1]
def Dader.toerekenbaarLosVanLeeftijd (d : Dader) : Bool := art6_162_lid3_toerekenbaar (d.schuld && (!d.tekortkoming || d.doen || !d.neemtSchuldWeg)) d.voorZijnRekening

/-- Art. 6:164: een kind dat nog geen veertien is, kan een gedraging niet als onrechtmatige daad worden toegerekend. -/
@[artikel "6:164", artikel "6:165" 1]
def Dader.toerekenbaar (d : Dader) (op : Datum) : Bool := d.geboren.leeftijdBereikt op 14 && d.toerekenbaarLosVanLeeftijd

/-- **De dag voor zijn veertiende verjaardag betaalt een kind niets, op zijn verjaardag wel.** -/
theorem art6_164_veertien : let d : Dader := { geboren := ⟨2012, 6, 1⟩ }
    d.toerekenbaar ⟨2026, 5, 31⟩ = false ∧ d.toerekenbaar ⟨2026, 6, 1⟩ = true := by decide

/-- **Wie in een psychose iemand slaat, moet de schade vergoeden; wie door die psychose vergeet te waarschuwen niet.** -/
theorem art6_165_psychose (g op : Datum) (h : g.leeftijdBereikt op 14 = true) : ({ geboren := g, tekortkoming := true } : Dader).toerekenbaar op = true ∧
    ({ geboren := g, tekortkoming := true, doen := false } : Dader).toerekenbaar op = false ∧ ({ geboren := g, doen := false } : Dader).toerekenbaar op = true := by
  simp [Dader.toerekenbaar, h, Dader.toerekenbaarLosVanLeeftijd, art6_162_lid3_toerekenbaar]

/-- **Een tekortkoming is bij een nalaten geen vrijbrief.** Wie licht aangeschoten vergeet te waarschuwen, kan nog steeds schuld hebben. Bij een doen maakt dat oordeel niets uit. -/
theorem art6_165_nalaten (g : Datum) (n : Bool) : ({ geboren := g, tekortkoming := true, doen := false, neemtSchuldWeg := n } : Dader).toerekenbaarLosVanLeeftijd = !n ∧
    ({ geboren := g, tekortkoming := true, neemtSchuldWeg := n } : Dader).toerekenbaarLosVanLeeftijd = true := by cases n <;> exact ⟨rfl, rfl⟩

/-- Art. 6:165 lid 2: is ook een derde aansprakelijk wegens onvoldoende toezicht, dan draagt die in de onderlinge verhouding zijn hele aansprakelijkheid. Uitkomst: het deel van de dader en dat van de derde. Zij delen alleen de schade waarvoor beiden aansprakelijk zijn
(art. 6:102 lid 1: "dezelfde schade"); wat daarboven komt, is voor de dader.
Leeskeuze: "de dader" is die van lid 1, die onder invloed van een geestelijke of lichamelijke tekortkoming iets deed. Voor een ander, zoals een gezonde vijftienjarige naast zijn ouder (art. 6:169 lid 2) of wie iets naliet, blijft het bij art. 6:102, met de gewichten van de dader en de
derde. Andere lezing: lid 2 geldt voor elke dader op wie onvoldoende toezicht was. -/
@[artikel "6:165" 2, artikel "6:102" 1]
def art6_165_lid2_onderling (dader : Dader) (schade aansprakelijkheidDerde gewichtDader gewichtDerde : Nat) : List Nat :=
  let samen := min schade aansprakelijkheidDerde
  match art6_102_onderling samen [gewichtDader, gewichtDerde] (if dader.tekortkoming && dader.doen then some [0, samen] else none) with
  | deelDader :: derde => (schade - samen + deelDader) :: derde
  | [] => []

/-- **De instelling die niet oplette, draagt de schade uiteindelijk alleen**, ook al had de patiënt zelf ook moeten betalen. Is zij maar voor een deel aansprakelijk, dan draagt zij dat deel. -/
theorem art6_165_lid2_instelling (d : Dader) (s v w : Nat) : let ziek : Dader := { d with tekortkoming := true, doen := true }
    art6_165_lid2_onderling ziek s s v w = [0, s] ∧ art6_165_lid2_onderling ziek 90000 60000 v w = [30000, 60000] ∧ art6_165_lid2_onderling ziek 90000 100000 v w = [0, 90000] := by
  simp [art6_165_lid2_onderling, art6_102_onderling]

/-- **Een gezonde dader deelt met de toezichthouder naar schuld, maar alleen de schade waarvoor zij allebei aansprakelijk zijn.** Moet de toezichthouder € 100 van de € 900 vergoeden, dan draagt die bij gelijke schuld € 50; is hij nergens voor aansprakelijk, dan niets. Voor wie door een
tekortkoming iets naliet, geldt hetzelfde. -/
theorem art6_165_lid2_gezond (d : Dader) (h : (d.tekortkoming && d.doen) = false) (s a v w : Nat) : art6_165_lid2_onderling d 90000 90000 1 1 = [45000, 45000] ∧ art6_165_lid2_onderling d 90000 10000 1 1 = [85000, 5000] ∧
    art6_165_lid2_onderling d s 0 v w = [s, 0] ∧ art6_165_lid2_onderling d s a v w = [s - min s a + min s a * v / (v + w), min s a * w / (v + w)] := by
  simp [art6_165_lid2_onderling, art6_102_onderling, evenredig, h]

/-! ## De hele vergoedingsplicht (art. 6:163) -/

/-- Een onrechtmatige daad met alles wat art. 6:162–6:165 vragen. -/
@[artikel "6:162" 1, artikel "6:163"]
structure OnrechtmatigeDaad where
  gedraging : Gedraging
  dader : Dader
  op : Datum
  schade : Bool := true
  /-- Art. 6:163: de geschonden norm strekt tot bescherming tegen de schade zoals de benadeelde die leed. -/
  normBeschermtHiertegen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:162 lid 1 en 6:163: moet de dader de schade vergoeden? -/
@[artikel "6:162" 1, artikel "6:163"]
def OnrechtmatigeDaad.vergoedingsplicht (o : OnrechtmatigeDaad) : Bool := art6_162_lid1_schadevergoeding o.gedraging (o.dader.toerekenbaar o.op) o.schade && o.normBeschermtHiertegen

/-- **Een overtreden regel is niet genoeg: hij moet er ook zijn om juist dit te voorkomen.** De tandarts zonder diploma overtreedt de wet, maar die wet beschermt zijn bevoegde concurrent niet tegen omzetverlies. -/
theorem art6_163_relativiteit (d : Dader) (op : Datum) : (OnrechtmatigeDaad.mk { strijdMetWettelijkePlicht := true } d op true false).vergoedingsplicht = false ∧
    (OnrechtmatigeDaad.mk { strijdMetWettelijkePlicht := true } d op true true).vergoedingsplicht = d.toerekenbaar op := by
  simp [OnrechtmatigeDaad.vergoedingsplicht, art6_162_lid1_schadevergoeding, art6_162_lid2_onrechtmatig]

/-- **Zonder schade geen vergoeding, maar een verbod kan wel**: voor een veroordeling volgens art. 3:296 telt dat de gedraging onrechtmatig is en dat de eiser belang bij het verbod heeft (art. 3:303), bijvoorbeeld omdat herhaling dreigt. Dat geldt ook tegen een kind van tien. -/
theorem art6_162_verbodZonderSchuld (g : Gedraging) (d : Dader) (op : Datum) (h : art6_162_lid2_onrechtmatig g = true) (hj : d.geboren.leeftijdBereikt op 14 = false) :
    (∀ belang, art3_296_lid1_veroordeling { verplicht := art6_162_lid2_onrechtmatig g, gevorderdDoorGerechtigde := true, voldoendeBelang := belang } = belang) ∧ (OnrechtmatigeDaad.mk g d op true true).vergoedingsplicht = false := by
  simp [art3_296_lid1_veroordeling, Nakomingsvordering.toewijsbaar, art3_303_komtToe, h, OnrechtmatigeDaad.vergoedingsplicht, art6_162_lid1_schadevergoeding, Dader.toerekenbaar, hj]

/-! ## Naast de regels over bezit (art. 3:121 lid 1 en 3:125 lid 3) -/

/-- Een onrechtmatige daad van de bezitter, met de schade van de rechthebbende in centen. `naInroepen`: gepleegd nadat de rechthebbende zijn recht inriep. -/
@[artikel "3:121" 1, artikel "3:121" 3]
structure Bezittersschade where
  daad : OnrechtmatigeDaad
  schade : Nat
  naInroepen : Bool := false

/-- Art. 3:121 lid 1 en 3: wat de bezitter aan de rechthebbende moet betalen of afgeven, naast het goed zelf: de vruchten, "onverminderd" zijn aansprakelijkheid uit onrechtmatige daad. Vanaf het inroepen geldt dat ook voor de bezitter te goeder trouw.
Leeskeuze: voor schade van daarvoor is de bezitter te goeder trouw niet aansprakelijk, want art. 3:120 noemt die niet. Andere lezing: art. 6:162 geldt ook dan, en toetst zelf of hem iets te verwijten is. -/
@[artikel "3:121" 1, artikel "3:121" 3]
def art3_121_lid1_verschuldigd (r : Bezitsrekening) (teGoederTrouw : Bool) (schades : List Bezittersschade) : Nat :=
  r.afTeGeven teGoederTrouw + ((schades.filter fun s => (!teGoederTrouw || s.naInroepen) && s.daad.vergoedingsplicht).map (·.schade)).sum

/-- **Een dief die de fiets ook nog beschadigt, geeft de vruchten af en betaalt de schade.** Is de schade hem niet toe te rekenen, dan blijft het bij de vruchten.
**Ook wie te goeder trouw is, betaalt voor wat hij beschadigt nadat de eigenaar zijn recht heeft ingeroepen** (art. 3:121 lid 3), maar niet voor wat daarvoor gebeurde. -/
theorem art3_121_lid1_dief : let daad (schuld : Bool) : OnrechtmatigeDaad := { gedraging := { inbreukOpRecht := true }, dader := { geboren := ⟨1990, 1, 1⟩, schuld := schuld }, op := ⟨2024, 3, 1⟩ }
    let r : Bezitsrekening := { vruchtenVoorInroepen := 60, vruchtenNaInroepen := 40 }
    let voor (schuld : Bool) : Bezittersschade := { daad := daad schuld, schade := 400 }; let na (schuld : Bool) : Bezittersschade := { daad := daad schuld, schade := 30, naInroepen := true }
    art3_121_lid1_verschuldigd r false [voor true] = 500 ∧ art3_121_lid1_verschuldigd r false [voor false] = 100 ∧ art3_121_lid1_verschuldigd r false [voor true, na true] = 530 ∧
    art3_121_lid1_verschuldigd r true [voor true] = 40 ∧ art3_121_lid1_verschuldigd r true [voor true, na true] = 70 ∧ art3_121_lid1_verschuldigd r true [na false] = 40 := by decide

/-- Art. 3:125 lid 3: heeft wie zijn bezit of houderschap verloor of gestoord zag, een vordering die slaagt? De bezitsactie van lid 1 en 2 en die uit onrechtmatige daad staan naast elkaar. -/
@[artikel "3:125" 3]
def art3_125_lid3_vordering (b : Bezitsactie) (daad : OnrechtmatigeDaad) : Bool := b.toewijsbaar || daad.vergoedingsplicht

/-- **Na het jaar, en voor een huurder altijd, blijft alleen de vordering uit onrechtmatige daad over** (art. 3:125 lid 3), "indien daartoe gronden zijn". Een bezitter die binnen het jaar komt, heeft die gronden niet nodig. -/
theorem art3_125_lid3_naHetJaar (daad : OnrechtmatigeDaad) (d op : Dag) (h : Kalender.jarenLater d 1 < op) : let teLaat : Bezitsactie := { verliesOp := d, ingesteldOp := op }; let huurder : Bezitsactie := { eiserHadBezit := false, verliesOp := d, ingesteldOp := d }
    teLaat.toewijsbaar = false ∧ art3_125_lid3_vordering teLaat daad = daad.vergoedingsplicht ∧ huurder.toewijsbaar = false ∧ art3_125_lid3_vordering huurder daad = daad.vergoedingsplicht ∧
    ∀ b : Bezitsactie, b.toewijsbaar = true → art3_125_lid3_vordering b daad = true := by
  refine ⟨?_, ?_, by simp [Bezitsactie.toewijsbaar], by simp [art3_125_lid3_vordering, Bezitsactie.toewijsbaar], fun b hb => by simp [art3_125_lid3_vordering, hb]⟩ <;>
    simp [art3_125_lid3_vordering, Bezitsactie.toewijsbaar, Nat.not_le.2 h]

/-! ## Schade door een groep (art. 6:166) -/

/-- Iemand uit de groep (art. 6:166 lid 1). -/
@[artikel "6:166" 1]
structure Groepslid where
  /-- De kans op het aldus toebrengen van schade had hem van zijn gedrag in groepsverband behoren te weerhouden. -/
  hadZichMoetenOnthouden : Bool
  dader : Dader
  deriving DecidableEq, Repr

/-- Art. 6:166 lid 1: is dit lid (hoofdelijk) aansprakelijk als één van de groep onrechtmatig schade toebracht? -/
@[artikel "6:166" 1]
def Groepslid.aansprakelijk (g : Groepslid) (eenLidBrachtSchadeToe : Bool) (op : Datum) : Bool := eenLidBrachtSchadeToe && g.hadZichMoetenOnthouden && g.dader.toerekenbaar op

/-- Art. 6:166 lid 2: onderling dragen zij gelijke delen bij, tenzij de billijkheid een andere verdeling vordert. Elk deel is naar beneden afgerond op hele centen (`evenredig`): van 100 cent over drie draagt ieder er 33, en de wet zegt niet wie de laatste draagt. -/
@[artikel "6:166" 2]
def art6_166_lid2_onderling (schade aantal : Nat) (billijk : Option (List Nat) := none) : List Nat := art6_102_onderling schade (billijk.getD (List.replicate aantal 1))

/-- **Wie meegaat met een groep vechters, betaalt mee, ook als hij zelf niemand raakte.** Het slachtoffer kan bij ieder de hele schade halen; onderling delen zij door vier. Een kind van dertien uit de groep betaalt niet. -/
theorem art6_166_vechtpartij : let lid (g : Datum) : Groepslid := ⟨true, { geboren := g }⟩
    (lid ⟨2005, 1, 1⟩).aansprakelijk true ⟨2026, 1, 1⟩ = true ∧ (lid ⟨2012, 6, 1⟩).aansprakelijk true ⟨2026, 1, 1⟩ = false ∧ (art6_102_verdeling 4 true).map (·.teVorderen 80000 4) = some (80000, 1) ∧
    art6_166_lid2_onderling 80000 4 = [20000, 20000, 20000, 20000] ∧ art6_166_lid2_onderling 80000 2 (some [3, 1]) = [60000, 20000] := by decide

/-! ## Rectificatie (art. 6:167) -/

/-- Een onjuiste of door onvolledigheid misleidende publicatie van feiten (art. 6:167). -/
@[artikel "6:167" 1, artikel "6:167" 2]
structure Publicatie where
  /-- Zij gaat over gegevens van feitelijke aard, niet over een mening. -/
  feitelijk : Bool
  onjuistOfMisleidend : Bool
  /-- Er is aansprakelijkheid volgens deze titel. -/
  aansprakelijk : Bool
  /-- Lid 2: aansprakelijkheid ontbreekt alleen doordat de dader niet wist dat de publicatie onjuist of onvolledig was. -/
  alleenOnbekendheid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:167 lid 1 en 2: kan de rechter een rectificatie bevelen als de ander dat vordert? -/
@[artikel "6:167" 1, artikel "6:167" 2]
def Publicatie.rectificatie (p : Publicatie) : Bool := p.feitelijk && p.onjuistOfMisleidend && (p.aansprakelijk || p.alleenOnbekendheid)

/-- Art. 6:167 lid 3: het deel van de kosten van geding en openbaarmaking dat de rechter de eiser kan laten dragen. Alleen in het geval van lid 2. `deel`: wat de rechter bepaalt. -/
@[artikel "6:167" 3]
def Publicatie.kostenVoorEiser (p : Publicatie) (kosten deel : Nat) : Nat := if !p.aansprakelijk && p.rectificatie then min kosten deel else 0

/-- **Een krant die te goeder trouw een onjuist bericht plaatste, moet het toch rechtzetten, maar de eiser kan de kosten krijgen.** Een mening hoeft niemand te rectificeren. -/
theorem art6_167_krant (k : Nat) : let p : Publicatie := { feitelijk := true, onjuistOfMisleidend := true, aansprakelijk := false, alleenOnbekendheid := true }
    p.rectificatie = true ∧ p.kostenVoorEiser k k = k ∧ ({ p with aansprakelijk := true } : Publicatie).kostenVoorEiser k k = 0 ∧ ({ p with feitelijk := false } : Publicatie).rectificatie = false := by
  simp [Publicatie.rectificatie, Publicatie.kostenVoorEiser]

/-- Art. 6:167 lid 3, tweede zin: wat de eiser en wat de gedaagde van de kosten kan verhalen op iemand die voor de schade door de publicatie aansprakelijk is: ieder het deel dat hij volgens de uitspraak draagt. `aansprakelijkeDerde`: zo iemand is er.
Leeskeuze: ook deze zin gaat alleen over het geval van lid 2, waarmee het lid begint. -/
@[artikel "6:167" 3]
def Publicatie.verhaal (p : Publicatie) (kosten deel : Nat) (aansprakelijkeDerde : Bool) : Nat × Nat :=
  if aansprakelijkeDerde && !p.aansprakelijk && p.rectificatie then (p.kostenVoorEiser kosten deel, kosten - p.kostenVoorEiser kosten deel) else (0, 0)

/-- **Wie de krant bewust verkeerd inlichtte, draait uiteindelijk op voor alle kosten**, hoe de rechter ze ook tussen de krant en de eiser verdeelde. Is er niemand aansprakelijk, dan houdt ieder zijn eigen deel. -/
theorem art6_167_lid3_verhaal (k d : Nat) : let p : Publicatie := { feitelijk := true, onjuistOfMisleidend := true, aansprakelijk := false, alleenOnbekendheid := true }
    (p.verhaal k d true).1 = min k d ∧ (p.verhaal k d true).1 + (p.verhaal k d true).2 = k ∧ p.verhaal k d false = (0, 0) ∧ ({ p with aansprakelijk := true } : Publicatie).verhaal k d true = (0, 0) ∧
    ({ p with feitelijk := false } : Publicatie).verhaal k d true = (0, 0) := by
  simp [Publicatie.verhaal, Publicatie.rectificatie, Publicatie.kostenVoorEiser]; omega

/-! ## Moet de benadeelde het dulden? (art. 6:168) -/

/-- Een vordering om een onrechtmatige gedraging te verbieden (art. 6:168). -/
@[artikel "6:168" 1, artikel "6:168" 3]
structure Verbodsvordering where
  gedraging : Gedraging
  /-- Art. 3:303: de eiser heeft voldoende belang bij een verbod, bijvoorbeeld omdat de gedraging doorgaat. -/
  voldoendeBelang : Bool
  /-- Lid 1: zwaarwegende maatschappelijke belangen brengen mee dat de gedraging behoort te worden geduld (oordeel). -/
  behoortGeduld : Bool := false
  /-- De rechter wees een verbod al eerder af op de grond van lid 1. -/
  eerderAfgewezen : Bool := false
  /-- Lid 3: aan een veroordeling tot schadevergoeding of zekerheid is niet voldaan. -/
  vergoedingNietVoldaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:168 lid 1 en 3: is een verbod nog mogelijk als de gedraging behoort te worden geduld? Lid 1: de rechter "kan" de vordering afwijzen, dus ook toewijzen. Heeft hij haar op die grond afgewezen, dan "kan" hij het verbod "alsnog" opleggen als de vergoeding of
zekerheid uitblijft. Leeskeuze: zolang wel wordt betaald en de gedraging nog behoort te worden geduld, blijft het bij de afwijzing. -/
@[artikel "6:168" 1, artikel "6:168" 3]
def Verbodsvordering.verbodMogelijk (v : Verbodsvordering) : Bool := !v.eerderAfgewezen || v.vergoedingNietVoldaan

/-- Legt de rechter het verbod op? Behoort de gedraging niet te worden geduld, dan volgt het verbod uit art. 3:296. Anders beslist de rechter, voor zover art. 6:168 hem die keuze geeft. `rechterVerbiedt`: wat hij dan kiest. -/
@[artikel "6:168" 1, artikel "6:168" 3]
def Verbodsvordering.verbod (v : Verbodsvordering) (rechterVerbiedt : Bool) : Bool :=
  art3_296_lid1_veroordeling { verplicht := art6_162_lid2_onrechtmatig v.gedraging, gevorderdDoorGerechtigde := true, voldoendeBelang := v.voldoendeBelang, andersVolgt := v.behoortGeduld && !(v.verbodMogelijk && rechterVerbiedt) }

/-- **De omwonenden van een gemaal moeten het lawaai misschien dulden, maar krijgen hun schade vergoed.** Of het gemaal door mag gaan, beslist de rechter (`r`). Heeft hij het verbod afgewezen, dan kan hij het alleen alsnog opleggen als het gemaal niet betaalt; verplicht is hij
daartoe niet. Hoeft niemand het lawaai te dulden, dan heeft de rechter geen keuze. Wie er zelf geen last van heeft, krijgt geen verbod (art. 3:303). -/
theorem art6_168_gemaal (d : Dader) (op : Datum) (h : d.toerekenbaar op = true) (r : Bool) : let g : Gedraging := { strijdMetOngeschrevenRecht := true }
    let v : Verbodsvordering := { gedraging := g, voldoendeBelang := true, behoortGeduld := true }
    v.verbod r = r ∧ (OnrechtmatigeDaad.mk g d op true true).vergoedingsplicht = true ∧ ({ v with eerderAfgewezen := true } : Verbodsvordering).verbod r = false ∧
    ({ v with eerderAfgewezen := true, vergoedingNietVoldaan := true } : Verbodsvordering).verbod r = r ∧ ({ v with behoortGeduld := false } : Verbodsvordering).verbod r = true ∧ ({ v with voldoendeBelang := false } : Verbodsvordering).verbod r = false := by
  simp [Verbodsvordering.verbod, Verbodsvordering.verbodMogelijk, art3_296_lid1_veroordeling, Nakomingsvordering.toewijsbaar, art3_303_komtToe, art6_162_lid2_onrechtmatig, OnrechtmatigeDaad.vergoedingsplicht, art6_162_lid1_schadevergoeding, h]

end Wetgeving.BurgerlijkWetboek
