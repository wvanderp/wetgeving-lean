import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.HuwelijkVoltrekking

/-!
# Burgerlijk Wetboek Boek 1, titel 5, afdeling 5 en 6: nietigverklaring en bewijs van het huwelijk (art. 1:69–1:80)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie de rechter vraagt een huwelijk nietig te verklaren. -/
@[artikel "1:69" 1, artikel "1:69" 2, artikel "1:70" 1, artikel "1:75" 1]
inductive Nietigheidsverzoeker where
  /-- De echtgenoot die gestoord was, gedwongen was, dwaalde of te jong was. -/
  | getroffenEchtgenoot
  | andereEchtgenoot
  | bloedverwantRechteLijn (isOuder : Bool)
  /-- Art. 1:69 lid 1 onder c: ieder ander met een onmiddellijk rechtsbelang. -/
  | belanghebbende
  | openbaarMinisterie
  /-- Art. 1:69 lid 2: wie "nog" door een vroeger huwelijk of een eerder geregistreerd partnerschap met een van beiden is verbonden. -/
  | eerderePartner (band : Bandsoort)
  /-- Art. 1:75: de derde die had moeten toestemmen, of bij art. 1:38 de curator. -/
  | toestemmingsgerechtigde
  deriving DecidableEq, Repr

/-- Waarover de echtgenoot dwaalde. -/
@[artikel "1:71" 2]
inductive Dwalingsonderwerp where
  /-- "in de persoon van de andere echtgenoot". -/
  | persoon
  /-- "omtrent de betekenis van de door hem afgelegde verklaring". -/
  | betekenisVerklaring
  /-- Iets anders, zoals het vermogen van de ander. -/
  | ietsAnders
  deriving DecidableEq, Repr

/-- Waarom het huwelijk nietig zou zijn. -/
@[artikel "1:69" 1, artikel "1:70" 1, artikel "1:71" 1, artikel "1:71" 2, artikel "1:71a", artikel "1:72"]
inductive Nietigheidsgrond where
  | beletsel (b : Huwelijksbeletsel)
  /-- Art. 1:70: onbevoegde ambtenaar of niet het vereiste aantal getuigen. -/
  | vorm
  | dwang
  | dwaling (over : Dwalingsonderwerp)
  | schijnhuwelijk
  /-- Art. 1:72: een van beiden stond onder curatele en het huwelijk zou klaarblijkelijk het ongeluk van de ander veroorzaken. -/
  | ongeluk
  deriving DecidableEq, Repr

/-- De feiten waarvan de bevoegdheid afhangt. -/
structure Nietigheidsfeiten where
  voltrokkenOp : Datum
  verzoekOp : Datum
  geborenEen : Datum
  geborenAnder : Datum
  /-- Het huwelijk is al ontbonden. -/
  ontbonden : Bool := false
  /-- Art. 1:73: de stoornis is voorbij. -/
  stoornisVoorbij : Bool := false
  /-- Art. 1:73: maanden samenwoning "na het ophouden van de stoornis". -/
  samenNaStoornis : Nat := 0
  /-- Art. 1:71 lid 3: maanden samenwoning "sedert de ontdekking van de dwaling". -/
  samenNaOntdekking : Nat := 0
  /-- Art. 1:71 lid 3: maanden samenwoning "zonder dwang gericht op instandhouding van het huwelijk". -/
  samenZonderDwang : Nat := 0
  /-- Art. 1:75: goedgekeurd, uitdrukkelijk of stilzwijgend, door wie had moeten toestemmen. -/
  goedgekeurd : Bool := false
  /-- Art. 1:75 lid 1: de dag waarop blijkt dat hij met de voltrekking bekend werd. -/
  geblekenBekendOp : Option Dag := none
  /-- Art. 1:75 lid 2: "hier te lande" voltrokken. -/
  hierVoltrokken : Bool := false
  /-- Art. 1:75 lid 2: buiten Nederland aangegaan en op deze dag hier in de registers ingeschreven. -/
  hierIngeschrevenOp : Option Dag := none
  /-- Hij weerlegt het vermoeden van art. 1:75 lid 2. -/
  vermoedenWeerlegd : Bool := false
  /-- Art. 1:39 lid 2: de rechterlijke toestemming waartegen de verzoeker zelf in beroep ging. -/
  eigenBeroep : Option Rechterstoestemming := none
  /-- Art. 1:70 lid 2: uiterlijk bezit van de huwelijkse staat en een akte van voltrekking. -/
  uiterlijkBezitEnAkte : Bool := false
  /-- Art. 1:71 lid 1: het openbaar ministerie heeft de echtgenoten gehoord of behoorlijk opgeroepen. -/
  echtgenotenGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:74: is er een echtgenoot die bij de voltrekking te jong was (art. 1:31) en die leeftijd "op de dag van het verzoek" nog niet heeft? Waren zij allebei te jong, dan telt ieder voor zich. -/
@[artikel "1:74"]
def Nietigheidsfeiten.nogTeJong (f : Nietigheidsfeiten) : Bool := [f.geborenEen, f.geborenAnder].any fun g => !g.leeftijdBereikt f.voltrokkenOp 18 && !g.leeftijdBereikt f.verzoekOp 18

/-- Art. 1:75 lid 1 en 2: sinds wanneer is de toestemmingsgerechtigde bekend met het huwelijk? Vanaf de dag die blijkt, of eerder als het vermoeden van lid 2 dat meebrengt: vanaf de voltrekking
hier te lande of de inschrijving hier. Wie het vermoeden weerlegt, houdt alleen de gebleken dag over. -/
@[artikel "1:75" 1, artikel "1:75" 2]
def Nietigheidsfeiten.bekendSinds (f : Nietigheidsfeiten) : Option Dag :=
  (f.geblekenBekendOp.toList ++ if f.vermoedenWeerlegd then [] else (if f.hierVoltrokken then [f.voltrokkenOp.nr] else []) ++ f.hierIngeschrevenOp.toList).min?

/-- Art. 1:75 lid 1: zijn er "drie maanden verlopen [...] nadat hij met de huwelijksvoltrekking bekend is geworden"? De Algemene termijnenwet verlengt de termijn als zij in een weekend of op een
feestdag eindigt. -/
@[artikel "1:75" 1]
def Nietigheidsfeiten.driemaandenVoorbij (f : Nietigheidsfeiten) : Bool :=
  f.bekendSinds.any fun d => (AlgemeneTermijnenwet.einddag d (.maanden 3)).any (· < f.verzoekOp.nr)

/-- Art. 1:39 lid 2: heeft de verzoeker door het verzuim van de aanzegging zijn recht verloren? Dat lid spreekt van "zijn toestemming". Gekozen lezing: het geldt ook voor de curator bij art. 1:38,
waar de kantonrechter had moeten toestemmen. Andere lezing: alleen bij art. 1:37. -/
@[artikel "1:39" 2, artikel "1:75" 1]
def Nietigheidsfeiten.beroepNietAangezegd (f : Nietigheidsfeiten) : Bool := f.eigenBeroep.any (·.nietigverklaringVerloren f.voltrokkenOp.nr)

/-- Art. 1:69 lid 1 en 2: wie zich in het algemeen op een beletsel kan beroepen. -/
@[artikel "1:69" 1, artikel "1:69" 2]
def art1_69_bevoegd (b : Huwelijksbeletsel) (f : Nietigheidsfeiten) : Nietigheidsverzoeker → Bool
  | .getroffenEchtgenoot | .andereEchtgenoot | .bloedverwantRechteLijn _ => true
  | .belanghebbende => f.ontbonden
  | .openbaarMinisterie => !f.ontbonden
  | .eerderePartner band => b == band.beletsel
  | .toestemmingsgerechtigde => false

/-- **Art. 1:69–1:75: kan deze persoon op deze grond nietigverklaring vragen?** De artikelen 1:73–1:75 zijn bijzondere regels bij art. 1:69. Dat iemand onder curatele stond en het huwelijk de
ander ongelukkig zou maken, is geen grond (art. 1:72). -/
@[artikel "1:69", artikel "1:70" 1, artikel "1:70" 2, artikel "1:71" 1, artikel "1:71" 2, artikel "1:71" 3, artikel "1:71a", artikel "1:72", artikel "1:73", artikel "1:74",
  artikel "1:75" 1]
def art1_69_76_kanVragen (g : Nietigheidsgrond) (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) : Bool :=
  match g with
  | .beletsel .stoornis =>
      if f.stoornisVoorbij then v == .getroffenEchtgenoot && decide (f.samenNaStoornis < 6) else art1_69_bevoegd .stoornis f v
  | .beletsel .leeftijd => f.nogTeJong && art1_69_bevoegd .leeftijd f v
  | .beletsel .toestemmingCurateleDrankOfDrugs | .beletsel .toestemmingCurateleToestand =>
      v == .toestemmingsgerechtigde && !f.goedgekeurd && !f.driemaandenVoorbij && !f.beroepNietAangezegd
  | .beletsel b => art1_69_bevoegd b f v
  | .vorm => match v with
      | .getroffenEchtgenoot | .andereEchtgenoot => !f.uiterlijkBezitEnAkte
      | .bloedverwantRechteLijn isOuder => isOuder
      | .openbaarMinisterie => true
      | _ => false
  | .dwang => match v with
      | .getroffenEchtgenoot => decide (f.samenZonderDwang < 36)
      | .openbaarMinisterie => f.echtgenotenGehoord && decide (f.samenZonderDwang < 36)
      | _ => false
  | .dwaling over => over != .ietsAnders && v == .getroffenEchtgenoot && decide (f.samenNaOntdekking < 6)
  | .schijnhuwelijk => v == .openbaarMinisterie
  | .ongeluk => false

/-- Een verzoek om nietigverklaring op grond van afdeling 5. -/
@[artikel "1:76"]
structure Nietigheidsverzoek where
  verzoeker : Nietigheidsverzoeker
  grond : Nietigheidsgrond
  /-- De rechter acht de grond bewezen. -/
  bewezen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:76: verklaart de rechter het huwelijk nietig? "Alleen [...] op grond van een verzoek overeenkomstig de bepalingen van deze afdeling", behalve in het voortgezette geding van art. 1:56. -/
@[artikel "1:56", artikel "1:76"]
def art1_76_nietigVerklaren (f : Nietigheidsfeiten) (verzoek : Option Nietigheidsverzoek) (geding : Option Opheffingsgeding) : Bool :=
  verzoek.any (fun v => art1_69_76_kanVragen v.grond f v.verzoeker && v.bewezen) || geding.any (·.nietig)

/-- **De rechter verklaart een huwelijk nooit uit zichzelf nietig**: zonder verzoek kan het alleen in een geding over een stuiting dat al liep en dat de opposant voortzet, en
dan moet het ook als de stuiting nog openstond en gegrond is. -/
theorem art1_76_nooitAmbtshalve (f : Nietigheidsfeiten) (g : Option Opheffingsgeding) :
    art1_76_nietigVerklaren f none g = true ↔
      ∃ x, g = some x ∧ x.stuiting.staatOpen = true ∧ x.hangendeBijVoltrekking = true ∧ x.voortgezetDoorOpposant = true ∧ x.gegrond = true := by
  cases g <;> simp [art1_76_nietigVerklaren, Opheffingsgeding.nietig, and_assoc]

/-- **Dreigend ongeluk stopt een huwelijk wel vooraf, niet achteraf** (art. 1:51 lid 2 tegenover art. 1:72): de broer van wie het treft mag stuiten, maar na de voltrekking kan niemand er
nietigverklaring om vragen. -/
@[artikel "1:72"]
theorem art1_72_alleenVooraf (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) :
    (Opposant.bloedverwant ⟨1, 1⟩ .een).magStuiten (.ongeluk .een true) false = true ∧ art1_69_76_kanVragen .ongeluk f v = false := ⟨by decide, rfl⟩

/-- **Wie met een miljonair dacht te trouwen, kan het huwelijk niet laten vernietigen**, wie met de verkeerde persoon trouwde of niet wist dat het een huwelijk was wel, tot zes maanden samenwoning
na de ontdekking. -/
theorem art1_71_lid2_waarover (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) :
    art1_69_76_kanVragen (.dwaling .ietsAnders) f v = false ∧
      (art1_69_76_kanVragen (.dwaling .persoon) f v = true ↔ v = .getroffenEchtgenoot ∧ f.samenNaOntdekking < 6) ∧
      art1_69_76_kanVragen (.dwaling .betekenisVerklaring) f v = art1_69_76_kanVragen (.dwaling .persoon) f v := by
  refine ⟨by simp [art1_69_76_kanVragen], by simp [art1_69_76_kanVragen], rfl⟩

/-- **Dwang en dwaling verjaren los van elkaar**: na een jaar samenwonen is de dwaling te laat, maar dwang niet; daarvoor staat drie jaar. Het openbaar ministerie moet de echtgenoten eerst horen. -/
theorem art1_71_lid3_eigenTermijn (f : Nietigheidsfeiten) :
    let g := { f with samenNaOntdekking := 12, samenZonderDwang := 12 }
    art1_69_76_kanVragen (.dwaling .persoon) g .getroffenEchtgenoot = false ∧ art1_69_76_kanVragen .dwang g .getroffenEchtgenoot = true ∧
      art1_69_76_kanVragen .dwang { g with samenZonderDwang := 36 } .getroffenEchtgenoot = false ∧
      art1_69_76_kanVragen .dwang { g with echtgenotenGehoord := false } .openbaarMinisterie = false ∧ art1_69_76_kanVragen .dwang { g with echtgenotenGehoord := true } .openbaarMinisterie = true := by
  simp [art1_69_76_kanVragen]

/-- **Bij dwang helpt na drie jaar vrij samenwonen ook het openbaar ministerie niet meer**, een maand eerder nog wel. Een ouder of de andere echtgenoot kan er nooit om vragen. -/
theorem art1_71_dwangGrens (f : Nietigheidsfeiten) :
    let kan (maanden : Nat) := [Nietigheidsverzoeker.getroffenEchtgenoot, .openbaarMinisterie, .andereEchtgenoot, .bloedverwantRechteLijn true, .belanghebbende].map
      (art1_69_76_kanVragen .dwang { f with echtgenotenGehoord := true, samenZonderDwang := maanden })
    kan 35 = [true, true, false, false, false] ∧ kan 36 = [false, false, false, false, false] := by
  simp [art1_69_76_kanVragen]

/-- **Zolang de stoornis duurt, kan ieder uit art. 1:69 nietigverklaring vragen; daarna alleen wie gestoord was**, tot hij zes maanden heeft samengewoond (art. 1:73). -/
theorem art1_73_naHerstel (f : Nietigheidsfeiten) (o : f.ontbonden = false) :
    let kan (voorbij : Bool) (maanden : Nat) := [Nietigheidsverzoeker.getroffenEchtgenoot, .andereEchtgenoot, .bloedverwantRechteLijn false, .openbaarMinisterie].map
      (art1_69_76_kanVragen (.beletsel .stoornis) { f with stoornisVoorbij := voorbij, samenNaStoornis := maanden })
    kan false 6 = [true, true, true, true] ∧ kan true 5 = [true, false, false, false] ∧ kan true 6 = [false, false, false, false] := by
  simp [art1_69_76_kanVragen, art1_69_bevoegd, o]

/-- **Leven zij als gehuwden en is er een akte, dan kunnen de echtgenoten zich niet meer op een onbevoegde ambtenaar of te weinig getuigen beroepen; hun ouders en het openbaar ministerie wel**
(art. 1:70). Hun kinderen en andere belanghebbenden kunnen dat nooit, want lid 1 noemt alleen de ouders. -/
theorem art1_70_vorm (f : Nietigheidsfeiten) (bezit : Bool) (b : Bandsoort) :
    let kan := art1_69_76_kanVragen .vorm { f with uiterlijkBezitEnAkte := bezit }
    [Nietigheidsverzoeker.getroffenEchtgenoot, .andereEchtgenoot].map kan = [!bezit, !bezit] ∧ [Nietigheidsverzoeker.bloedverwantRechteLijn true, .openbaarMinisterie].map kan = [true, true] ∧
      [Nietigheidsverzoeker.bloedverwantRechteLijn false, .belanghebbende, .eerderePartner b, .toestemmingsgerechtigde].map kan = [false, false, false, false] := by
  simp [art1_69_76_kanVragen]

/-- **Wie had moeten toestemmen, kan alleen daarover klagen, en alleen hij** (art. 1:75 lid 1): op een andere grond kan hij als toestemmingsgerechtigde niets vragen, en het ontbreken van zijn
toestemming kan niemand anders inroepen, ook de echtgenoten niet. -/
theorem art1_75_alleenDeDerde (g : Nietigheidsgrond) (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) (h : art1_69_76_kanVragen g f v = true) :
    v = .toestemmingsgerechtigde ↔ g = .beletsel .toestemmingCurateleDrankOfDrugs ∨ g = .beletsel .toestemmingCurateleToestand := by
  cases g with
  | beletsel b => cases b <;> rcases v with _ | _ | _ | _ | _ | (_ | _) | _ <;> simp_all [art1_69_76_kanVragen, art1_69_bevoegd, Bandsoort.beletsel]
  | _ => cases v <;> simp_all [art1_69_76_kanVragen]

/-- **De eerste echtgenoot kan het tweede huwelijk alleen wegens zijn eigen huwelijk aantasten**, niet omdat er ook nog een partnerschap was (art. 1:69 lid 2). -/
theorem art1_69_lid2_eigenBand (f : Nietigheidsfeiten) :
    art1_69_76_kanVragen (.beletsel .alGehuwd) f (.eerderePartner .huwelijk) = true ∧ art1_69_76_kanVragen (.beletsel .alGeregistreerd) f (.eerderePartner .huwelijk) = false ∧
      art1_69_76_kanVragen (.beletsel .alGeregistreerd) f (.eerderePartner .partnerschap) = true ∧ art1_69_76_kanVragen (.beletsel .alGehuwd) f (.eerderePartner .partnerschap) = false := by
  simp [art1_69_76_kanVragen, art1_69_bevoegd, Bandsoort.beletsel]

/-- **Een curator die in beroep gaat maar dat de ambtenaar niet laat weten, kan het huwelijk later niet laten vernietigen**, ook niet als hij gelijk krijgt (art. 1:39 lid 2). Zegde hij het op tijd
aan, of vernietigde het gerechtshof de toestemming voordat zij trouwden, dan kan hij dat wel. Een aanzegging van vóór de beschikking telt niet. Bij art. 1:38 is het hetzelfde. -/
theorem art1_39_lid2_nietAangezegd :
    let t (aangezegd : Option Dag) (vernietigd : Datum) : Rechterstoestemming := { beschikking := Datum.nr ⟨2024, 3, 1⟩, aangezegdOp := aangezegd, vernietigdOp := some vernietigd.nr }
    let kan (b : Rechterstoestemming) := [Huwelijksbeletsel.toestemmingCurateleDrankOfDrugs, .toestemmingCurateleToestand].map fun beletsel => art1_69_76_kanVragen (.beletsel beletsel)
      { voltrokkenOp := ⟨2024, 4, 1⟩, verzoekOp := ⟨2024, 5, 10⟩, geborenEen := ⟨1990, 1, 1⟩, geborenAnder := ⟨1991, 1, 1⟩, hierVoltrokken := true, eigenBeroep := some b } .toestemmingsgerechtigde
    kan (t none ⟨2024, 5, 1⟩) = [false, false] ∧ kan (t (some (Datum.nr ⟨2024, 3, 15⟩)) ⟨2024, 5, 1⟩) = [true, true] ∧ kan (t (some (Datum.nr ⟨2024, 3, 18⟩)) ⟨2024, 5, 1⟩) = [false, false] ∧
      kan (t (some (Datum.nr ⟨2024, 2, 29⟩)) ⟨2024, 5, 1⟩) = [false, false] ∧ kan (t none ⟨2024, 3, 28⟩) = [true, true] := by decide +kernel

/-- **Bij een huwelijk in Nederland begint de termijn van drie maanden vanzelf**, tenzij de curator het vermoeden weerlegt. Getrouwd op 2 december 2024: 2 maart 2025 is een zondag, dus op maandag
3 maart kan het nog en op 4 maart niet meer. Bij een huwelijk in het buitenland telt de inschrijving hier. -/
theorem art1_75_vermoeden :
    let kan (f : Nietigheidsfeiten) := art1_69_76_kanVragen (.beletsel .toestemmingCurateleToestand) f .toestemmingsgerechtigde
    let f (op : Datum) : Nietigheidsfeiten := { voltrokkenOp := ⟨2024, 12, 2⟩, verzoekOp := op, geborenEen := ⟨1990, 1, 1⟩, geborenAnder := ⟨1991, 1, 1⟩, hierVoltrokken := true }
    kan (f ⟨2025, 3, 3⟩) = true ∧ kan (f ⟨2025, 3, 4⟩) = false ∧ kan { f ⟨2025, 3, 4⟩ with vermoedenWeerlegd := true } = true ∧
      kan { f ⟨2025, 3, 4⟩ with vermoedenWeerlegd := true, geblekenBekendOp := some (Datum.nr ⟨2024, 12, 2⟩) } = false ∧ kan { f ⟨2025, 3, 4⟩ with hierVoltrokken := false } = true ∧
      kan { f ⟨2025, 3, 4⟩ with hierVoltrokken := false, hierIngeschrevenOp := some (Datum.nr ⟨2024, 12, 2⟩) } = false ∧ kan { f ⟨2025, 3, 3⟩ with goedgekeurd := true } = false := by decide +kernel

/-- **Wist de curator al van een huwelijk in het buitenland, dan geeft de latere inschrijving hier hem geen nieuwe termijn.** Getrouwd en bekend op 2 december 2024, ingeschreven op 3 februari 2025: op 3
maart 2025 kan het nog, op 4 maart niet meer. Bleek niet dat hij het wist, dan loopt de termijn vanaf de inschrijving, tot en met 6 mei: 3 mei is een zaterdag
en 5 mei een feestdag. -/
theorem art1_75_eerderBekend :
    let kan (bekend : Option Dag) (op : Datum) := art1_69_76_kanVragen (.beletsel .toestemmingCurateleToestand)
      { voltrokkenOp := ⟨2024, 12, 2⟩, verzoekOp := op, geborenEen := ⟨1990, 1, 1⟩, geborenAnder := ⟨1991, 1, 1⟩, geblekenBekendOp := bekend, hierIngeschrevenOp := some (Datum.nr ⟨2025, 2, 3⟩) }
      .toestemmingsgerechtigde
    let trouwdag := some (Datum.nr ⟨2024, 12, 2⟩)
    kan trouwdag ⟨2025, 3, 3⟩ = true ∧ kan trouwdag ⟨2025, 3, 4⟩ = false ∧ kan none ⟨2025, 3, 4⟩ = true ∧ kan none ⟨2025, 5, 6⟩ = true ∧ kan none ⟨2025, 5, 7⟩ = false := by decide +kernel

/-- **Een broer mag een verboden huwelijk van zijn zus stuiten, maar het na de sluiting niet laten vernietigen** zolang het bestaat: art. 1:69 noemt alleen bloedverwanten in de
rechte lijn; hij is hoogstens belanghebbende na de ontbinding. -/
theorem art1_69_broer (f : Nietigheidsfeiten) (h : f.ontbonden = false) :
    (Opposant.bloedverwant ⟨1, 1⟩ .ander).magStuiten (.beletsel .naasteVerwant) false = true ∧
      art1_69_76_kanVragen (.beletsel .naasteVerwant) f .belanghebbende = false := by
  simp [Opposant.magStuiten, Opposant.magStuiten.magNaaste, Verwantschap.broerOfZus, Verwantschap.rechteLijn, art1_69_76_kanVragen, art1_69_bevoegd, h]

/-- **Een kindhuwelijk is na de achttiende verjaardag niet meer aan te tasten wegens de leeftijd**, door niemand. Was er dwang, dan blijft die weg wel open. -/
theorem art1_74_naAchttien (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) (h : f.geborenEen.leeftijdBereikt f.verzoekOp 18 = true)
    (k : f.geborenAnder.leeftijdBereikt f.verzoekOp 18 = true) :
    art1_69_76_kanVragen (.beletsel .leeftijd) f v = false ∧ (f.samenZonderDwang < 36 → art1_69_76_kanVragen .dwang f .getroffenEchtgenoot = true) := by
  have n : f.nogTeJong = false := by simp [Nietigheidsfeiten.nogTeJong, h, k]
  simp [art1_69_76_kanVragen, n]

/-- **Trouwden zij allebei te jong, dan is het huwelijk pas veilig als ook de jongste achttien is.** -/
theorem art1_74_beidenTeJong :
    let kan (op : Datum) := art1_69_76_kanVragen (.beletsel .leeftijd) { voltrokkenOp := ⟨2024, 2, 9⟩, verzoekOp := op, geborenEen := ⟨2006, 6, 1⟩, geborenAnder := ⟨2007, 6, 1⟩ } .openbaarMinisterie
    kan ⟨2024, 7, 1⟩ = true ∧ kan ⟨2025, 5, 31⟩ = true ∧ kan ⟨2025, 6, 1⟩ = false := by decide +kernel

/-- Tegen een schijnhuwelijk kan alleen het openbaar ministerie op; ook de bedrogen echtgenoot niet. -/
theorem art1_71a_alleenOM (f : Nietigheidsfeiten) (v : Nietigheidsverzoeker) (h : art1_69_76_kanVragen .schijnhuwelijk f v = true) :
    v = .openbaarMinisterie := by simpa [art1_69_76_kanVragen] using h

/-! ## Gevolgen (art. 1:77) -/

/-- Voor wie het gevolg telt. -/
@[artikel "1:77" 2]
inductive Betrokkene where
  | kind
  | echtgenoot (teGoederTrouw : Bool)
  /-- Een ander, voor één recht dat hij op deze dag verkreeg. -/
  | derde (teGoederTrouw : Bool) (verkregenOp : Dag)
  deriving DecidableEq, Repr

/-- Hoe de nietigverklaring werkt. -/
@[artikel "1:77" 1, artikel "1:77" 2]
inductive Nietigheidsgevolg where
  /-- Alsof er nooit een huwelijk was. -/
  | terugwerkend
  | alsEchtscheiding
  deriving DecidableEq, Repr

/-- Een beschikking waarin het huwelijk nietig is verklaard. -/
@[artikel "1:77" 1, artikel "1:77" 2]
structure Nietigverklaring where
  grond : Nietigheidsgrond
  /-- De dag waarop zij in kracht van gewijsde ging; `none`: er kan nog beroep zijn. -/
  krachtVanGewijsde : Option Dag
  /-- De dag waarop zij in de registers is ingeschreven. -/
  ingeschreven : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:77: wat de nietigverklaring op deze dag voor iemand betekent. Zij werkt pas "zodra de beschikking in kracht van gewijsde is gegaan" (`none`: nog niet). Dan werkt zij terug tot de
voltrekking, behalve voor de kinderen, de echtgenoot te goeder trouw en een recht dat een ander "te goeder trouw vóór de inschrijving der nietigverklaring" verkreeg. -/
@[artikel "1:77" 1, artikel "1:77" 2]
def Nietigverklaring.gevolg (n : Nietigverklaring) (op : Dag) (b : Betrokkene) : Option Nietigheidsgevolg :=
  if n.krachtVanGewijsde.any (· ≤ op) then
    some (match b with
      | .kind | .echtgenoot true => .alsEchtscheiding
      | .echtgenoot false => .terugwerkend
      | .derde trouw d => if trouw && n.ingeschreven.all (d < ·) then .alsEchtscheiding else .terugwerkend)
  else none

/-- Art. 1:77 lid 2 onder b: ook een echtgenoot te goeder trouw krijgt geen gemeenschap van goederen als het huwelijk nietig is "wegens het bestaan van een vroeger huwelijk of een eerder
geregistreerd partnerschap". `none`: de nietigverklaring werkt nog niet, en de gemeenschap bestaat gewoon door. -/
@[artikel "1:77" 1, artikel "1:77" 2]
def Nietigverklaring.gemeenschap (n : Nietigverklaring) (op : Dag) (teGoederTrouw : Bool) : Option Bool :=
  (n.gevolg op (.echtgenoot teGoederTrouw)).map fun g => g == .alsEchtscheiding && n.grond != .beletsel .alGehuwd && n.grond != .beletsel .alGeregistreerd

/-- **Zolang er nog beroep mogelijk is, verandert er voor niemand iets**, ook niet voor de gemeenschap van goederen. -/
theorem art1_77_lid1_gewijsde (n : Nietigverklaring) (op : Dag) (b : Betrokkene) (t : Bool) (h : ∀ d, n.krachtVanGewijsde = some d → op < d) :
    n.gevolg op b = none ∧ n.gemeenschap op t = none := by
  cases k : n.krachtVanGewijsde with
  | none => simp [Nietigverklaring.gemeenschap, Nietigverklaring.gevolg, k]
  | some d => simp [Nietigverklaring.gemeenschap, Nietigverklaring.gevolg, k, Nat.not_le.2 (h d k)]

/-- **Kinderen uit een bigaam huwelijk houden hun ouders; de bedrogen echtgenoot verliest de gemeenschap.** Bij een huwelijk onder dwang houdt een echtgenoot te goeder trouw die wel. -/
theorem art1_77_bigamie :
    let n (g : Nietigheidsgrond) : Nietigverklaring := { grond := g, krachtVanGewijsde := some 100 }
    (n (.beletsel .alGehuwd)).gevolg 100 .kind = some .alsEchtscheiding ∧ (n (.beletsel .alGehuwd)).gemeenschap 100 true = some false ∧
      (n (.beletsel .alGeregistreerd)).gemeenschap 100 true = some false ∧ (n .dwang).gemeenschap 100 true = some true ∧ (n .dwang).gemeenschap 100 false = some false := by decide

/-- **Een koper te goeder trouw houdt wat hij vóór de inschrijving kreeg, en niet wat hij daarna kreeg.** Per recht wordt gekeken; wie van de nietigheid wist, houdt niets. -/
theorem art1_77_lid2_derde :
    let n : Nietigverklaring := { grond := .dwang, krachtVanGewijsde := some 100, ingeschreven := some 110 }
    [Betrokkene.derde true 109, .derde true 110, .derde false 50].map (n.gevolg 200) = [some .alsEchtscheiding, some .terugwerkend, some .terugwerkend] ∧
      { n with ingeschreven := none }.gevolg 200 (.derde true 150) = some .alsEchtscheiding := by decide

/-! ## Bewijs (art. 1:78–1:80) -/

/-- Art. 1:78 en 1:79: een in Nederland gesloten huwelijk wordt bewezen met de huwelijksakte of de akte van omzetting. Alleen als het register of de akte ontbreekt, kan het met getuigen
of bescheiden, en dan moet er uiterlijk bezit van de huwelijkse staat zijn. `none`: het huwelijk is elders gesloten, en dan zeggen deze artikelen niets. -/
@[artikel "1:78", artikel "1:79"]
def art1_78_79_bewezen (inNederlandGesloten akte registerOfAkteOntbreekt uiterlijkBezit getuigenOfBescheiden : Bool) : Option Bool :=
  if inNederlandGesloten then some (akte || (registerOfAkteOntbreekt && uiterlijkBezit && getuigenOfBescheiden)) else none

/-- **Staat de akte gewoon in het register, dan helpen honderd getuigen niet**: alleen de akte bewijst het huwelijk. Is het register verbrand, dan zijn getuigen genoeg als het paar als gehuwd
bekendstond. Over een buitenlands huwelijk zegt de afdeling niets. -/
theorem art1_78_79_getuigen (a r u g : Bool) :
    art1_78_79_bewezen true false false u g = some false ∧ art1_78_79_bewezen true false true u g = some (u && g) ∧ art1_78_79_bewezen true true r u g = some true ∧
      art1_78_79_bewezen false a r u g = none := by
  simp [art1_78_79_bewezen]

/-- Art. 1:80: heeft een kind uiterlijk bezit van staat, dan bewijst het openlijk samenleven van zijn ouders "als man en vrouw" dat het uit een huwelijk is geboren. -/
@[artikel "1:80"]
def art1_80_uitHuwelijk (kindBezitVanStaat oudersOpenlijkAlsManEnVrouw : Bool) : Bool := kindBezitVanStaat && oudersOpenlijkAlsManEnVrouw

/-- **Voor de afkomst van een kind is geen huwelijksakte nodig**: openlijk samenleven van de ouders volstaat als het kind uiterlijk bezit van staat heeft. Voor het huwelijk zelf is dat zonder akte niet genoeg (art. 1:78). -/
theorem art1_80_zonderAkte (b : Bool) : art1_80_uitHuwelijk b true = b ∧ art1_80_uitHuwelijk b false = false ∧ art1_78_79_bewezen true false false true true = some false := by
  cases b <;> decide

end Wetgeving.BurgerlijkWetboek
