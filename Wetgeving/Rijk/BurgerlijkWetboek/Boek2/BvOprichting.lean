import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVermogen

/-!
# Burgerlijk Wetboek Boek 2, titel 5 afdeling 1: de besloten vennootschap (art. 2:175a–2:186, 2:189 en 2:189a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Wat een bv is (art. 2:175), staat in `Boek2/Rechtsvormen.lean`. Luidt een artikel hetzelfde als bij de nv, dan krijgt de definitie van titel 4 er een artikelnummer bij; elk lid is daarvoor apart vergeleken.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Oprichten langs elektronische weg (art. 2:175a) -/

/-- Een oprichter bij een elektronische notariële akte. -/
@[artikel "2:175a" 1, artikel "2:175a" 3]
structure ElektronischeOprichter where
  /-- Onderdaan van een lidstaat van de Europese Unie. -/
  onderdaanEU : Bool := true
  natuurlijkPersoon : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:175a lid 1: "door een of meer onderdanen van een lidstaat van de Europese Unie". -/
@[artikel "2:175a" 1]
def art2_175a_magElektronisch (oprichters : List ElektronischeOprichter) : Bool := !oprichters.isEmpty && oprichters.all (·.onderdaanEU)

/-- Art. 2:175a lid 2 en 3: het aantal werkdagen voor de notaris: vijf als alleen mensen oprichten met de modelakte, anders tien. -/
@[artikel "2:175a" 2, artikel "2:175a" 3]
def art2_175a_werkdagen (oprichters : List ElektronischeOprichter) (modelakte : Bool) : Nat := if modelakte && oprichters.all (·.natuurlijkPersoon) then 5 else 10

vereist WetOpHetNotarisambt art "53c" voor art2_175a_werkdagen omdat "art. 2:175a lid 2: de modelakte van oprichting"

/-- Art. 2:175a lid 3: de oprichting is op tijd afgewikkeld: uiterlijk op de laatste werkdag, "te rekenen vanaf de meest recente" van twee dagen (alle vormvereisten vervuld, op de aandelen gestort). `gestort := none`: er hoeft vooraf niets te worden gestort; dan telt alleen de eerste. Moet er nog
worden gestort, dan loopt de termijn nog niet. De dag zelf telt niet mee. -/
@[artikel "2:175a" 3]
def art2_175a_opTijd (werkdagen : Nat) (vormvereistenVervuld : Dag) (gestort : Option Dag) (klaar : Dag) : Bool :=
  decide (AlgemeneTermijnenwet.werkdagenTussen (gestort.elim vormvereistenVervuld (max vormvereistenVervuld)) klaar < werkdagen)

/-- Art. 2:175a lid 3 en 4: de notaris deed op de dag `op` wat hij moest: klaar binnen de termijn, of die loopt nog, of het kon niet op tijd en de oprichters kennen de redenen voor de vertraging. -/
@[artikel "2:175a" 3, artikel "2:175a" 4]
def art2_175a_notarisVoldoet (werkdagen : Nat) (vormvereistenVervuld : Dag) (gestort afgewikkeld : Option Dag) (konOpTijd redenenGemeld : Bool) (op : Dag) : Bool :=
  art2_175a_opTijd werkdagen vormvereistenVervuld gestort (min op (afgewikkeld.getD op)) || (!konOpTijd && redenenGemeld)

/-- **Een eigen bv is met de modelakte binnen een week klaar**: vijf werkdagen nadat het geld er is. Doet er een rechtspersoon mee of is de akte op maat, dan zijn het er tien. Een Amerikaan kan niet op afstand oprichten. -/
theorem art2_175a_week : let geld := Datum.nr ⟨2026, 9, 7⟩; let ik : ElektronischeOprichter := {}
    art2_175a_magElektronisch [ik] = true ∧ art2_175a_magElektronisch [] = false ∧ art2_175a_magElektronisch [ik, { onderdaanEU := false }] = false ∧
    art2_175a_werkdagen [ik] true = 5 ∧ art2_175a_werkdagen [ik] false = 10 ∧ art2_175a_werkdagen [ik, { natuurlijkPersoon := false }] true = 10 ∧
    art2_175a_opTijd 5 (geld - 20) (some geld) (geld + 7) = true ∧ art2_175a_opTijd 5 (geld - 20) (some geld) (geld + 8) = false ∧ art2_175a_opTijd 5 geld (some (geld - 20)) (geld + 8) = false ∧
    art2_175a_opTijd 5 geld none (geld + 7) = true ∧ art2_175a_opTijd 5 geld none (geld + 8) = false := by decide +kernel

/-- **Klaar op zondag is te laat als vrijdag de vijfde werkdag was.** Een uitleg redt de notaris alleen als het echt niet eerder kon, en zolang de termijn loopt, is hij niet te laat. -/
theorem art2_175a_zondag : let start := Datum.nr ⟨2026, 9, 4⟩; let vrijdag := Datum.nr ⟨2026, 9, 11⟩
    art2_175a_opTijd 5 start none vrijdag = true ∧ art2_175a_opTijd 5 start none (vrijdag + 1) = false ∧ art2_175a_opTijd 5 start none (vrijdag + 2) = false ∧
    art2_175a_notarisVoldoet 5 start none none true false vrijdag = true ∧ art2_175a_notarisVoldoet 5 start none none true false (vrijdag + 1) = false ∧
    art2_175a_notarisVoldoet 5 start none (some vrijdag) true false (vrijdag + 90) = true ∧ art2_175a_notarisVoldoet 5 start none (some (vrijdag + 2)) false true (vrijdag + 90) = true ∧
    art2_175a_notarisVoldoet 5 start none (some (vrijdag + 2)) true true (vrijdag + 90) = false ∧ art2_175a_notarisVoldoet 5 start none none false false (vrijdag + 90) = false := by decide +kernel

/-- Waarom iemand in een andere lidstaat een bestuursverbod kreeg (art. 2:175a lid 5). -/
@[artikel "2:175a" 5]
inductive Bestuursverbodgrond where
  /-- a: hij is voor zijn handelen of nalaten bij de failliete rechtspersoon aansprakelijk geoordeeld. -/
  | aansprakelijk (onherroepelijk : Bool)
  /-- b: hij heeft schuldeisers doelbewust aanmerkelijk benadeeld met rechtshandelingen die de rechter heeft vernietigd. -/
  | benadeling (doelbewust onherroepelijkVernietigd : Bool)
  /-- c: hij hielp de curator ondanks diens verzoek "in ernstige mate" niet. -/
  | curatorNietGeholpen (naVerzoek ernstigeMate : Bool)
  /-- d: zoveel eerdere faillissementen, die hem persoonlijk te verwijten zijn. -/
  | eerdereFaillissementen (aantal : Nat) (persoonlijkVerwijt : Bool)
  /-- e: een boete voor het opzettelijk ontduiken van belasting. -/
  | belastingboete (opzet onherroepelijk : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:175a lid 5 onder a–e: het is een van de genoemde gronden. -/
@[artikel "2:175a" 5]
def Bestuursverbodgrond.telt : Bestuursverbodgrond → Bool
  | .aansprakelijk o => o
  | .benadeling d v => d && v
  | .curatorNietGeholpen n e => n && e
  | .eerdereFaillissementen n v => decide (2 ≤ n) && v
  | .belastingboete o h => o && h
  | .anders => false

vereist Faillissementswet art "106a" voor Bestuursverbodgrond.telt omdat "art. 2:175a lid 5: dezelfde gronden als het Nederlandse bestuursverbod"

/-- Een bestuursverbod uit een andere lidstaat. -/
@[artikel "2:175a" 5, artikel "2:175a" 6]
structure BuitenlandsBestuursverbod where
  grond : Bestuursverbodgrond
  /-- De dag waarop de omstandigheid van lid 5 zich voordeed: onder a die van het onherroepelijke oordeel, onder b en c die van het gedrag, onder d die van zijn laatste eerdere faillissement, onder e die waarop de boete
  vaststond. -/
  omstandigheid : Dag
  /-- De dag waarop het faillissement van die rechtspersoon werd uitgesproken, en die waarop het eindigde. -/
  failliet : Dag
  faillissementTot : Option Dag := none
  laatsteDag : Dag
  deriving DecidableEq, Repr

/-- Art. 2:175a lid 5: het verbod houdt verband met een van de gronden, en die deed zich voor "tijdens of in de drie jaren voorafgaand aan het uitspreken van het faillissement". -/
@[artikel "2:175a" 5]
def BuitenlandsBestuursverbod.telt (b : BuitenlandsBestuursverbod) : Bool := b.grond.telt && decide (b.failliet ≤ Kalender.jarenLater b.omstandigheid 3) && b.faillissementTot.all (b.omstandigheid ≤ ·)

/-- Iemand die bestuurder of commissaris wil worden. -/
@[artikel "2:175a" 5, artikel "2:175a" 6]
structure KandidaatBijOprichting where
  verbod : Option BuitenlandsBestuursverbod := none
  /-- Uiterlijk bij de oprichting verklaard of zo'n verbod is opgelegd; `none`: niets verklaard. -/
  verklaard : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:175a lid 5: hij deed wat hij bij de oprichting moest. Gaat die langs elektronische weg, dan verklaart ieder "of" hem zo'n verbod is opgelegd, ook wie er geen heeft. -/
@[artikel "2:175a" 5]
def KandidaatBijOprichting.verklaringGoed (k : KandidaatBijOprichting) (elektronisch : Bool) : Bool := !elektronisch || k.verklaard == some (k.verbod.any (·.telt))

/-- Art. 2:175a lid 6: hij kan op deze dag niet worden benoemd. Het lid knoopt aan bij wie "hebben verklaard" dat zij een verbod hebben, niet bij het verbod zelf. -/
@[artikel "2:175a" 6]
def KandidaatBijOprichting.uitgesloten (k : KandidaatBijOprichting) (op : Dag) : Bool := k.verklaard == some true && k.verbod.any fun b => b.telt && decide (op ≤ b.laatsteDag)

/-- **Wie eerlijk zegt dat hij in België geen bestuurder mag zijn, kan het hier ook niet worden; wie zwijgt, valt naar de letter buiten lid 6.** Hij schendt dan wel zijn plicht om te verklaren. -/
theorem art2_175a_zwijgen : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : BuitenlandsBestuursverbod := { grond := .aansprakelijk true, omstandigheid := Datum.nr ⟨2022, 5, 1⟩, failliet := Datum.nr ⟨2025, 5, 1⟩, laatsteDag := d }
    let k : KandidaatBijOprichting := { verbod := some b, verklaard := some true }
    k.verklaringGoed true = true ∧ k.uitgesloten d = true ∧ k.uitgesloten (d + 1) = false ∧
    ({ k with verklaard := none } : KandidaatBijOprichting).verklaringGoed true = false ∧ ({ k with verklaard := none } : KandidaatBijOprichting).uitgesloten d = false ∧
    ({ k with verklaard := some false } : KandidaatBijOprichting).verklaringGoed true = false ∧ ({ k with verklaard := some false } : KandidaatBijOprichting).uitgesloten d = false ∧
    ({ k with verklaard := none } : KandidaatBijOprichting).verklaringGoed false = true := by decide +kernel

/-- **Ook wie nooit een verbod kreeg, moet dat bij een elektronische oprichting zeggen.** Een verbod om een andere reden, of over iets van meer dan drie jaar voor het faillissement of van na het einde ervan, telt niet, en sluit dus ook niemand uit. -/
theorem art2_175a_schoon : let d := Datum.nr ⟨2026, 9, 1⟩
    let b : BuitenlandsBestuursverbod := { grond := .aansprakelijk true, omstandigheid := Datum.nr ⟨2022, 5, 1⟩, failliet := Datum.nr ⟨2025, 5, 1⟩, laatsteDag := d }
    KandidaatBijOprichting.verklaringGoed {} true = false ∧ KandidaatBijOprichting.verklaringGoed { verklaard := some false } true = true ∧ KandidaatBijOprichting.verklaringGoed { verklaard := some true } true = false ∧
    b.telt = true ∧ ({ b with failliet := Datum.nr ⟨2025, 5, 2⟩ } : BuitenlandsBestuursverbod).telt = false ∧ ({ b with failliet := Datum.nr ⟨2021, 5, 2⟩ } : BuitenlandsBestuursverbod).telt = true ∧
    ({ b with failliet := Datum.nr ⟨2021, 5, 2⟩, faillissementTot := some (Datum.nr ⟨2022, 5, 1⟩) } : BuitenlandsBestuursverbod).telt = true ∧ ({ b with failliet := Datum.nr ⟨2021, 5, 2⟩, faillissementTot := some (Datum.nr ⟨2022, 4, 30⟩) } : BuitenlandsBestuursverbod).telt = false ∧
    ({ b with grond := .anders } : BuitenlandsBestuursverbod).telt = false ∧
    KandidaatBijOprichting.uitgesloten { verklaard := some true } d = false ∧ KandidaatBijOprichting.uitgesloten { verbod := some { b with failliet := Datum.nr ⟨2025, 5, 2⟩ }, verklaard := some true } d = false := by decide +kernel

/-- **Eén eerder faillissement is pech, twee is een patroon**, als het hem persoonlijk te verwijten is. Zolang er nog beroep openstaat, telt een veroordeling of boete niet. -/
theorem art2_175a_gronden (x : Bool) : (Bestuursverbodgrond.eerdereFaillissementen 2 true).telt = true ∧ (Bestuursverbodgrond.eerdereFaillissementen 1 true).telt = false ∧ (Bestuursverbodgrond.eerdereFaillissementen 9 false).telt = false ∧
    (Bestuursverbodgrond.aansprakelijk x).telt = x ∧ (Bestuursverbodgrond.benadeling true x).telt = x ∧ (Bestuursverbodgrond.benadeling false x).telt = false ∧ (Bestuursverbodgrond.curatorNietGeholpen x true).telt = x ∧ (Bestuursverbodgrond.curatorNietGeholpen x false).telt = false ∧
    (Bestuursverbodgrond.belastingboete true x).telt = x ∧ (Bestuursverbodgrond.belastingboete false x).telt = false := by cases x <;> decide

/-! ## De akte (art. 2:175 lid 2, 2:176, 2:177 en 2:178) -/

/-- De taal van een akte. -/
@[artikel "2:176" 1, artikel "2:176" 2, artikel "2:286" 2]
inductive Aktetaal where
  | nederlands | engels | fries
  /-- Bijvoorbeeld Duits. -/
  | anders
  deriving DecidableEq, Repr

/-- Hoe iemand een ander machtigde om bij de akte mee te werken. -/
@[artikel "2:176" 1, artikel "2:176" 3]
inductive Aktevolmacht where
  | nietNodig | mondeling | schriftelijk
  /-- Volgens art. 53f van de Wet op het notarisambt. -/
  | elektronisch
  deriving DecidableEq, Repr

/-- De akte van oprichting van een bv. -/
@[artikel "2:175" 2, artikel "2:176" 1, artikel "2:177" 1, artikel "2:177" 2, artikel "2:177" 3, artikel "2:178" 1]
structure OprichtingsakteBv where
  /-- Een elektronische notariële akte (art. 2:175a). -/
  elektronischeAkte : Bool := false
  taal : Aktetaal := .nederlands
  volmacht : Aktevolmacht := .nietNodig
  /-- De oprichters, en wie tekenden, als nummers. -/
  oprichters : List Nat := [1]
  /-- Oprichters die geen onderdaan van een lidstaat van de Europese Unie zijn. -/
  nietUitEU : List Nat := []
  /-- Wie bij de akte aandelen neemt, met de gegevens van art. 2:178 lid 1, laatste zin. -/
  nemers : List Oprichtingsnemer := [{}]
  getekend : List Nat := [1]
  /-- De naam begint of eindigt met "Besloten Vennootschap met beperkte aansprakelijkheid" of "B.V.". -/
  naamMetBv : Bool := true
  zetelInNederland : Bool := true
  bevatStatuten : Bool := true
  /-- De statuten noemen de naam, de zetel en het doel. -/
  naamVermeld : Bool := true
  zetelVermeld : Bool := true
  doelVermeld : Bool := true
  /-- Per soort aandelen; zijn er geen soorten, dan één. Het aantal hoeft bij een bv niet in de statuten. -/
  soorten : List Soortvermelding := [{}]
  /-- Er is een maatschappelijk kapitaal; `some b`: de statuten noemen het bedrag wel of niet. -/
  maatschappelijkKapitaal : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:175a lid 1: een elektronische akte kan bij deze oprichters. -/
@[artikel "2:175a" 1]
def OprichtingsakteBv.elektronischKan (a : OprichtingsakteBv) : Bool := art2_175a_magElektronisch (a.oprichters.map fun o => { onderdaanEU := !a.nietUitEU.contains o })

/-- Art. 2:176: taal en volmacht zijn in orde. Engels en een elektronische volmacht kunnen alleen "voor de toepassing van artikel 175a lid 1": bij een elektronische akte. -/
@[artikel "2:176" 1, artikel "2:176" 2, artikel "2:176" 3]
def OprichtingsakteBv.vormGoed (a : OprichtingsakteBv) : Bool :=
  (a.taal == .nederlands || (a.elektronischeAkte && a.taal == .engels)) && (a.volmacht == .nietNodig || a.volmacht == .schriftelijk || (a.elektronischeAkte && a.volmacht == .elektronisch))

vereist WetOpHetNotarisambt art "53f" voor OprichtingsakteBv.vormGoed omdat "art. 2:176 lid 3: de elektronische volmacht"

/-- Art. 2:175 lid 2, 2:175a lid 1, 2:176, 2:177 en 2:178 lid 1: de akte voldoet. Zonder iemand die een aandeel neemt, is er geen "in een of meer" aandelen verdeeld kapitaal (art. 2:175 lid 1). -/
@[artikel "2:175" 1, artikel "2:175a" 1, artikel "2:175" 2, artikel "2:176" 1, artikel "2:177" 1, artikel "2:177" 2, artikel "2:177" 3, artikel "2:178" 1]
def OprichtingsakteBv.voldoet (a : OprichtingsakteBv) : Bool :=
  a.vormGoed && (!a.elektronischeAkte || a.elektronischKan) && !a.nemers.isEmpty && akteDoorIederGetekend a.oprichters (a.nemers.map (·.nummer)) a.getekend && a.bevatStatuten && a.naamMetBv &&
    a.zetelInNederland && a.naamVermeld && a.zetelVermeld && a.doelVermeld && a.maatschappelijkKapitaal.getD true && !a.soorten.isEmpty &&
    a.soorten.all (fun s => s.bedrag && s.geplaatst && s.gestort) && a.nemers.all (·.volledig)

/-- **Een bv kan in het Engels worden opgericht, een nv nooit**, maar alleen met een elektronische akte. Bij de gewone notaris blijft het Nederlands. -/
theorem art2_176_engels : let e : OprichtingsakteBv := { elektronischeAkte := true, taal := .engels }
    e.voldoet = true ∧ ({ e with elektronischeAkte := false } : OprichtingsakteBv).voldoet = false ∧ ({ e with taal := .anders } : OprichtingsakteBv).voldoet = false ∧ ({ e with taal := .fries } : OprichtingsakteBv).voldoet = false ∧ Oprichtingsakte.voldoet { nederlands := false } = false ∧
    ({ e with volmacht := .elektronisch } : OprichtingsakteBv).voldoet = true ∧ OprichtingsakteBv.voldoet { volmacht := .elektronisch } = false ∧ OprichtingsakteBv.voldoet { volmacht := .schriftelijk } = true ∧ ({ e with volmacht := .mondeling } : OprichtingsakteBv).voldoet = false := by decide

/-- **Een Amerikaan kan zijn bv niet op afstand in het Engels oprichten**, ook niet samen met een Fransman. Bij de gewone notaris kan hij wel oprichter zijn, en een aandeel nemen kan ook elektronisch: de eis geldt voor de oprichters. -/
theorem art2_176_amerikaan : let e : OprichtingsakteBv := { elektronischeAkte := true, taal := .engels, oprichters := [1, 2], nietUitEU := [2], getekend := [1, 2] }
    e.voldoet = false ∧ ({ e with oprichters := [2], nemers := [{ nummer := 2 }] } : OprichtingsakteBv).voldoet = false ∧ ({ e with nietUitEU := [] } : OprichtingsakteBv).voldoet = true ∧ ({ e with elektronischeAkte := false, taal := .nederlands } : OprichtingsakteBv).voldoet = true ∧
    ({ e with oprichters := [1], nemers := [{ nummer := 2 }] } : OprichtingsakteBv).voldoet = true := by decide

/-- **Wie aandelen neemt, moet zelf tekenen, en een zetel in Antwerpen kan niet.** Elk vast onderdeel van de akte is nodig. -/
theorem art2_177_akte : OprichtingsakteBv.voldoet {} = true ∧ OprichtingsakteBv.voldoet { nemers := [{}, { nummer := 2 }] } = false ∧ OprichtingsakteBv.voldoet { oprichters := [1, 2] } = false ∧ OprichtingsakteBv.voldoet { nemers := [{}, { nummer := 2 }], getekend := [1, 2] } = true ∧
    OprichtingsakteBv.voldoet { oprichters := [] } = false ∧ OprichtingsakteBv.voldoet { zetelInNederland := false } = false ∧ OprichtingsakteBv.voldoet { naamMetBv := false } = false ∧ OprichtingsakteBv.voldoet { naamVermeld := false } = false ∧ OprichtingsakteBv.voldoet { zetelVermeld := false } = false ∧ OprichtingsakteBv.voldoet { doelVermeld := false } = false ∧
    OprichtingsakteBv.voldoet { nemers := [] } = false ∧ Oprichtingsakte.voldoet { nemers := [] } = false ∧
    OprichtingsakteBv.voldoet { bevatStatuten := false } = false ∧ OprichtingsakteBv.voldoet { maatschappelijkKapitaal := some false } = false ∧ OprichtingsakteBv.voldoet { maatschappelijkKapitaal := some true } = true ∧
    OprichtingsakteBv.voldoet { soorten := [] } = false ∧ OprichtingsakteBv.voldoet { soorten := [{}, { bedrag := false }] } = false ∧
    OprichtingsakteBv.voldoet { soorten := [{}, { geplaatst := false }] } = false ∧ OprichtingsakteBv.voldoet { soorten := [{}, { gestort := false }] } = false ∧
    OprichtingsakteBv.voldoet { nemers := [{}, { soortAandelen := false }] } = false ∧
    OprichtingsakteBv.voldoet { nemers := [{ persoon := { vermeld := [.naam, .woonplaats, .adres] } }] } = false := by decide

/-- **De statuten van een bv hoeven niet te zeggen hoeveel aandelen er zijn, die van een nv wel** (art. 2:178 lid 1 en 2:67 lid 1). -/
theorem art2_178_geenAantal : OprichtingsakteBv.voldoet { soorten := [{ aantal := false }] } = true ∧
    Oprichtingsakte.voldoet { soorten := [{ aantal := false }] } = false := by decide

/-- **Een bv kan met één aandeel van één cent beginnen, een nv heeft € 45.000 nodig.** Titel 5 kent geen minimumkapitaal, en een maatschappelijk kapitaal hoeft er niet te zijn. -/
theorem art2_178_eenCent : OprichtingsakteBv.voldoet { maatschappelijkKapitaal := none } = true ∧ (Vennootschapskapitaal.mk 1 1 1).voldoet art2_67_minimum = false ∧
    art2_175_bv ⟨true, true, false, true, true, true⟩ = true ∧ art2_64_nv ⟨true, true, false, true, true, true⟩ = false := by decide

/-! ## Euro, gulden en ander geld (art. 2:178 lid 2 en 2:178a–2:178c) -/

/-- De geldeenheid in de statuten. -/
@[artikel "2:178" 2]
inductive Kapitaalmunt where
  | euro | gulden
  /-- Bijvoorbeeld dollars. -/
  | vreemd
  deriving DecidableEq, Repr

-- Art. 2:178 lid 2 en 2:178c lid 2 geven een bv van voor 2002 dezelfde ruimte om guldens te houden als art. 2:67 lid 5 en 2:67c lid 2 een nv; art. 2:178a, 2:178b en 2:178c lid 1 luiden als art. 2:67a lid 1, 2:67b en 2:67c lid 1.
attribute [artikel "2:178" 2, artikel "2:178c" 2] art2_67c_magGulden
attribute [artikel "2:178b"] art2_67b_geldig
attribute [artikel "2:178c" 1] art2_67c_lid1_tegenwaarde
attribute [artikel "2:178c" 2] art2_67c_lid2_nieuwBedrag
-- Alleen mag een bv bij het omzetten ook een vreemde geldeenheid kiezen; dat zegt `Kapitaalmunt.mag`.
attribute [artikel "2:178a"] naarEuro art2_67a_magAfronden Guldenaandeel.inEuro Guldenaandeel.gestortInEuro art2_67a_kapitaal art2_67a_akteJuist

/-- Art. 2:67 lid 1 en 5 en 2:178 lid 2: de bedragen mogen in deze munt luiden. Een nv kan geen vreemde geldeenheid gebruiken. -/
@[artikel "2:178" 2, artikel "2:178c" 2, artikel "2:67" 1, artikel "2:67" 5]
def Kapitaalmunt.mag (m : Kapitaalmunt) (bv : Bool) (ontstaan : Dag) (guldenbepalingGewijzigd : Option Dag) : Bool := match m with
  | .euro => true
  | .gulden => art2_67c_magGulden ontstaan guldenbepalingGewijzigd
  | .vreemd => bv

/-- **Een bv kan haar aandelen in dollars uitdrukken, een nv niet.** Guldens kunnen alleen als de vennootschap van voor 2002 is en de bedragen sindsdien met rust zijn gelaten. -/
theorem art2_178_dollars (o : Dag) (g : Option Dag) : Kapitaalmunt.vreemd.mag true o g = true ∧ Kapitaalmunt.vreemd.mag false o g = false ∧ Kapitaalmunt.euro.mag false o g = true ∧
    Kapitaalmunt.gulden.mag true (Datum.nr ⟨2002, 1, 1⟩) none = false ∧ Kapitaalmunt.gulden.mag true (Datum.nr ⟨2001, 12, 31⟩) none = true ∧ Kapitaalmunt.gulden.mag true 0 (some (Datum.nr ⟨2010, 1, 1⟩)) = false ∧
    art2_67c_lid1_tegenwaarde true 2 true = (true, false) := by
  refine ⟨rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- **Honderd aandelen van één gulden worden samen € 45, niet € 45,38.** Afgerond wordt per aandeel. Een nv moet het verschil in een niet-uitkeerbare reserve zetten (art. 2:67a lid 3); art. 2:178a kent zo'n reserve niet. -/
theorem art2_178a_guldens : art2_67a_kapitaal 220371 (List.replicate 100 { bedrag := 100, gestort := 100 }) = ⟨4500, 4500, 4500⟩ ∧ naarEuro 220371 10000 = 4538 ∧ (art2_67a_verschil 4500 4538 0).nietUitkeerbaar = 38 ∧ art2_67a_magAfronden 220371 100 45 = true ∧ art2_67a_magAfronden 220371 100 53 = false ∧
    art2_67b_geldig [true] 1 10 = true ∧ art2_67b_geldig [true] 1 9 = false ∧ art2_67b_geldig [false] 0 9 = false := by decide

/-! ## Inschrijven (art. 2:180) -/

/-- Art. 2:180 lid 1: de bestuurders deden wat moet: de vennootschap doen inschrijven en authentieke afschriften van de akte en van de aangehechte stukken (art. 2:204) neerleggen. Anders dan bij de nv is er geen opgave van kosten. -/
@[artikel "2:180" 1]
def art2_180_lid1_voldaan (ingeschreven afschriftAkte afschriftStukken : Bool) : Bool := art2_69_lid1_voldaan ingeschreven afschriftAkte afschriftStukken true

/-- Art. 2:180 lid 2: deze bestuurder is naast de bv hoofdelijk aansprakelijk voor een "tijdens hun bestuur verrichte rechtshandeling waardoor de vennootschap wordt verbonden" (`bindt`) op dit moment: de eerste opgave is nog niet gedaan of de
afschriften van lid 1 ontbreken nog. -/
@[artikel "2:180" 1, artikel "2:180" 2]
def art2_180_bestuurdersAansprakelijk (tijdensZijnBestuur opgave afschriftAkte afschriftStukken : Bool) (bindt : Bool := true) : Bool :=
  bindt && tijdensZijnBestuur && !art2_180_lid1_voldaan opgave afschriftAkte afschriftStukken

/-- **Is de bv opgegeven voor het register, dan is de bestuurder veilig, ook als er nog geen cent is gestort.** Bij een nv blijft hij aansprakelijk tot het minimumkapitaal en een kwart van de aandelen er is. De nv moet bovendien haar oprichtingskosten opgeven, de bv niet. Wie toen nog geen bestuurder was, betaalt niet. -/
theorem art2_180_geenCent : art2_180_bestuurdersAansprakelijk true true true true = false ∧
    ({ gestort := 0, geplaatstBijOprichting := 100, daaropGestort := 0 } : Startstand).bestuurdersAansprakelijk true = true ∧
    art2_69_lid1_voldaan true true true false = false ∧ art2_180_bestuurdersAansprakelijk true false true true = true ∧ art2_180_bestuurdersAansprakelijk true true false true = true ∧
    art2_180_bestuurdersAansprakelijk true true true false = true ∧ art2_180_bestuurdersAansprakelijk false false true true = false ∧ art2_180_bestuurdersAansprakelijk true false false false false = false ∧
    art2_180_lid1_voldaan true true true = true ∧ art2_180_lid1_voldaan false true true = false ∧ art2_180_lid1_voldaan true false true = false ∧ art2_180_lid1_voldaan true true false = false := by decide

/-! ## De bv wordt iets anders (art. 2:181 en 2:182) -/

-- Art. 2:181 lid 1 noemt dezelfde drie rechtsvormen als art. 2:71 lid 1.
attribute [artikel "2:181" 1] art2_71_wordtLid

/-- Een aandeelhouder bij een omzetting van de bv. -/
@[artikel "2:181" 2, artikel "2:181" 3]
structure Omzettingshouder where
  /-- Zijn aandelen zijn stemrechtloos of winstrechtloos. -/
  zonderStemOfWinst : Bool := false
  ingestemd : Bool := false
  schriftelijk : Bool := true
  /-- De dag van het besluit tot omzetting. -/
  besluit : Dag
  /-- De dag waarop de bv hem vertelde dat hij schadeloosstelling kan vragen, en de dag waarop hij dat deed. -/
  meegedeeld : Option Dag := none
  gevraagd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:181 lid 2 en 3: hij heeft recht op schadeloosstelling. Bij omzetting in een nv geldt dat alleen voor aandelen zonder stem of winst; die vervallen dan (`vervallen`). -/
@[artikel "2:181" 2, artikel "2:181" 3]
def Omzettingshouder.schadeloosstelling (h : Omzettingshouder) (nieuw : Rechtsvorm) : Bool :=
  (if nieuw == .naamlozeVennootschap then h.zonderStemOfWinst else [Rechtsvorm.vereniging, .stichting, .cooperatie, .onderlingeWaarborgmaatschappij].contains nieuw) && !h.ingestemd && h.schriftelijk && omzettingsverzoekOpTijd h.besluit h.meegedeeld h.gevraagd

/-- Art. 2:181 lid 3, laatste zin: zijn aandelen zonder stem of winst "vervallen op het moment waarop de omzetting van kracht wordt", als hij bij omzetting in een nv om schadeloosstelling heeft verzocht. Verzoekt hij pas na de omzetting, dan houdt hij ze tot de dag van zijn verzoek. -/
@[artikel "2:181" 3]
def Omzettingshouder.vervallen (h : Omzettingshouder) (nieuw : Rechtsvorm) (vanKracht : Option Dag) (op : Dag) : Bool :=
  nieuw == .naamlozeVennootschap && h.schadeloosstelling nieuw && vanKracht.any (· ≤ op) && h.gevraagd.any (· ≤ op)

/-- **Wie geld vraagt voor zijn stemloze aandelen, is ze kwijt zodra de bv een nv is, en geen dag eerder.** Wie niets vraagt, houdt ze. Bij een omzetting in een vereniging zegt de wet niet dat aandelen vervallen: er zijn er dan geen meer. -/
theorem art2_181_vervallen : let d := Datum.nr ⟨2026, 9, 1⟩; let h : Omzettingshouder := { besluit := d, meegedeeld := some d, gevraagd := some d, zonderStemOfWinst := true }
    h.vervallen .naamlozeVennootschap (some (d + 60)) (d + 60) = true ∧ h.vervallen .naamlozeVennootschap (some (d + 60)) (d + 59) = false ∧ h.vervallen .naamlozeVennootschap none (d + 60) = false ∧
    ({ h with gevraagd := none } : Omzettingshouder).vervallen .naamlozeVennootschap (some d) d = false ∧ ({ h with zonderStemOfWinst := false } : Omzettingshouder).vervallen .naamlozeVennootschap (some d) d = false ∧
    h.vervallen .vereniging (some d) d = false ∧ ({ h with gevraagd := some (d + 20) } : Omzettingshouder).vervallen .naamlozeVennootschap (some d) (d + 19) = false ∧ ({ h with gevraagd := some (d + 20) } : Omzettingshouder).vervallen .naamlozeVennootschap (some d) (d + 20) = true := by decide +kernel

/-- **Wie stemloze aandelen heeft, kan eruit stappen als de bv een nv wordt**, want een nv kent die aandelen niet. Een gewone aandeelhouder kan dat dan niet. Wordt een nv een bv, dan heeft niemand recht op geld. -/
theorem art2_181_stemloos : let d := Datum.nr ⟨2026, 9, 1⟩; let h : Omzettingshouder := { besluit := d - 5, meegedeeld := some d, gevraagd := some (Datum.nr ⟨2026, 10, 1⟩) }
    h.schadeloosstelling .naamlozeVennootschap = false ∧ ({ h with zonderStemOfWinst := true } : Omzettingshouder).schadeloosstelling .naamlozeVennootschap = true ∧ h.schadeloosstelling .stichting = true ∧ h.schadeloosstelling .vereniging = true ∧ h.schadeloosstelling .cooperatie = true ∧
    h.schadeloosstelling .onderlingeWaarborgmaatschappij = true ∧ h.schadeloosstelling .beslotenVennootschap = false ∧ ({ h with gevraagd := some (Datum.nr ⟨2026, 10, 2⟩) } : Omzettingshouder).schadeloosstelling .stichting = false ∧ ({ h with gevraagd := none } : Omzettingshouder).schadeloosstelling .stichting = false ∧
    ({ h with ingestemd := true } : Omzettingshouder).schadeloosstelling .stichting = false ∧ ({ h with schriftelijk := false } : Omzettingshouder).schadeloosstelling .stichting = false ∧ art2_71_schadeloosstelling .beslotenVennootschap false true d (some d) (some d) = false ∧
    ({ h with meegedeeld := none, gevraagd := some (d + 90) } : Omzettingshouder).schadeloosstelling .stichting = true ∧ ({ h with gevraagd := some (d - 6) } : Omzettingshouder).schadeloosstelling .stichting = false ∧
    art2_71_wordtLid .cooperatie (h.schadeloosstelling .cooperatie) = false ∧ art2_71_wordtLid .cooperatie (({ h with gevraagd := none } : Omzettingshouder).schadeloosstelling .cooperatie) = true := by decide +kernel

/-- Art. 2:181 lid 4: het voorstel noemt een deugdelijk vastgesteld bedrag: door onafhankelijke deskundigen, die een eigen waarderingsregel van partijen volgen en van wie het bericht met de oproeping meeging; of zonder deskundigen als statuten of
overeenkomst een duidelijke maatstaf geven. Zijn er toch deskundigen, dan gelden de eisen aan hun bericht gewoon. -/
@[artikel "2:181" 4]
def art2_181_lid4_bedrag (inVoorstel deskundigen berichtMeegezonden : Bool) (volgensEigenRegel : Option Bool) (duidelijkeMaatstaf : Bool) : Bool :=
  inVoorstel && if deskundigen then berichtMeegezonden && volgensEigenRegel.getD true else duidelijkeMaatstaf

/-- Art. 2:181 lid 6: de rechter weigert de machtiging ook als de belangen van houders van stemrechtloze en winstrechtloze aandelen onvoldoende zijn ontzien. -/
@[artikel "2:181" 6]
def art2_181_lid6_toets (o : OmzettingRechtspersoon) (stemOfWinstlozenOnvoldoendeOntzien : Bool) : OmzettingRechtspersoon :=
  { o with belangenTegenstemmersOnvoldoende := o.belangenTegenstemmersOnvoldoende || (o.oud == .beslotenVennootschap && stemOfWinstlozenOnvoldoendeOntzien) }

/-- **Wie niet mag stemmen, wordt door de rechter beschermd**: vergeet de bv de stemlozen, dan gaat de omzetting in een vereniging niet door, ook niet met alle stemmen voor. -/
theorem art2_181_lid6_vergeten :
    let o : OmzettingRechtspersoon :=
      { oud := .beslotenVennootschap, nieuw := .vereniging, besluitOmzetting := some {}, besluitStatutenwijziging := some {},
        aanVereistenStatutenwijzigingVoldaan := true, voorStemmen := 10, uitgebrachteStemmen := 10, notarieleAkteMetNieuweStatuten := true,
        rechtspersoonVerzoektMetNotarieelOntwerp := true, machtigingVerleend := true, notarisVerklaartMachtiging := true }
    (art2_181_lid6_toets o false).vormNa = .vereniging ∧ (art2_181_lid6_toets o true).vormNa = .beslotenVennootschap ∧ (art2_181_lid6_toets { o with oud := .naamlozeVennootschap } true).vormNa = .vereniging ∧ (art2_181_lid6_toets { o with belangenTegenstemmersOnvoldoende := true } false).vormNa = .beslotenVennootschap ∧
    art2_181_lid4_bedrag true true true none false = true ∧ art2_181_lid4_bedrag true true false none false = false ∧ art2_181_lid4_bedrag true true true (some false) false = false ∧ art2_181_lid4_bedrag true false false none true = true ∧ art2_181_lid4_bedrag false true true none true = false ∧
    art2_181_lid4_bedrag true false true none false = false ∧ art2_181_lid4_bedrag true true false none true = false ∧ art2_181_lid4_bedrag true true true (some false) true = false := by decide

/-- Art. 2:182 lid 1: voor deze omzetting geldt het verzet van schuldeisers. -/
@[artikel "2:182" 1]
def art2_182_verzet (nieuw : Rechtsvorm) : Bool := [Rechtsvorm.vereniging, .stichting, .cooperatie, .onderlingeWaarborgmaatschappij].contains nieuw

/-- Art. 2:182 lid 1, 3 en 5: het besluit is op deze dag van kracht, en de akte mag worden verleden. De aankondiging, de twee maanden en het wachten op lopend verzet gaan als bij kapitaalvermindering van een nv (art. 2:100 lid 1, 3 en 5). -/
@[artikel "2:182" 1, artikel "2:182" 3, artikel "2:182" 5]
def art2_182_vanKracht (nieuw : Rechtsvorm) (aangekondigd : Option Dag) (lopendVerzet : Nat) (op : Dag) : Bool := !art2_182_verzet nieuw || ({ aangekondigd, lopendVerzet } : Verminderingsverzet).vanKracht op

/-- Art. 2:182 lid 2–4: de rechter verklaart het verzet gegrond: het gaat om een omzetting van lid 1, het verzoek kwam binnen twee maanden na de aankondiging "met vermelding van de waarborg die wordt verlangd", de schuldeiser heeft niet genoeg waarborgen,
het vermogen biedt geen zekerheid, en de bv gaf ook binnen de termijn van de rechter geen waarborg. -/
@[artikel "2:182" 2, artikel "2:182" 3, artikel "2:182" 4]
def art2_182_gegrond (nieuw : Rechtsvorm) (aangekondigd : Option Dag) (ingediend : Dag) (waarborgVermeld alGenoegWaarborg vermogenGenoeg waarborgGegeven : Bool) : Bool :=
  art2_182_verzet nieuw && ({ aangekondigd } : Verminderingsverzet).gegrond ingediend waarborgVermeld true alGenoegWaarborg vermogenGenoeg waarborgGegeven

attribute [artikel "2:182" 4] art2_100_lid4_bevelWaarborg

/-- **Een schuldeiser van een bv die stichting wordt, hoeft niet uit te leggen waarom hij zich zorgen maakt.** Bij een kapitaalvermindering van een nv moet hij die twijfel wel aannemelijk maken (art. 2:100 lid 3). Wordt de bv een nv, dan is er geen verzet. -/
theorem art2_182_zorgen : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_182_gegrond .stichting (some d) d true false false false = true ∧ ({ aangekondigd := some d } : Verminderingsverzet).gegrond d true false false false false = false ∧ art2_182_gegrond .stichting (some d) d true true false false = false ∧
    art2_182_gegrond .stichting (some d) d true false true false = false ∧ art2_182_gegrond .stichting (some d) d true false false true = false ∧
    art2_182_vanKracht .stichting (some d) 0 (Datum.nr ⟨2026, 11, 2⟩) = false ∧ art2_182_vanKracht .stichting (some d) 0 (Datum.nr ⟨2026, 11, 3⟩) = true ∧ art2_182_vanKracht .vereniging (some d) 1 (Datum.nr ⟨2027, 11, 3⟩) = false ∧ art2_182_vanKracht .cooperatie none 0 (d + 999) = false ∧
    art2_182_vanKracht .onderlingeWaarborgmaatschappij none 0 (d + 999) = false ∧ art2_182_vanKracht .naamlozeVennootschap none 0 d = true ∧ art2_100_lid4_bevelWaarborg true true = true := by decide +kernel

/-- **Wie te laat komt of niet zegt welke waarborg hij wil, verliest zijn verzet.** De twee maanden na 1 september lopen tot en met maandag 2 november, omdat 1 november een zondag is. Tegen een omzetting in een nv kan geen schuldeiser in verzet. -/
theorem art2_182_teLaat : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_182_gegrond .vereniging (some d) (Datum.nr ⟨2026, 11, 2⟩) true false false false = true ∧ art2_182_gegrond .vereniging (some d) (Datum.nr ⟨2026, 11, 3⟩) true false false false = false ∧
    art2_182_gegrond .vereniging (some d) d false false false false = false ∧ art2_182_gegrond .naamlozeVennootschap (some d) d true false false false = false := by decide +kernel

/-! ## Iets anders wordt een bv (art. 2:183) -/

-- Art. 2:183 lid 1 vraagt dezelfde stukken als art. 2:72 lid 2 onder b en c, en lid 2 wacht net als art. 2:72 lid 3 op de opzegmaand van art. 2:36 lid 4.
attribute [artikel "2:183" 1] art2_72_lid2_stukken
attribute [artikel "2:183" 2] art2_72_lid3_kanDoorgaan

/-- Wie na de omzetting een recht op een aandeel in de bv heeft: "een aandeelhouder, een vruchtgebruiker en een pandhouder". -/
@[artikel "2:183" 3]
structure NieuweAandeelhouder where
  /-- Hij heeft het aandeel zelf; `false`: hij is vruchtgebruiker of pandhouder. -/
  houder : Bool := true
  /-- Ingeschreven in het register van art. 2:194. -/
  ingeschreven : Bool := false
  /-- Er zijn aandeelbewijzen uitgegeven; `some b`: zij zijn al dan niet aan de vennootschap afgegeven. -/
  bewijsAfgegeven : Option Bool := none
  /-- Hij krijgt stemrechtloze of winstrechtloze aandelen. -/
  zonderStemOfWinst : Bool := false
  stemtDaarmeeIn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:183 lid 3, laatste zin: hij kan worden ingeschreven: bestaan er aandeelbewijzen, dan alleen "tegen afgifte" daarvan. -/
@[artikel "2:183" 3]
def NieuweAandeelhouder.inschrijvingKan (n : NieuweAandeelhouder) : Bool := n.bewijsAfgegeven.getD true

/-- Art. 2:183 lid 3: (hij kan de rechten uit het aandeel uitoefenen, deze aandelen konden aan hem worden uitgegeven). Een inschrijving zonder afgifte van het bewijs telt niet. De instemming gaat over uitgifte, dus over de aandeelhouder. -/
@[artikel "2:183" 3]
def NieuweAandeelhouder.stand (n : NieuweAandeelhouder) : Bool × Bool := (n.ingeschreven && n.inschrijvingKan, !n.houder || !n.zonderStemOfWinst || n.stemtDaarmeeIn)

/-- **Ook een pandhouder moet na de omzetting eerst in het register staan.** Zolang het oude aandeelbewijs niet terug is, komt niemand erin. -/
theorem art2_183_pandhouder : let p : NieuweAandeelhouder := { houder := false, zonderStemOfWinst := true }
    p.stand = (false, true) ∧ ({ p with ingeschreven := true } : NieuweAandeelhouder).stand = (true, true) ∧ p.inschrijvingKan = true ∧ ({ p with bewijsAfgegeven := some false } : NieuweAandeelhouder).inschrijvingKan = false ∧
    ({ p with bewijsAfgegeven := some true } : NieuweAandeelhouder).inschrijvingKan = true := by decide

/-- **Een coöperatie wordt makkelijker een bv dan een nv: er hoeft geen accountant naar het vermogen te kijken.** Wel moet ieder lid dat moet bijbetalen instemmen, en niemand krijgt tegen zijn zin een aandeel zonder stem. -/
theorem art2_183_cooperatie : let o : OmzettingRechtspersoon := { oud := .cooperatie, nieuw := .beslotenVennootschap }; let d := Datum.nr ⟨2026, 9, 1⟩
    art2_72_lid2_stukken [(false, true), (true, false)] o false = true ∧ art2_72_lid2_stukken [(false, false)] o false = false ∧ art2_72_lid2_stukken [] { o with oud := .stichting } false = false ∧ art2_72_lid2_stukken [] { o with oud := .stichting } true = true ∧
    art2_72_lid3_kanDoorgaan [some d] (Datum.nr ⟨2026, 10, 1⟩) = false ∧ art2_72_lid3_kanDoorgaan [some d] (Datum.nr ⟨2026, 10, 2⟩) = true ∧ NieuweAandeelhouder.stand {} = (false, true) ∧ NieuweAandeelhouder.stand { ingeschreven := true } = (true, true) ∧
    NieuweAandeelhouder.stand { ingeschreven := true, bewijsAfgegeven := some false } = (false, true) ∧ NieuweAandeelhouder.stand { zonderStemOfWinst := true } = (false, false) ∧ NieuweAandeelhouder.stand { zonderStemOfWinst := true, stemtDaarmeeIn := true } = (false, true) := by decide +kernel

/-! ## Ontbinden en naar buiten (art. 2:185, 2:186, 2:189 en 2:189a) -/

/-- Art. 2:185: wat de rechtbank met een verzoek van het openbaar ministerie doet. De gronden van art. 2:74 lid 1 gelden ook voor de bv; de kapitaalgrond niet. `termijn`: de laatste dag die de rechter
gaf om "het verzuim te herstellen"; `hersteld`: de dag waarop dat gebeurde. -/
@[artikel "2:185" 1, artikel "2:185" 2]
def art2_185_beslissing (geenBaten gestaakt : Bool) (termijn hersteld : Option Dag) : OntbindingsbeslissingNv :=
  let herstel := hersteld.map (Ontbindingsherstel.verzuimHersteld, ·)
  if geenBaten then OntbindingsgrondNv.geenBaten.beslissing termijn herstel
  else if gestaakt then OntbindingsgrondNv.gestaakt.beslissing termijn herstel else .afwijzen

attribute [artikel "2:185" 1] art2_74_meldenAanKamer
attribute [artikel "2:186" 1, artikel "2:186" 2] art2_75_voldoet
attribute [artikel "2:189"] art2_78_haaltDrempel
attribute [artikel "2:189a"] Vennootschapsorgaan.orgaan

/-- **Een bv met één cent kapitaal wordt daarom niet ontbonden, een nv wel.** Een lege bv zonder kans om haar doel te halen moet weg; een slapende bv kan blijven. -/
theorem art2_185_slapend : art2_185_beslissing true false none none = .moetOntbinden ∧ art2_185_beslissing true true none none = .moetOntbinden ∧ art2_185_beslissing false true none none = .magOntbinden ∧
    art2_185_beslissing false false none none = .afwijzen ∧ art2_185_beslissing true true (some 30) (some 30) = .afwijzen ∧ art2_185_beslissing false true (some 30) (some 30) = .afwijzen ∧
    art2_185_beslissing true true (some 30) (some 31) = .moetOntbinden ∧
    (OntbindingsgrondNv.teWeinigKapitaal ⟨1, 1, 1⟩ art2_67_minimum).beslissing none none = .moetOntbinden ∧ art2_74_meldenAanKamer .gestaakt = true := by decide

/-- **Op de factuur van een bv staan haar volledige naam en woonplaats**, en wie kapitaal noemt, noemt ook wat er echt is gestort. Een tiende van "het maatschappelijk kapitaal" is ook hier een tiende van wat is geplaatst, en de bank is geen orgaan. -/
theorem art2_186_factuur : art2_75_voldoet .geschrift false false false = false ∧ art2_75_voldoet .geschrift true true false = false ∧ art2_75_voldoet .geschrift true true true = true ∧ art2_78_haaltDrempel ⟨5000, 1000, 1000⟩ 100 10 false = true ∧
    Vennootschapsorgaan.buitenstaander.orgaan = false ∧ Vennootschapsorgaan.soortvergadering.orgaan = true ∧ Vennootschapsorgaan.bestuurEnRaadSamen.orgaan = true := by decide

end Wetgeving.BurgerlijkWetboek
