import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Dagvaarding
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Getuigen

/-!
# Wetboek van Strafvordering, Boek 2, titel VI: het onderzoek op de terechtzitting (art. 268–335)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-! ## Samenstelling en openbaarheid (art. 268–272) -/

/-- Art. 268 lid 2 en 316 lid 2: mag deze rechter meedoen? Wie als rechter-commissaris onderzoek deed niet, op straffe van nietigheid, behalve als hij
door de zittingsrechter zelf is aangewezen en geen verdachte of raadsman bij het verhoor is geweerd. -/
@[artikel "268" 2, artikel "268" 3, artikel "316" 2]
def art268_magZitten (deedOnderzoekAlsRC aangewezenArt316 verdedigingGeweerd : Bool) : Bool :=
  !deedOnderzoekAlsRC || (aangewezenArt316 && !verdedigingGeweerd)

/-- Hoeveel rechters: meervoudig, behalve waar de wet anders bepaalt (art. 268 lid 1). -/
@[artikel "268" 1]
def art268_meervoudig (wettelijkeUitzondering : Bool) : Bool := !wettelijkeUitzondering

/-- De gronden voor gesloten deuren (art. 269 lid 1). -/
@[artikel "269" 1]
inductive GeslotenDeurenGrond where
  | goedeZeden
  | openbareOrde
  | staatsveiligheid
  | minderjarigen
  | persoonlijkeLevenssfeer
  | goedeRechtspleging
  deriving DecidableEq, Repr

/-- Art. 269 lid 1–3: gesloten deuren vragen een grond, het horen van de procesdeelnemers en redenen in het proces-verbaal. -/
@[artikel "269" 1, artikel "269" 2, artikel "269" 3]
def art269_gesloten (grond : Option GeslotenDeurenGrond) (gehoord gemotiveerd : Bool) : Bool := grond.isSome && gehoord && gemotiveerd

/-- Wat een toehoorder van een leeftijd mag (art. 269 lid 4 en 5). -/
@[artikel "269" 5]
inductive Toehoorder where
  | toegelaten
  /-- De voorzitter kan hem weren. -/
  | kanGeweerd
  /-- Alleen in bijzondere gevallen toegelaten. -/
  | inBeginselNiet
  deriving DecidableEq, Repr

/-- Art. 269 lid 5: onder de twaalf in beginsel niet; onder de achttien kan de voorzitter weren, behalve slachtoffers van twaalf tot achttien. -/
@[artikel "269" 4, artikel "269" 5]
def art269_toehoorder (leeftijd : Nat) (slachtoffer : Bool) : Toehoorder :=
  if leeftijd < 12 then .inBeginselNiet else if leeftijd < 18 && !slachtoffer then .kanGeweerd else .toegelaten

/-- **Een slachtoffer van elf mag er in beginsel niet bij zijn**, een van twaalf mag niet worden geweerd. -/
theorem art269_slachtoffer : art269_toehoorder 11 true = .inBeginselNiet ∧ art269_toehoorder 12 true = .toegelaten := by decide

/-- Wat de rechter niet mag doen (art. 271): vragen naar onvrije verklaringen toelaten, of blijk geven van zijn overtuiging. -/
@[artikel "270", artikel "271" 1, artikel "271" 2]
def art271_correct (onvrijeVraagToegelaten blijkVanOvertuiging : Bool) : Bool := !onvrijeVraagToegelaten && !blijkVanOvertuiging

/-- Art. 272: de voorzitter of een aangewezen lid leidt het onderzoek; vragen lopen alleen om klemmende redenen via hem. -/
@[artikel "272" 1, artikel "272" 2, artikel "272" 3]
def art272_viaVoorzitter (klemmendeRedenen bevel : Bool) : Bool := klemmendeRedenen && bevel

/-! ## De verdachte (art. 273–280) -/

/-- Art. 273 lid 1 en 2: identiteit vaststellen, en vermanen dat hij niet hoeft te antwoorden. -/
@[artikel "273" 1, artikel "273" 2]
def art273_begin (identiteitVastgesteld cautie : Bool) : Bool := identiteitVastgesteld && cautie

/-- Art. 273 lid 3: verwijdering na vruchteloze waarschuwing; de zaak gaat op tegenspraak door. -/
@[artikel "273" 3]
def art273_verwijderen (verstoort vruchteloosGewaarschuwd : Bool) : Bool := verstoort && vruchteloosGewaarschuwd

/-- Hoe de behandeling verloopt. -/
@[artikel "279" 2, artikel "280" 1]
inductive Behandelwijze where
  | tegenspraak
  | verstek
  deriving DecidableEq, Repr

/-- De stand van zaken als de zaak wordt uitgeroepen. -/
@[artikel "278" 1, artikel "278" 2, artikel "278" 3, artikel "278" 4, artikel "279" 1]
structure Verschijning where
  verschenen : Bool
  uitreikingGeldig : Bool := true
  /-- Art. 278 lid 2: moet hij komen omdat hij vastzit (art. 258a)? -/
  plicht : Verschijningsplicht := {}
  /-- Art. 278 lid 2: zonder onderzoek van de zaak zelf blijkt al dat de tenlastelegging nietig, de rechtbank onbevoegd of de officier niet-ontvankelijk is. -/
  formeelEinde : Bool := false
  /-- Art. 278 lid 3: de rechtbank wil hem erbij hebben. -/
  aanwezigheidGewenst : Bool := false
  /-- Art. 278 lid 4: hij wil zich zelf verdedigen, vroeg uitstel en kreeg dat. -/
  uitstelVerleend : Bool := false
  /-- Art. 279 lid 1: een advocaat verklaart uitdrukkelijk gemachtigd te zijn. -/
  gemachtigdeAdvocaat : Bool := false
  deriving DecidableEq, Repr

/-- Wat de rechtbank doet als de verdachte wel of niet komt. -/
inductive Verschijningsgevolg where
  | dagvaardingNietig
  /-- Schorsing en een bevel tot medebrenging (art. 278 lid 2). -/
  | schorsingEnMedebrenging
  /-- Schorsing en nieuwe oproeping (art. 278 lid 5); de rechtbank kan ook medebrenging gelasten (lid 3). -/
  | schorsing
  | behandelen (b : Behandelwijze)
  deriving DecidableEq, Repr

/-- Art. 278–280: eerst de geldigheid van de uitreiking, dan de plicht te verschijnen, dan de wens hem te zien of het uitstel, dan de gemachtigde advocaat, en
anders verstek. -/
@[artikel "278" 1, artikel "278" 2, artikel "278" 3, artikel "278" 4, artikel "278" 5, artikel "279" 1, artikel "279" 2, artikel "280" 1]
def Verschijning.gevolg (v : Verschijning) : Verschijningsgevolg :=
  if v.verschenen then .behandelen .tegenspraak
  else if !v.uitreikingGeldig then .dagvaardingNietig
  else if v.plicht.geldt && !v.formeelEinde then .schorsingEnMedebrenging
  else if v.aanwezigheidGewenst || v.uitstelVerleend then .schorsing
  else if v.gemachtigdeAdvocaat then .behandelen .tegenspraak
  else .behandelen .verstek

/-- **Verschijnen heelt een ongeldige uitreiking**: art. 278 lid 1 onderzoekt de uitreiking alleen als de verdachte wegblijft. -/
theorem art278_verschijningHeelt (v : Verschijning) (h : v.verschenen = true) : v.gevolg = .behandelen .tegenspraak := by
  simp [Verschijning.gevolg, h]

/-- Een gemachtigde advocaat redt een ongeldige uitreiking naar de letter niet: de nietigheid staat voorop. -/
theorem art278_advocaatHeeltNiet (v : Verschijning) (h : v.verschenen = false) (u : v.uitreikingGeldig = false) :
    v.gevolg = .dagvaardingNietig := by
  simp [Verschijning.gevolg, h, u]

/-- **Een verdachte die vastzit en moet komen, kan zich niet door zijn advocaat laten vervangen** (art. 279 lid 1: "onverminderd" art. 278 lid 2 en 3), en
verstek is er ook niet: hij wordt gehaald. -/
theorem art278_advocaatVervangtNiet (v : Verschijning) (h : v.verschenen = false) (u : v.uitreikingGeldig = true) (p : v.plicht.geldt = true)
    (e : v.formeelEinde = false) : v.gevolg = .schorsingEnMedebrenging := by
  simp [Verschijning.gevolg, h, u, p, e]

/-- De leden van art. 278 waarbij de zaak wordt geschorst tot een nieuwe oproeping: de wens hem te zien (lid 3) en het verleende uitstel (lid 4). -/
@[artikel "278" 3, artikel "278" 4]
def art278_nieuweOproeping : List Nat := [3, 4]

/-- De leden die art. 278 lid 5 daarvoor noemt: "bij toepassing van het tweede lid of inwilliging van het verzoek, bedoeld in het derde lid". -/
@[artikel "278" 5]
def art278_lid5_genoemd : List Nat := [2, 3]

/-- **Art. 278 lid 5 wijst sinds 1 juli 2024 een lid te laag.** Er kwam een nieuw lid 2 tussen, maar lid 5 is niet aangepast: voor het verleende uitstel van
lid 4 staat er naar de letter geen schorsing meer. `Verschijning.gevolg` volgt de bedoeling. -/
@[verkeerdeVerwijzing in "278" lid 5, staat "278" lid 2 en "278" lid 3, bedoeld "278" lid 3 en "278" lid 4]
theorem art278_lid5_verschoven : art278_nieuweOproeping = art278_lid5_genoemd.map (· + 1) ∧ art278_lid5_genoemd.contains 4 = false ∧
    ({ verschenen := false, uitstelVerleend := true } : Verschijning).gevolg = .schorsing := by decide

/-- Art. 280 lid 2 en 3: verschijnt hij of zijn gemachtigde alsnog, dan vervalt het verstek en begint het onderzoek opnieuw. -/
@[artikel "280" 2, artikel "280" 3]
def art280_verstekVervalt (alsnogVerschenen gemachtigdeAlsnog : Bool) : Bool := alsnogVerschenen || gemachtigdeAlsnog

/-- Een tolk op de zitting (art. 274–276). -/
@[artikel "274" 1, artikel "274" 2, artikel "275" 1, artikel "276" 2, artikel "276" 3]
structure Zittingstolk where
  aanwezig : Bool
  /-- Art. 276 lid 2: neemt hij in een andere hoedanigheid deel? -/
  andereHoedanigheid : Bool := false
  /-- Beëdigd tolk volgens de Wet beëdigde tolken en vertalers. -/
  wbtv : Bool := false
  beedigdDoorVoorzitter : Bool := false
  gewraakt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 275 en 276: kan het onderzoek doorgaan met deze tolk? -/
@[artikel "274" 1, artikel "274" 3, artikel "275" 1, artikel "276" 1, artikel "276" 2, artikel "276" 3, artikel "276" 4]
def Zittingstolk.bruikbaar (t : Zittingstolk) : Bool :=
  t.aanwezig && !t.andereHoedanigheid && (t.wbtv || t.beedigdDoorVoorzitter) && !t.gewraakt

/-- Art. 274 lid 2 en 275 lid 2: wat niet is vertolkt, telt niet tegen de verdachte. Wie niet kan spreken mag schriftelijk antwoorden. -/
@[artikel "274" 2, artikel "275" 2]
def art275_teltTegenVerdachte (tolkNodig vertolkt : Bool) : Bool := !tolkNodig || vertolkt

/-! ## Schorsing en verwijzing (art. 277, 281–285 en 319–324) -/

/-- Art. 277 en 281 lid 1–4: het onderzoek gaat onafgebroken door, met onderbrekingen voor rust en omvang; schorsing in het belang van het
onderzoek, met redenen en een volledig proces-verbaal. -/
@[artikel "277" 1, artikel "277" 2, artikel "281" 1, artikel "281" 3, artikel "281" 4]
def art281_schorsen (belangOnderzoek redenenVermeld : Bool) : Bool := belangOnderzoek && redenenVermeld

/-- Een schorsing terwijl de verdachte in voorlopige hechtenis zit, in dagen. -/
@[artikel "282" 2, artikel "282" 3]
structure HechtenisSchorsing where
  dagen : Nat
  klemmendeRedenen : Bool
  deriving DecidableEq, Repr

/-- Art. 282 lid 1–3: in de regel een maand, om klemmende redenen hoogstens drie; bij onbepaalde tijd geldt dat als uiterste termijn. -/
@[artikel "282" 1, artikel "282" 2, artikel "282" 3, artikel "282b" 1]
def HechtenisSchorsing.toegestaan (s : HechtenisSchorsing) : Bool :=
  decide (s.dagen ≤ art136_maand 1) || (s.klemmendeRedenen && decide (s.dagen ≤ art136_maand 3))

/-- Een schorsing van meer dan negentig dagen kan niet. -/
theorem art282_maximum (s : HechtenisSchorsing) (h : s.toegestaan = true) : s.dagen ≤ 90 := by
  have e1 : art136_maand 1 = 30 := rfl
  have e3 : art136_maand 3 = 90 := rfl
  simp only [HechtenisSchorsing.toegestaan, e1, e3, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-- **Achter elkaar kan een zaak met een gedetineerde verdachte onbeperkt worden aangehouden.** De termijn mag telkens worden verlengd (art. 281
lid 2) en art. 282 begrenst alleen elke schorsing apart. Samen met art. 66 lid 2 heeft de voorlopige hechtenis na het begin van de zitting dus geen
maximum. -/
@[artikel "281" 2]
theorem art282_geenTotaal (n : Nat) : ∃ l : List HechtenisSchorsing,
    l.all (·.toegestaan) = true ∧ n ≤ (l.map (·.dagen)).sum := by
  refine ⟨List.replicate n ⟨30, false⟩, ?_, ?_⟩
  · simp only [List.all_replicate]; split
    · rfl
    · decide
  · rw [List.map_replicate, List.sum_replicate_nat]; show n ≤ n * 30; omega

/-- Art. 282 lid 4: is de gevangenhouding aan haar einde, dan kan de officier schorsing vorderen als hij dat bij de dagvaarding aankondigde: de
"pro-formazitting". -/
@[artikel "282" 4]
def art282_proForma (hechtenisOpMaximum aangekondigd : Bool) : Bool := hechtenisOpMaximum && aangekondigd

/-- Hoe het onderzoek na een schorsing of verwijzing verdergaat. -/
@[artikel "322" 1, artikel "322" 2, artikel "322" 3]
inductive Hervatting where
  | inDeStand
  | opnieuw
  deriving DecidableEq, Repr

/-- Art. 281 lid 5 en 322 lid 1–3: hervatten in de stand van de schorsing, tenzij de rechtbank anders beveelt of de samenstelling is gewijzigd en niet
beide partijen instemmen. -/
@[artikel "281" 5, artikel "322" 1, artikel "322" 2, artikel "322" 3]
def art322_hervatting (bevelOpnieuw samenstellingGewijzigd beidenStemmenIn : Bool) : Hervatting :=
  if bevelOpnieuw || (samenstellingGewijzigd && !beidenStemmenIn) then .opnieuw else .inDeStand

/-- Beslissingen die ook bij een nieuw onderzoek blijven staan (art. 322 lid 4): over de uitreiking, preliminaire verweren, wijziging van de
tenlastelegging en getuigen of deskundigen. -/
@[artikel "322" 4]
inductive Zittingsbeslissing where
  | uitreiking
  | preliminairVerweer
  | wijzigingTenlastelegging
  | getuigenOfDeskundigen
  | andere
  deriving DecidableEq, Repr

@[artikel "322" 4, artikel "282b" 5]
def Zittingsbeslissing.blijftInStand (b : Zittingsbeslissing) : Bool := b != .andere

/-- Art. 282a: verwijzen naar de politierechter; zat die al in de kamer, dan gaat het onderzoek gewoon verder. -/
@[artikel "282a" 1, artikel "282a" 2, artikel "282a" 3]
def art282a_hervatting (politierechterZatInKamer beidenStemmenIn : Bool) : Hervatting := art322_hervatting false (!politierechterZatInKamer) beidenStemmenIn

/-- Verwijzen om zaken te verenigen (art. 282b, sinds 1 januari 2026). -/
@[artikel "282b" 1, artikel "282b" 2]
structure Vereniging where
  /-- Op vordering van de officier of op verzoek van de verdachte; niet ambtshalve. -/
  gevraagd : Bool
  /-- Bij een andere, bevoegde rechtbank is een zaak in onderzoek. -/
  zaakBijAndereBevoegde : Bool
  goedeRechtsbedeling : Bool
  /-- Lid 2: de officier en de aanwezige verdachte zijn gehoord. -/
  gehoord : Bool := true
  gemotiveerd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 282b lid 1 en 2: mag de rechtbank verwijzen? Zit de verdachte vast, dan geldt art. 282 voor de schorsing. -/
@[artikel "282b" 1, artikel "282b" 2]
def Vereniging.verwijzen (v : Vereniging) : Bool :=
  v.gevraagd && v.zaakBijAndereBevoegde && v.goedeRechtsbedeling && v.gehoord && v.gemotiveerd

/-- Art. 282b lid 3 en 4: de zaak gaat pas over als de andere rechtbank instemt; dan volgt een oproeping op de bestaande tenlastelegging. -/
@[artikel "282b" 3, artikel "282b" 4]
def Vereniging.overgedragen (v : Vereniging) (andereStemtIn : Bool) : Bool := v.verwijzen && andereStemtIn

/-- **De andere rechtbank kan een verwijzing tegenhouden.** Wat er dan met de verwezen zaak gebeurt, staat niet in art. 282b. -/
theorem art282b_instemmingNodig (v : Vereniging) : v.overgedragen false = false := by simp [Vereniging.overgedragen]

/-- Art. 282b lid 6: na de verwijzing begint het onderzoek opnieuw, tenzij officier en verdachte instemmen met doorgaan waar het was. -/
@[artikel "282b" 6]
def art282b_hervatting (beidenStemmenIn : Bool) : Hervatting := if beidenStemmenIn then .inDeStand else .opnieuw

/-- De nieuwe rechtbank wordt behandeld als een gewijzigde samenstelling (art. 322 lid 3) en als een politierechter die niet in de kamer zat (art. 282a). -/
theorem art282b_alsGewijzigdeSamenstelling (b : Bool) :
    art282b_hervatting b = art322_hervatting false true b ∧ art282b_hervatting b = art282a_hervatting false b := by cases b <;> decide

/-- Wat de verdachte meteen kan aanvoeren (art. 283 lid 1). -/
@[artikel "283" 1]
inductive PreliminairVerweer where
  | dagvaardingNietig
  | rechtbankOnbevoegd
  | officierNietOntvankelijk
  deriving DecidableEq, Repr

/-- Art. 283 lid 1–6: gegrond verweer eindigt de zaak; ontijdig (niet te beoordelen zonder de zaak zelf) of ongegrond: verder. Ambtshalve kan het ook,
na horen. -/
@[artikel "283" 1, artikel "283" 2, artikel "283" 3, artikel "283" 4, artikel "283" 5, artikel "283" 6]
def art283_eindigt (zonderOnderzoekVanDeZaak gegrond : Bool) : Bool := zonderOnderzoekVanDeZaak && gegrond

/-- Art. 284 en 285: na de voordracht voegen wat gevoegd had moeten worden; splitsen als verband of belang ontbreekt. Bij verschillende zittingen
volgt voeging alleen in het belang van het onderzoek. -/
@[artikel "284" 1, artikel "284" 2, artikel "285" 1, artikel "285" 2, artikel "285" 3]
def art285_splitsen (verband belangOnderzoek : Bool) : Bool := !verband || !belangOnderzoek

/-- Art. 319 en 320: wie wordt opgeroepen voor de nadere zitting? Wie de aanzegging hoorde niet; bij schorsing voor onbepaalde tijd iedereen die nog
niet is gehoord. -/
@[artikel "319" 1, artikel "319" 2, artikel "320" 1, artikel "320" 3]
def art319_opnieuwOproepen (onbepaaldeTijd aanwezigBijAanzegging : Bool) : Bool := onbepaaldeTijd || !aanwezigBijAanzegging

/-- Art. 319 lid 3 en 320 lid 2: een al gehoorde getuige komt terug, tenzij niemand door weigering wordt geschaad. -/
@[artikel "319" 3, artikel "320" 2]
def art319_terugroepen (gevraagd geschaad : Bool) : Bool := gevraagd && geschaad

/-- Art. 324: tijdelijk heropenen voor spoedeisende maatregelen; art. 325: een tolk voor de uitspraak alleen als de verdachte zegt te komen. -/
@[artikel "324" 1, artikel "324" 2, artikel "325"]
def art325_tolkVoorUitspraak (uitspraakLater verdachteKomt : Bool) : Bool := uitspraakLater && verdachteKomt

/-! ## Verhoor (art. 286–300) -/

/-- Art. 286: de voorzitter ondervraagt de verdachte; daarna mogen rechters, officier, raadsman en medeverdachte vragen stellen. Onderzocht wordt of de
verklaring op eigen wetenschap berust. -/
@[artikel "286" 1, artikel "286" 2, artikel "286" 3, artikel "286" 4, artikel "286" 5, artikel "286" 6]
def art286_volgorde (medeverdachten : List Nat) (gekozen : List Nat) : Bool := gekozen.isPerm medeverdachten

/-- Een getuige om wie wordt gevraagd, die er niet is (art. 287 en 288). -/
@[artikel "287" 1, artikel "287" 3, artikel "288" 1, artikel "288" 3]
structure AfwezigeGetuige where
  /-- Art. 287 lid 3 a: de officier riep hem niet op of weigerde (art. 264 lid 1). -/
  nietOpgeroepen : Bool
  /-- Art. 287 lid 3 b: opgeroepen maar weggebleven. -/
  weggebleven : Bool
  verdachteVerzoekt : Bool
  rechtbankWenst : Bool := false
  /-- Art. 288 lid 1 a. -/
  onaannemelijkBinnenTermijn : Bool := false
  /-- Art. 288 lid 1 b. -/
  gezondheidWeegtZwaarder : Bool := false
  /-- Art. 288 lid 1 c. -/
  niemandGeschaad : Bool := false
  /-- Art. 288 lid 3. -/
  beidenZienAf : Bool := false
  deriving DecidableEq, Repr

/-- Art. 288 lid 1 en 3: mag de rechtbank van oproeping afzien? -/
@[artikel "288" 1, artikel "288" 3, artikel "288" 4]
def AfwezigeGetuige.magAfzien (g : AfwezigeGetuige) : Bool :=
  g.onaannemelijkBinnenTermijn || g.gezondheidWeegtZwaarder || g.niemandGeschaad || g.beidenZienAf

/-- Art. 287 lid 3: moet de rechtbank (opnieuw) oproepen, behoudens art. 288? -/
@[artikel "287" 3, artikel "288" 1]
def AfwezigeGetuige.oproepen (g : AfwezigeGetuige) : Bool :=
  ((g.nietOpgeroepen && (g.verdachteVerzoekt || g.rechtbankWenst)) || g.weggebleven) && !g.magAfzien

/-- Art. 287 lid 2 en 4: een verschenen getuige wordt gehoord, tenzij beide partijen afzien of een grond van art. 288 lid 1 b of c geldt. Dat hij te
laat zou komen (a) kan bij een aanwezige niet. -/
@[artikel "287" 2, artikel "287" 4]
def art287_horen (beidenZienAf gezondheid niemandGeschaad : Bool) : Bool := !(beidenZienAf || gezondheid || niemandGeschaad)

/-- Art. 288 lid 2: weigert de officier wegens toegezegde anonimiteit en is er nog geen status, dan gaat de zaak naar de rechter-commissaris, tenzij de
door de verdachte opgegeven getuige gemist kan worden. -/
@[artikel "288" 2]
def art288_naarRC (geweigerdOpToezegging statusVastgesteld doorVerdachteOpgegeven nietGeschaad : Bool) : Bool :=
  geweigerdOpToezegging && !statusVastgesteld && !(doorVerdachteOpgegeven && nietGeschaad)

/-- Art. 288a en 289: volgorde en afzondering; getuigen wachten apart en praten niet met elkaar. -/
@[artikel "288a" 1, artikel "288a" 2, artikel "289" 1, artikel "289" 2, artikel "289" 3, artikel "289" 4]
def art289_afgezonderd (nogTeHoren eersteGetuige verlofTijdelijkWeg : Bool) : Bool := nogTeHoren && !eersteGetuige && !verlofTijdelijkWeg

/-- Art. 290 lid 1–3: naam, beroep en verwantschap vragen, tenzij overlast of belemmering in het beroep dreigt. -/
@[artikel "290" 1, artikel "290" 2, artikel "290" 3]
def art290_vragenNaarPersonalia (overlastDreigt rechtbankBepaaltAnders : Bool) : Bool := !(overlastDreigt && rechtbankBepaaltAnders)

/-- Art. 290 lid 4 en 5: op de zitting wordt iedere getuige beëdigd, behalve wie jonger is dan zestien of de eed niet begrijpt; art. 216a geldt
hier. Een lijst met gronden zoals bij de rechter-commissaris (art. 216) is er niet. -/
@[artikel "290" 4, artikel "290" 5]
def art290_vorm (g : Gehoorde) : Waarheidsvorm := { g with noodzakelijkGeacht := true }.vorm

/-- Een volwassen getuige staat op de zitting altijd onder ede, ook als de rechter-commissaris hem niet had beëdigd. -/
theorem art290_altijdOnderEde (g : Gehoorde) (l : 16 ≤ g.leeftijd) (b : g.beseftEedOnvoldoende = false) : art290_vorm g = .beedigd := by
  have : ¬ g.leeftijd < 16 := by omega
  simp [art290_vorm, Gehoorde.vorm, this, b]

/-- Art. 291: een getuige geeft op wat hij heeft waargenomen en waarom hij het weet. -/
@[artikel "291"]
def art291_opgave (waarneming redenenVanWetenschap : Bool) : Bool := waarneming && redenenVanWetenschap

/-- Wie de getuige het eerst ondervraagt (art. 292 lid 1–4). -/
@[artikel "292" 1, artikel "292" 2, artikel "292" 3, artikel "292" 4, artikel "292" 5]
inductive EersteVrager where
  | voorzitter
  | verdachte
  deriving DecidableEq, Repr

@[artikel "292" 1, artikel "292" 4]
def art292_eerste (nogNietGehoordInVooronderzoek opVerzoekVerdachte : Bool) : EersteVrager :=
  if nogNietGehoordInVooronderzoek && opVerzoekVerdachte then .verdachte else .voorzitter

/-- Art. 293: de rechtbank kan een vraag van een partij beletten; partijen mogen vooraf opmerkingen maken. -/
@[artikel "293" 1, artikel "293" 2]
def art293_vraagTelt (belet : Bool) : Bool := !belet

/-- Gijzeling op de zitting (art. 294 lid 1), in dagen. -/
@[artikel "294" 1, artikel "294" 2]
structure Zittingsgijzeling where
  weigertZonderGrond : Bool
  dringendNoodzakelijk : Bool
  /-- Lid 2: getuige én advocaat gehoord. -/
  gehoord : Bool
  duur : Nat
  voorgeleidNa : Nat
  deriving DecidableEq, Repr

/-- Art. 294 lid 1–4: hoogstens dertig dagen, met voorgeleiding binnen veertien. Geen rechtsmiddel tegen het bevel. -/
@[artikel "294" 1, artikel "294" 2, artikel "294" 3, artikel "294" 4]
def Zittingsgijzeling.toegestaan (g : Zittingsgijzeling) : Bool :=
  g.weigertZonderGrond && g.dringendNoodzakelijk && g.gehoord && decide (g.duur ≤ 30) && decide (g.voorgeleidNa ≤ 14)

/-- **Op de zitting eindigt de gijzeling van een zwijgende getuige na dertig dagen, bij de rechter-commissaris nooit vanzelf** (`art222_geenMaximum`). -/
theorem art294_korterDanVooronderzoek : (∀ z : Zittingsgijzeling, z.toegestaan = true → z.duur ≤ 30) ∧
    ∃ g : Getuigengijzeling, g.toegestaan = true ∧ 30 < g.bevelen.sum := by
  refine ⟨fun z h => ?_, ⟨true, true, 0, 0, [12, 12, 12]⟩, by decide, by decide⟩
  simp only [Zittingsgijzeling.toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

/-- Art. 295: bij verdenking van meineed: onderzoek, proces-verbaal met de verklaring, voorlezen en doorgeven aan de officier. -/
@[artikel "295" 1, artikel "295" 2, artikel "295" 3, artikel "295" 4, artikel "295" 5]
def art295_onderzoek (beedigd verdacht bevel : Bool) : Bool := beedigd && verdacht && bevel

/-- Art. 296: weg na de verklaring alleen met toestemming van beide partijen; bij gevreesde overlast is die van de verdachte niet nodig. -/
@[artikel "296" 1, artikel "296" 2]
def art296_magGaan (rechtbank officier verdachte overlastDreigt : Bool) : Bool := rechtbank && officier && (verdachte || overlastDreigt)

/-- Art. 297 en 300: buiten aanwezigheid van de verdachte horen kan, maar hij hoort daarna onmiddellijk wat er is gebeurd. -/
@[artikel "297" 1, artikel "297" 2, artikel "297" 3, artikel "297" 4, artikel "300" 1, artikel "300" 2]
def art297_voortzetten (verdachteWeggestuurd ingelicht : Bool) : Bool := !verdachteWeggestuurd || ingelicht

/-- Art. 299: de regels over getuigen gelden ook voor deskundigen, behalve waar art. 51m afwijkt. -/
@[artikel "299"]
def art299_geldtVoorDeskundige (art51mWijktAf : Bool) : Bool := !art51mWijktAf

/-! ## Stukken, voorwerpen en spreekrecht (art. 301–310) -/

/-- Hoe een stuk op de zitting is behandeld (art. 301). -/
@[artikel "301" 1, artikel "301" 3]
inductive Stukbehandeling where
  | voorgelezen
  /-- De voorzitter gaf de korte inhoud; `verzetGegrond`: een partij verzette zich op redelijke gronden. -/
  | korteInhoud (verzetGegrond : Bool)
  | nietBesproken
  deriving DecidableEq, Repr

/-- Art. 301: mag het stuk tegen de verdachte worden gebruikt? -/
@[artikel "301" 1, artikel "301" 2, artikel "301" 3, artikel "301" 4]
def Stukbehandeling.tegenVerdachte : Stukbehandeling → Bool
  | .voorgelezen => true
  | .korteInhoud verzetGegrond => !verzetGegrond
  | .nietBesproken => false

/-- Een niet-besproken stuk mag wel in het voordeel van de verdachte worden gebruikt: lid 4 verbiedt alleen gebruik "ten bezware". -/
def Stukbehandeling.voorVerdachte (_ : Stukbehandeling) : Bool := true

/-- Wie vragen stelt aan de spreekgerechtigde (art. 302). -/
@[artikel "302"]
def art302_rechtstreeks (rechter : Bool) : Bool := rechter

/-- Art. 303 lid 2: komt een opgeroepen slachtoffer of nabestaande twee keer niet, dan kan de rechtbank afzien van horen. -/
@[artikel "303" 2]
def art303_afzien (keerNietVerschenen : Nat) : Bool := decide (2 ≤ keerNietVerschenen)

/-- Art. 309 en 310: een lijst van inbeslaggenomen voorwerpen, met de opbrengst van verkochte; de rechtbank kan de reclassering inschakelen
(art. 147). -/
@[artikel "309" 1, artikel "309" 2, artikel "310"]
def art309_opLijst (opGrondVan94 teruggegeven : Bool) : Bool := opGrondVan94 && !teruggegeven

/-! ## Requisitoir, pleidooi en wijziging van de tenlastelegging (art. 311–318) -/

/-- Wie op de zitting het woord voert (art. 311 lid 1–5). -/
@[artikel "311" 1, artikel "311" 2, artikel "311" 3]
inductive Zittingsspreker where
  | officier
  | verdachte
  deriving DecidableEq, Repr

/-- Art. 311 lid 4: het laatste woord is op straffe van nietigheid voor de verdachte. `gelegenheid`: hij kreeg de kans, ook als hij niet sprak. -/
@[artikel "311" 1, artikel "311" 2, artikel "311" 3, artikel "311" 4, artikel "311" 5]
def art311_geldig (beurten : List Zittingsspreker) : Bool := beurten.getLast? == some .verdachte

/-- Na elke nieuwe beurt van de officier moet de verdachte opnieuw het woord krijgen. -/
theorem art311_naOfficier (b : List Zittingsspreker) : art311_geldig (b ++ [.officier]) = false ∧ art311_geldig (b ++ [.officier, .verdachte]) = true := by
  constructor <;> simp [art311_geldig] <;> decide

/-- Hoe de tenlastelegging op de zitting verandert (art. 312–314a). -/
@[artikel "312", artikel "313" 1, artikel "314a" 1]
inductive Wijziging where
  /-- Art. 312: strafverzwarende omstandigheden, mondeling. -/
  | strafverzwarend
  /-- Art. 313: schriftelijke vordering. -/
  | gewijzigd (schriftelijk zelfdeFeit : Bool)
  /-- Art. 314a: aanvullen van een korte omschrijving tot de eisen van art. 261. -/
  | aanvulling
  deriving DecidableEq, Repr

/-- Art. 312, 313 en 314a: is de wijziging toelaatbaar? Bij art. 314a geldt de grens van hetzelfde feit niet: lid 2 zondert die volzin uit. -/
@[artikel "312", artikel "313" 1, artikel "313" 2, artikel "314a" 1, artikel "314a" 2]
def Wijziging.toelaatbaar : Wijziging → Bool
  | .strafverzwarend | .aanvulling => true
  | .gewijzigd schriftelijk zelfdeFeit => schriftelijk && zelfdeFeit

/-- **Wie langer vastzat, is met minder zekerheid gedagvaard**: wie op het hechtenisbevel is gedagvaard (art. 261 lid 3) kan op de zitting een
andere omschrijving krijgen zonder de grens van "hetzelfde feit", die ieder ander beschermt. -/
theorem art314a_zonderZelfdeFeit : Wijziging.aanvulling.toelaatbaar = true ∧ (Wijziging.gewijzigd true false).toelaatbaar = false := by decide

/-- Art. 314 lid 1: bij verstek meteen doorgaan alleen als de verdachte redelijkerwijs niet wordt geschaad; anders betekenen. -/
@[artikel "314" 1]
def art314_verstekDoorgaan (geschaad : Bool) : Bool := !geschaad

/-- Art. 314 lid 2: aanstonds doorgaan met een aanwezige verdachte vraagt toestemming; anders schorsen zo nodig. -/
@[artikel "314" 2]
def art314_doorgaan (schorsingNodig toestemming : Bool) : Bool := !schorsingNodig || toestemming

/-- Art. 315, 316 en 318: de rechtbank beveelt wat zij noodzakelijk vindt: getuigen, stukken, deskundigen, onderzoek door de rechter-commissaris of
een schouw elders. -/
@[artikel "315" 1, artikel "315" 2, artikel "315" 3, artikel "316" 1, artikel "316" 3, artikel "318" 1, artikel "318" 2, artikel "318" 3]
def art315_bevel (noodzakelijk : Bool) : Bool := noodzakelijk

/-- Art. 317: observatie bij een gedetineerde verdachte, op advies van een deskundige en na horen; art. 198 geldt. -/
@[artikel "317" 1, artikel "317" 2, artikel "317" 3]
def art317_observatie (voorlopigeHechtenis noodzakelijk andersMogelijk deskundigenoordeel gehoord : Bool) : Bool :=
  voorlopigeHechtenis && noodzakelijk && !andersMogelijk && deskundigenoordeel && gehoord

/-! ## Proces-verbaal en beslissingen (art. 326–331) -/

/-- Art. 326 en 327a: moet het proces-verbaal volledig zijn? Bij verstek zonder bekendheid met de zitting, als er getuigen, deskundigen of een
benadeelde partij waren, en na een gewoon rechtsmiddel of verzoek (art. 365c). -/
@[artikel "326" 1, artikel "326" 2, artikel "326" 3, artikel "326" 4, artikel "327a" 1, artikel "327a" 2, artikel "327a" 3, artikel "327a" 4]
def art327a_volledig (verstek zittingBekend getuigenOfBenadeelde rechtsmiddelOfVerzoek : Bool) : Bool :=
  (verstek && !zittingBekend && getuigenOfBenadeelde) || rechtsmiddelOfVerzoek

/-- Art. 327: het proces-verbaal wordt binnen de termijn van art. 365 lid 1 (twee keer vierentwintig uur) ondertekend; tijd in minuten. -/
@[artikel "327"]
def art327_opTijd (minuten : Nat) : Bool := decide (minuten ≤ etmaal 2)

/-- Art. 328–330: elke partij kan een beslissing vragen; de ander wordt gehoord; niet beslissen geeft nietigheid. -/
@[artikel "328", artikel "329", artikel "330"]
def art330_nietig (gevraagd bevoegdheidUitDeWet beslist : Bool) : Bool := gevraagd && bevoegdheidUitDeWet && !beslist

/-- Art. 331: de raadsman heeft elke bevoegdheid van de verdachte, als die aanwezig is of hij gemachtigd is; toestemming en horen gelden alleen voor wie
op de zitting is. -/
@[artikel "331" 1, artikel "331" 2]
def art331_raadsmanBevoegd (verdachteAanwezig gemachtigd : Bool) : Bool := verdachteAanwezig || gemachtigd

/-! ## De benadeelde partij op de zitting (art. 332–335) -/

/-- Wat de benadeelde partij kan doen (art. 334). -/
@[artikel "334" 1, artikel "334" 2, artikel "334" 3]
inductive BenadeeldeHandeling where
  | stukkenOverleggen
  | getuigeAanbrengen
  | vraagOverVordering
  | andereVraag
  | toelichting
  deriving DecidableEq, Repr

/-- Art. 334: **de benadeelde partij mag geen getuigen aanbrengen**, wel stukken overleggen, vragen over haar vordering stellen en toelichten. -/
@[artikel "334" 1, artikel "334" 2, artikel "334" 3]
def BenadeeldeHandeling.toegestaan : BenadeeldeHandeling → Bool
  | .stukkenOverleggen | .vraagOverVordering | .toelichting => true
  | .getuigeAanbrengen | .andereVraag => false

/-- Art. 332, 333 en 335: kennelijk niet-ontvankelijk kan meteen worden uitgesproken; anders tegelijk met de einduitspraak. De rechtbank kan een
afwezige benadeelde partij laten oproepen. -/
@[artikel "332", artikel "333", artikel "335"]
def art335_gelijkMetEinduitspraak (kennelijkNietOntvankelijk : Bool) : Bool := !kennelijkNietOntvankelijk

end Wetgeving.WetboekVanStrafvordering
