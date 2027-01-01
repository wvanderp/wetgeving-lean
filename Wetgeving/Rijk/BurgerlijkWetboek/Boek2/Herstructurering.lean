import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap

/-!
# Burgerlijk Wetboek Boek 2, titel 7: wat fusie, splitsing en omzetting delen (1): wie, stukken en aankondiging

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:308 geldt voor de hele titel. De andere regels staan in afdeling 2 (fusie) en komen met andere woorden of termijnen terug in afdeling 4 (splitsing) en
bij de grensoverschrijdende varianten. Wat daar afwijkt, is een argument: het blad van de aankondiging, wie nog meer inzage heeft, bij wie de stukken langer
liggen. Verzet, besluit, akte en vernietiging staan in `HerstructureringBesluit.lean`. "Partij" is hier elke rechtspersoon die aan de fusie of splitsing meedoet.

Hangt er een eis aan een feit, dan moet het worden opgegeven, of is de standaardwaarde "niet gedaan". Wie iets vergeet in te vullen, voldoet dus niet vanzelf.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:313 lid 2: "meer dan zes maanden": eindigt het boekjaar op 31 december, dan is nederlegging op 30 juni nog op tijd en op 1 juli niet meer. Andere
  lezing: 1 juli is precies zes maanden en dus ook nog op tijd.
- Art. 2:313 lid 2: is er nog nooit een jaarrekening vastgesteld, dan is er geen "laatste boekjaar … waarover" dat is gebeurd en geldt de plicht niet. Andere
  lezing: juist dan is een opstelling nodig.
- Art. 2:314 lid 2: "nog zes maanden nadien" begint met de dag waarop de fusie van kracht wordt; die dag telt mee.
- Art. 2:314 lid 2, eerste zin: "de stukken, met inbegrip van jaarrekeningen en jaarverslagen die niet ter openbare inzage hoeven te liggen": op kantoor ligt ook een tussentijdse
  vermogensopstelling die niet openbaar hoeft te zijn. Andere lezing: alleen jaarrekeningen en jaarverslagen worden daar genoemd, dus een niet openbare opstelling hoeft er niet te liggen.
- Art. 2:314 lid 2, tweede zin: "de leden of aandeelhouders" en wie een bijzonder recht heeft, zien de stukken bij hun eigen rechtspersoon, en na de fusie ook bij de verkrijger als hun eigen
  rechtspersoon een van de partijen was. Andere lezing: wie bij een van de partijen hoort, kan ook voor de fusie al bij elke partij terecht.
- Art. 2:314 lid 2, vierde zin: alleen "een lid of aandeelhouder" kan met een elektronisch afschrift instemmen; een ander krijgt het op papier. Andere lezing:
  ook wie een bijzonder recht heeft, kan instemmen.
- Art. 2:314 lid 3: het adres hoort in elke aankondiging zodra er bij een van de partijen stukken "krachtens lid 2" liggen; een stichting die met haar eigen bv fuseert, noemt dus het adres
  van de bv. Andere lezing: een stichting hoeft nooit een adres te noemen.
- Art. 2:314 lid 3 met 2:316 lid 2 en 2:317 lid 2: de maand loopt na de aankondiging van "de nederlegging of openbaarmaking van het voorstel tot fusie". Nodig zijn dus het voorstel bij het register en een goede
  aankondiging. Ontbreekt er een ander stuk, zoals een jaarverslag, dan loopt de termijn toch, maar kan de akte niet zolang het er niet is (art. 2:318 lid 2). Andere lezing: de aankondiging telt pas als alle stukken er liggen.
- Art. 2:314 lid 1 en 2: een vergeten stuk mag later worden aangevuld (`Titel7Aanvulling`), zonder nieuwe aankondiging en zonder nieuwe maand, want het voorstel zelf verandert niet (lid 5). Het moet er uiterlijk op de dag van de akte
  liggen. De wet zegt niet dat het er voor het besluit moet zijn. Dit geldt ook voor de stukken van de accountants (art. 2:328 lid 5) en het bericht van de deskundigen (art. 2:330a lid 2), want daarvoor geldt art. 2:314 ook. Andere lezing: "Tegelijkertijd" in lid 2 maakt te laat neerleggen onherstelbaar, en dan moet de hele nederlegging met aankondiging opnieuw.
- Art. 2:314 lid 4: "onmiddellijk na ontvangst" is dezelfde dag.
- Art. 2:314 lid 5 met 2:316 lid 2: verzet dat is gedaan voordat het voorstel werd gewijzigd, telt ook voor het gewijzigde voorstel en houdt de akte tegen. Andere lezing: het was gericht tegen
  een voorstel dat er niet meer is, en de schuldeiser moet opnieuw in verzet komen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voor wie titel 7 geldt (art. 2:308) -/

/-- Art. 2:308 lid 1: titel 7 is van toepassing op "de vereniging, de coöperatie, de onderlinge waarborgmaatschappij, de stichting, de naamloze vennootschap en
de besloten vennootschap met beperkte aansprakelijkheid". -/
@[artikel "2:308" 1]
def art2_308_lid1_vorm : Rechtsvorm → Bool
  | .vereniging | .cooperatie | .onderlingeWaarborgmaatschappij | .stichting | .naamlozeVennootschap | .beslotenVennootschap => true
  | .personenvennootschap | .natuurlijkPersoon => false

/-- Art. 2:308 lid 2: niet op "verenigingen zonder volledige rechtsbevoegdheid" (art. 2:30) en "verenigingen van appartementseigenaars". -/
@[artikel "2:308" 2]
def art2_308_lid2_uitgezonderd (v : Rechtsvorm) (o : Organisatie) (vanAppartementseigenaars : Bool) : Bool :=
  v == .vereniging && (!art2_30_volledigRechtsbevoegd o || vanAppartementseigenaars)

/-- Art. 2:308 lid 1 en 2 samen. -/
@[artikel "2:308" 1, artikel "2:308" 2]
def art2_308_geldt (v : Rechtsvorm) (o : Organisatie) (vanAppartementseigenaars : Bool) : Bool :=
  art2_308_lid1_vorm v && !art2_308_lid2_uitgezonderd v o vanAppartementseigenaars

/-- **Titel 7 geldt voor elke rechtspersoon van art. 2:3**, en niet voor een vennootschap onder firma of een eenmanszaak. -/
theorem art2_308_alleRechtspersonen (v : Rechtsvorm) : art2_308_lid1_vorm v = art2_3_rechtspersoon v := by cases v <;> rfl

/-- **Een buurtclub zonder notariële statuten kan niet fuseren, en een vereniging van eigenaars ook niet.** De notaris maakt voor de club het verschil, voor de
vereniging van eigenaars niet. Een stichting of bv raakt de uitzondering nooit. -/
theorem art2_308_buurtclub (s : Statuten) (o : Organisatie) (b : Bool) :
    let club : Organisatie := { heeftLeden := true, meerzijdigOpgericht := true, notarieleAkte := true, statuten := some s }
    art2_308_geldt .vereniging club false = true ∧ art2_308_geldt .vereniging { club with notarieleAkte := false } false = false ∧
    art2_308_geldt .vereniging { club with statuten := none } false = false ∧ art2_308_geldt .vereniging club true = false ∧
    art2_308_geldt .stichting o b = true ∧ art2_308_geldt .beslotenVennootschap o b = true ∧ art2_308_geldt .personenvennootschap o b = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een vennootschap bij een grensoverschrijdende fusie of splitsing (art. 2:308 lid 3 en 4). -/
@[artikel "2:308" 3, artikel "2:308" 4]
inductive Titel7Vennootschap where
  /-- Een Nederlandse rechtsvorm. -/
  | nederlands (vorm : Rechtsvorm)
  | europeseCooperatie
  /-- Een kapitaalvennootschap naar buitenlands recht; `euOfEer`: van een andere lidstaat van de Europese Unie of de Europese Economische Ruimte. -/
  | buitenlandseKapitaalvennootschap (euOfEer : Bool)
  /-- Een coöperatieve vennootschap naar buitenlands recht. -/
  | buitenlandseCooperatie (euOfEer : Bool)
  deriving DecidableEq, Repr

/-- Een Nederlandse naamloze of besloten vennootschap. -/
def Titel7Vennootschap.nvOfBv (v : Titel7Vennootschap) : Bool := v == .nederlands .naamlozeVennootschap || v == .nederlands .beslotenVennootschap

/-- Art. 2:308 lid 3: een nv, bv of Europese coöperatieve vennootschap "die fuseert met een kapitaalvennootschap of coöperatieve vennootschap naar het recht van
een andere lidstaat". Welke combinatie mag, zegt afdeling 3A. -/
@[artikel "2:308" 3]
def art2_308_lid3_fusie (zelf ander : Titel7Vennootschap) : Bool :=
  (zelf.nvOfBv || zelf == .europeseCooperatie) && (ander == .buitenlandseKapitaalvennootschap true || ander == .buitenlandseCooperatie true)

/-- Art. 2:308 lid 4, eerste zin: een splitsende nv of bv, als bij de splitsing "een of meer kapitaalvennootschappen worden opgericht" naar het recht van een
andere lidstaat. -/
@[artikel "2:308" 4]
def art2_308_lid4_splitsend (splitsend : Titel7Vennootschap) (opgericht : List Titel7Vennootschap) : Bool :=
  splitsend.nvOfBv && opgericht.contains (.buitenlandseKapitaalvennootschap true)

/-- Art. 2:308 lid 4, tweede zin: een nv of bv die "als verkrijgende vennootschap wordt opgericht" bij splitsing van een kapitaalvennootschap naar het recht van
een andere lidstaat. -/
@[artikel "2:308" 4]
def art2_308_lid4_verkrijgend (verkrijgend splitsend : Titel7Vennootschap) (bijSplitsingOpgericht : Bool) : Bool :=
  verkrijgend.nvOfBv && bijSplitsingOpgericht && splitsend == .buitenlandseKapitaalvennootschap true

/-- **Een bv kan met een Duitse GmbH fuseren, maar niet met een Zwitserse**, en een stichting met geen van beide. De Europese coöperatie doet alleen bij fusie
mee. Een buitenlandse coöperatie ook: bij een splitsing telt zij niet, niet als wie wordt opgericht en niet als wie zich splitst. -/
theorem art2_308_lid3_duitsland (b : Bool) :
    let bv := Titel7Vennootschap.nederlands .beslotenVennootschap; let nv := Titel7Vennootschap.nederlands .naamlozeVennootschap
    let gmbh := Titel7Vennootschap.buitenlandseKapitaalvennootschap true; let zwitsers := Titel7Vennootschap.buitenlandseKapitaalvennootschap false
    art2_308_lid3_fusie bv gmbh = true ∧ art2_308_lid3_fusie nv (.buitenlandseCooperatie true) = true ∧ art2_308_lid3_fusie .europeseCooperatie gmbh = true ∧
    art2_308_lid3_fusie bv zwitsers = false ∧ art2_308_lid3_fusie bv (.buitenlandseCooperatie false) = false ∧ art2_308_lid3_fusie bv nv = false ∧
    art2_308_lid3_fusie (.nederlands .stichting) gmbh = false ∧ art2_308_lid3_fusie (.nederlands .stichting) zwitsers = false ∧
    art2_308_lid4_splitsend bv [nv, gmbh] = true ∧ art2_308_lid4_splitsend bv [nv, zwitsers] = false ∧ art2_308_lid4_splitsend .europeseCooperatie [gmbh] = false ∧
    art2_308_lid4_splitsend bv [.buitenlandseCooperatie true] = false ∧
    art2_308_lid4_verkrijgend nv gmbh true = true ∧ art2_308_lid4_verkrijgend nv gmbh false = false ∧ art2_308_lid4_verkrijgend nv zwitsers true = false ∧
    art2_308_lid4_verkrijgend .europeseCooperatie gmbh b = false ∧ art2_308_lid4_verkrijgend nv (.buitenlandseCooperatie true) b = false := by cases b <;> decide

/-! ## Rechtsvorm en toestand (art. 2:310) -/

/-- Art. 2:310 lid 1 en 3: dezelfde rechtsvorm; "de naamloze en de besloten vennootschap" tellen als dezelfde. -/
@[artikel "2:310" 1, artikel "2:310" 3]
def Rechtsvorm.zelfdeInTitel7 (a b : Rechtsvorm) : Bool :=
  a == b || ((Titel7Vennootschap.nederlands a).nvOfBv && (Titel7Vennootschap.nederlands b).nvOfBv)

/-- **Een nv en een bv tellen als één rechtsvorm, een vereniging en een coöperatie niet**, al gelden voor een coöperatie veel regels van de vereniging. -/
theorem art2_310_lid3_nvEnBv (a : Rechtsvorm) : a.zelfdeInTitel7 a = true ∧ Rechtsvorm.naamlozeVennootschap.zelfdeInTitel7 .beslotenVennootschap = true ∧
    Rechtsvorm.beslotenVennootschap.zelfdeInTitel7 .naamlozeVennootschap = true ∧ Rechtsvorm.vereniging.zelfdeInTitel7 .cooperatie = false ∧
    Rechtsvorm.beslotenVennootschap.zelfdeInTitel7 .stichting = false ∧ Rechtsvorm.stichting.zelfdeInTitel7 .naamlozeVennootschap = false := by
  cases a <;> decide

/-- Of een partij failliet is of surseance van betaling heeft (Faillissementswet). -/
@[artikel "2:310" 6]
inductive Titel7Insolventie where
  | geen | faillissement | surseance
  deriving DecidableEq, Repr

vereist Faillissementswet art "1" voor Titel7Insolventie omdat "art. 2:310 lid 6: faillissement"
vereist Faillissementswet art "214" voor Titel7Insolventie omdat "art. 2:310 lid 6: surseance van betaling"

/-- De toestand van een partij op de dag waarop de akte wordt verleden. -/
@[artikel "2:310" 5, artikel "2:310" 6]
structure Titel7Toestand where
  ontbonden : Bool := false
  /-- "reeds uit hoofde van de vereffening een uitkering is gedaan". -/
  uitkeringUitVereffening : Bool := false
  insolventie : Titel7Insolventie := .geen
  deriving DecidableEq, Repr

/-- Art. 2:310 lid 5: "Een ontbonden rechtspersoon mag niet fuseren, indien reeds uit hoofde van de vereffening een uitkering is gedaan." -/
@[artikel "2:310" 5]
def Titel7Toestand.uitgekeerdNaOntbinding (t : Titel7Toestand) : Bool := t.ontbonden && t.uitkeringUitVereffening

/-- Art. 2:310 lid 6: niet "gedurende faillissement of surséance van betaling". -/
@[artikel "2:310" 6]
def Titel7Toestand.insolvent (t : Titel7Toestand) : Bool := t.insolventie != .geen

/-- **Een ontbonden vereniging kan nog fuseren zolang er niets is uitgekeerd.** Een failliete niet, en een met surseance ook niet. -/
theorem art2_310_lid5_6_toestand : ({ ontbonden := true } : Titel7Toestand).uitgekeerdNaOntbinding = false ∧
    ({ ontbonden := true, uitkeringUitVereffening := true } : Titel7Toestand).uitgekeerdNaOntbinding = true ∧ ({} : Titel7Toestand).uitgekeerdNaOntbinding = false ∧
    ({ uitkeringUitVereffening := true } : Titel7Toestand).uitgekeerdNaOntbinding = false ∧ ({} : Titel7Toestand).insolvent = false ∧
    ({ insolventie := .faillissement } : Titel7Toestand).insolvent = true ∧ ({ insolventie := .surseance } : Titel7Toestand).insolvent = true := by decide

/-! ## De ondertekening van het voorstel (art. 2:312 lid 3 en 4) -/

/-- De handtekening van één bestuurder of commissaris onder het voorstel. -/
@[artikel "2:312" 3, artikel "2:312" 4]
inductive Titel7Handtekening where
  | gezet
  /-- `redenVermeld`: daarvan is "onder opgave van reden melding gemaakt". -/
  | ontbreekt (redenVermeld : Bool)
  deriving DecidableEq, Repr

/-- De handtekening staat er, of het voorstel zegt waarom niet. -/
@[artikel "2:312" 3, artikel "2:312" 4]
def Titel7Handtekening.inOrde : Titel7Handtekening → Bool
  | .gezet => true
  | .ontbreekt redenVermeld => redenVermeld

/-- Wie van één partij tekent en goedkeurt. Bestuurders en commissarissen zijn nummers. -/
@[artikel "2:312" 3, artikel "2:312" 4]
structure Titel7Ondertekening where
  /-- Alle bestuurders van deze partij. -/
  bestuur : List Nat
  /-- Wat er onder het voorstel staat, per bestuurder of commissaris. Wie hier niet in staat, tekende niet en is ook niet genoemd. -/
  handtekeningen : List (Nat × Titel7Handtekening)
  /-- De raad van commissarissen: keurde hij het voorstel goed, en alle commissarissen. `none`: er is er geen. -/
  raad : Option (Bool × List Nat)
  deriving DecidableEq, Repr

/-- Van ieder van deze leden staat de handtekening er, of de reden waarom niet. Een bestuur of raad zonder leden kan niet tekenen. -/
@[artikel "2:312" 3, artikel "2:312" 4]
def Titel7Ondertekening.allen (o : Titel7Ondertekening) (leden : List Nat) : Bool := !leden.isEmpty && leden.all fun n => (o.handtekeningen.lookup n).any (·.inOrde)

/-- Art. 2:312 lid 3 en 4, eerste zin: alle bestuurders tekenen; "Tenzij alle fuserende rechtspersonen verenigingen of stichtingen zijn" keurt de raad van
commissarissen het voorstel goed en tekenen de commissarissen mee. `vormen`: de rechtsvormen van alle partijen. -/
@[artikel "2:312" 3, artikel "2:312" 4]
def titel7VoorstelGetekend (vormen : List Rechtsvorm) (os : List Titel7Ondertekening) : Bool :=
  os.all fun o => o.allen o.bestuur && (vormen.all [Rechtsvorm.vereniging, .stichting].contains || o.raad.all fun (goedgekeurd, leden) => goedgekeurd && o.allen leden)

/-- **Weigert een bestuurder te tekenen, dan moet het voorstel zeggen waarom.** Zegt de raad van commissarissen nee, dan is er bij een bv of coöperatie geen
voorstel; bij twee stichtingen maakt dat voor dit artikel niet uit. -/
theorem art2_312_lid3_4_weigeraar : let bvs := [Rechtsvorm.beslotenVennootschap, .beslotenVennootschap]; let st := [Rechtsvorm.stichting, .stichting]; let ja := Titel7Handtekening.gezet
    let t (twee : Titel7Handtekening) : Titel7Ondertekening := { bestuur := [1, 2], handtekeningen := [(1, ja), (2, twee)], raad := none }
    let r (goed : Bool) (vier : Titel7Handtekening) : Titel7Ondertekening := { bestuur := [1], handtekeningen := [(1, ja), (3, ja), (4, vier)], raad := some (goed, [3, 4]) }
    titel7VoorstelGetekend bvs [t (.ontbreekt true)] = true ∧ titel7VoorstelGetekend st [t (.ontbreekt false)] = false ∧ titel7VoorstelGetekend st [t ja, t (.ontbreekt false)] = false ∧
    titel7VoorstelGetekend bvs [r true (.ontbreekt true)] = true ∧ titel7VoorstelGetekend bvs [r false ja] = false ∧
    titel7VoorstelGetekend bvs [r true (.ontbreekt false)] = false ∧ titel7VoorstelGetekend st [r false ja] = true ∧
    titel7VoorstelGetekend [.vereniging, .stichting] [r false ja] = true ∧ titel7VoorstelGetekend [.vereniging, .beslotenVennootschap] [r false ja] = false ∧
    titel7VoorstelGetekend [.cooperatie, .cooperatie] [r false ja] = false := by decide

/-- **Wie wordt vergeten, maakt het voorstel onvolledig.** Van elke bestuurder en elke commissaris staat er een handtekening of een reden. Alleen zeggen dat de raad het goedkeurde, zonder één
commissaris eronder, is niet genoeg. -/
theorem art2_312_lid3_4_vergeten : let bvs := [Rechtsvorm.beslotenVennootschap, .beslotenVennootschap]; let ja := Titel7Handtekening.gezet
    let o : Titel7Ondertekening := { bestuur := [1, 2], handtekeningen := [(1, ja), (2, ja), (3, ja), (4, ja)], raad := some (true, [3, 4]) }
    titel7VoorstelGetekend bvs [o] = true ∧ titel7VoorstelGetekend bvs [{ o with handtekeningen := [(1, ja), (3, ja), (4, ja)] }] = false ∧
    titel7VoorstelGetekend bvs [{ o with handtekeningen := [(1, ja), (2, ja), (3, ja)] }] = false ∧ titel7VoorstelGetekend bvs [{ o with handtekeningen := [(1, ja), (2, ja)] }] = false ∧
    titel7VoorstelGetekend bvs [{ o with bestuur := [] }] = false ∧ titel7VoorstelGetekend bvs [{ o with raad := some (true, []) }] = false := by decide

/-! ## De toelichting (art. 2:313 lid 1) -/

/-- Wat in de schriftelijke toelichting van het bestuur staat. -/
@[artikel "2:313" 1]
inductive Titel7Toelichtingsonderdeel where
  | redenen
  /-- "de verwachte gevolgen voor de werkzaamheden". -/
  | gevolgenWerkzaamheden
  | juridisch | economisch | sociaal
  deriving DecidableEq, Repr

/-- Art. 2:313 lid 1: de toelichting is schriftelijk en geeft "de redenen … met een uiteenzetting over de verwachte gevolgen voor de werkzaamheden en een
toelichting uit juridisch, economisch en sociaal oogpunt". -/
@[artikel "2:313" 1]
def titel7ToelichtingVolledig (schriftelijk : Bool) (onderdelen : List Titel7Toelichtingsonderdeel) : Bool :=
  schriftelijk && [Titel7Toelichtingsonderdeel.redenen, .gevolgenWerkzaamheden, .juridisch, .economisch, .sociaal].all onderdelen.contains

/-- **Een toelichting die alleen over geld gaat, is niet genoeg.** Elk van de vijf onderdelen moet erin staan, en op papier of in een bestand. -/
theorem art2_313_lid1_vijfOnderdelen (o : Titel7Toelichtingsonderdeel) :
    let alle := [Titel7Toelichtingsonderdeel.redenen, .gevolgenWerkzaamheden, .juridisch, .economisch, .sociaal]
    titel7ToelichtingVolledig true alle = true ∧ titel7ToelichtingVolledig false alle = false ∧ titel7ToelichtingVolledig true (alle.filter (· != o)) = false := by
  cases o <;> decide

/-! ## Verse cijfers (art. 2:313 lid 2 en 5) -/

/-- Wat bepaalt of een partij verse cijfers moet maken. -/
@[artikel "2:313" 2, artikel "2:313" 5]
structure Titel7Boekjaarstand where
  /-- De laatste dag van het laatste boekjaar waarover een jaarrekening of andere financiële verantwoording is vastgesteld. -/
  eindeLaatsteVastgesteld : Option Dag
  /-- De dag van "nederlegging of openbaarmaking van het voorstel". -/
  voorstelNeergelegd : Dag
  /-- Lid 5: voldoet aan de eisen voor halfjaarlijkse verslaggeving van art. 5:25d Wft; dat artikel staat nog niet in Lean. -/
  halfjaarlijksVerslagWft : Bool := false
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "5:25d" voor Titel7Boekjaarstand omdat "art. 2:313 lid 5: de halfjaarlijkse financiële verslaggeving"

/-- Art. 2:313 lid 2, eerste zin, en lid 5: het bestuur maakt een jaarrekening of tussentijdse vermogensopstelling, als het laatste boekjaar met vastgestelde
cijfers "meer dan zes maanden" voor de nederlegging is verstreken. -/
@[artikel "2:313" 2, artikel "2:313" 5]
def Titel7Boekjaarstand.tussentijdsNodig (b : Titel7Boekjaarstand) : Bool :=
  !b.halfjaarlijksVerslagWft && b.eindeLaatsteVastgesteld.any fun e => decide (maandenNaAfloop e 6 < b.voorstelNeergelegd)

/-- Art. 2:313 lid 2, tweede zin: "op ten vroegste de eerste dag van de derde maand voor de maand waarin zij wordt neergelegd". -/
@[artikel "2:313" 2]
def titel7VroegsteStand (neergelegd : Dag) : Dag :=
  let d := Kalender.datumVan neergelegd
  if d.maand ≤ 3 then Datum.nr ⟨d.jaar - 1, d.maand + 9, 1⟩ else Datum.nr ⟨d.jaar, d.maand - 3, 1⟩

/-- De verse cijfers die het bestuur maakte. -/
@[artikel "2:313" 2]
structure Titel7Tussenstand where
  /-- Een volledige jaarrekening; anders een tussentijdse vermogensopstelling, waarvoor de derde en vierde zin gelden. -/
  jaarrekening : Bool := false
  standPer : Dag
  neergelegd : Dag
  /-- "de indeling en de waarderingsmethoden die in de laatst vastgestelde jaarrekening … zijn toegepast". -/
  zelfdeIndeling : Bool := false
  zelfdeWaardering : Bool := false
  /-- Er wordt "gemotiveerd" van afgeweken. -/
  gemotiveerd : Bool := false
  /-- "de aktuele waarde belangrijk afwijkt van de boekwaarde". -/
  actueleWaardeWijktBelangrijkAf : Bool := false
  /-- "de krachtens de wet of de statuten te reserveren bedragen", en wat daarvan is opgenomen. -/
  teReserverenWet : Nat
  teReserverenStatuten : Nat
  opgenomenWet : Nat := 0
  opgenomenStatuten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 2:313 lid 2, tweede tot en met vierde zin: de verse cijfers zijn goed. -/
@[artikel "2:313" 2]
def Titel7Tussenstand.inOrde (t : Titel7Tussenstand) : Bool :=
  decide (titel7VroegsteStand t.neergelegd ≤ t.standPer) && decide (t.standPer ≤ t.neergelegd) && (t.jaarrekening ||
    ((t.zelfdeIndeling && t.zelfdeWaardering) || (t.gemotiveerd && t.actueleWaardeWijktBelangrijkAf)) &&
      t.opgenomenWet == t.teReserverenWet && t.opgenomenStatuten == t.teReserverenStatuten)

/-- Een opstelling met dezelfde indeling en waardering, en zonder verplichte reserves. -/
def titel7Voorbeeldstand (standPer neergelegd : Dag) : Titel7Tussenstand := { standPer, neergelegd, zelfdeIndeling := true, zelfdeWaardering := true, teReserverenWet := 0, teReserverenStatuten := 0 }

/-- **Met de cijfers over 2025 kan het voorstel tot en met 30 juni 2026 worden neergelegd; op 1 juli zijn er verse cijfers nodig.** Een boekjaar tot en met
31 augustus 2027 telt tot en met 29 februari 2028. Een beursfonds met halfjaarcijfers hoeft niets extra's te maken, en zonder vastgestelde cijfers loopt er geen termijn. -/
theorem art2_313_lid2_zesMaanden : let b : Titel7Boekjaarstand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), Datum.nr ⟨2026, 7, 1⟩, false⟩
    b.tussentijdsNodig = true ∧ { b with voorstelNeergelegd := Datum.nr ⟨2026, 6, 30⟩ }.tussentijdsNodig = false ∧
    { b with halfjaarlijksVerslagWft := true }.tussentijdsNodig = false ∧ { b with eindeLaatsteVastgesteld := none }.tussentijdsNodig = false ∧
    (Titel7Boekjaarstand.mk (some (Datum.nr ⟨2027, 8, 31⟩)) (Datum.nr ⟨2028, 2, 29⟩) false).tussentijdsNodig = false ∧
    (Titel7Boekjaarstand.mk (some (Datum.nr ⟨2027, 8, 31⟩)) (Datum.nr ⟨2028, 3, 1⟩) false).tussentijdsNodig = true := by decide +kernel

/-- **Cijfers die in augustus worden neergelegd, mogen niet ouder zijn dan 1 mei**; op welke dag van augustus maakt niet uit. In maart is de grens 1 december van
het jaar ervoor, in april 1 januari. -/
theorem art2_313_lid2_derdeMaand : titel7VroegsteStand (Datum.nr ⟨2026, 8, 1⟩) = Datum.nr ⟨2026, 5, 1⟩ ∧ titel7VroegsteStand (Datum.nr ⟨2026, 8, 31⟩) = Datum.nr ⟨2026, 5, 1⟩ ∧
    titel7VroegsteStand (Datum.nr ⟨2026, 3, 31⟩) = Datum.nr ⟨2025, 12, 1⟩ ∧ titel7VroegsteStand (Datum.nr ⟨2026, 4, 1⟩) = Datum.nr ⟨2026, 1, 1⟩ ∧
    titel7VroegsteStand (Datum.nr ⟨2026, 1, 15⟩) = Datum.nr ⟨2025, 10, 1⟩ := by decide +kernel

/-- **Een andere waardering mag alleen met uitleg, en alleen omdat de actuele waarde belangrijk afwijkt.** Cijfers van een dag te vroeg of van na de nederlegging
tellen niet, en een vergeten reserve is fout. Voor een volledige jaarrekening geldt alleen de eis over de dag. -/
theorem art2_313_lid2_opstelling : let t : Titel7Tussenstand := { standPer := Datum.nr ⟨2026, 5, 1⟩, neergelegd := Datum.nr ⟨2026, 8, 20⟩, zelfdeIndeling := true, zelfdeWaardering := true, teReserverenWet := 10, teReserverenStatuten := 5, opgenomenWet := 10, opgenomenStatuten := 5 }
    t.inOrde = true ∧ { t with standPer := Datum.nr ⟨2026, 4, 30⟩ }.inOrde = false ∧ { t with standPer := Datum.nr ⟨2026, 8, 20⟩ }.inOrde = true ∧
    { t with standPer := Datum.nr ⟨2026, 8, 21⟩ }.inOrde = false ∧
    { t with zelfdeWaardering := false }.inOrde = false ∧ { t with zelfdeIndeling := false }.inOrde = false ∧
    { t with zelfdeWaardering := false, gemotiveerd := true }.inOrde = false ∧ { t with zelfdeWaardering := false, actueleWaardeWijktBelangrijkAf := true }.inOrde = false ∧
    { t with zelfdeWaardering := false, gemotiveerd := true, actueleWaardeWijktBelangrijkAf := true }.inOrde = true ∧
    { t with opgenomenWet := 0 }.inOrde = false ∧ { t with opgenomenStatuten := 0 }.inOrde = false ∧
    { t with jaarrekening := true, zelfdeIndeling := false, opgenomenWet := 0 }.inOrde = true ∧
    { t with jaarrekening := true, standPer := Datum.nr ⟨2026, 4, 30⟩ }.inOrde = false := by decide +kernel

/-! ## De stukken (art. 2:314 lid 1 en 2) -/

/-- Een afgesloten boekjaar van een partij. "Jaarrekening" is ook een andere financiële verantwoording. -/
@[artikel "2:314" 1]
structure Titel7Boekjaar where
  jaar : Nat
  /-- De jaarrekening is vastgesteld. -/
  vastgesteld : Bool := true
  /-- Er hoort een accountantsverklaring bij. -/
  accountantsverklaring : Bool
  /-- De jaarrekening ligt (misschien onverplicht) ter inzage, of moet dat. -/
  jaarrekeningLigt : Bool := false
  jaarrekeningMoet : Bool
  /-- Hetzelfde voor de accountantsverklaring: die kan besloten zijn terwijl de jaarrekening openbaar is. -/
  verklaringLigt : Bool := false
  verklaringMoet : Bool
  /-- Er is een jaarverslag, en dat ligt ter inzage of moet dat. -/
  jaarverslag : Bool
  verslagLigt : Bool := false
  verslagMoet : Bool
  deriving DecidableEq, Repr

/-- Een soort aandelen in een bv (art. 2:216 lid 7 en 2:228 lid 5). -/
@[artikel "2:326", artikel "2:330a" 1]
inductive Titel7Aandeelsoort where
  | gewoon | winstrechtloos | stemrechtloos
  deriving DecidableEq, Repr

/-- Een stuk van de accountant van een partij over de ruilverhouding. -/
@[artikel "2:328" 5]
inductive Titel7Accountantsstuk where
  | verklaring (partij : Nat)
  | verslag (partij : Nat)
  deriving DecidableEq, Repr

/-- Een stuk bij het voorstel; een partij is een nummer. -/
@[artikel "2:314" 1, artikel "2:314" 2]
inductive Titel7Stuk where
  /-- Lid 1 onder a. -/
  | voorstel
  /-- Lid 1 onder b. -/
  | jaarrekening (partij jaar : Nat)
  | accountantsverklaring (partij jaar : Nat)
  /-- Lid 1 onder c. -/
  | jaarverslag (partij jaar : Nat)
  /-- Lid 1 onder d: een tussentijdse vermogensopstelling of niet vastgestelde jaarrekening. -/
  | tussentijds (partij : Nat)
  /-- Lid 2: de toelichting van het bestuur. -/
  | toelichting (partij : Nat)
  /-- Art. 2:328 lid 5: de verklaring en het verslag van een accountant. -/
  | accountant (stuk : Titel7Accountantsstuk)
  /-- Art. 2:330a lid 2: het bericht van de deskundigen over de waarde van deze aandelen in een verdwijnende vennootschap. -/
  | deskundigenbericht (vennootschap : Nat) (soort : Titel7Aandeelsoort) (aanduiding : String)
  /-- Art. 2:333e lid 2: de kennisgeving van het bestuur van deze partij bij een fusie (en straks splitsing of omzetting) over de grens. -/
  | kennisgeving (partij : Nat)
  deriving DecidableEq, Repr

/-- De cijfers van één partij. -/
@[artikel "2:314" 1, artikel "2:314" 2]
structure Titel7Cijfers where
  partij : Nat
  /-- De afgesloten boekjaren, het jongste eerst. -/
  boekjaren : List Titel7Boekjaar
  stand : Titel7Boekjaarstand
  /-- "de jaarrekening van de rechtspersoon ter inzage moet liggen" (lid 1 onder d). -/
  jaarrekeningMoetTerInzage : Bool
  /-- De jaarrekening of tussentijdse vermogensopstelling die het bestuur maakte omdat de laatste cijfers te oud waren. -/
  tussenstand : Option Titel7Tussenstand := none
  deriving DecidableEq, Repr

/-- Art. 2:314 lid 1 onder b tot en met d: de stukken van één partij: "de laatste drie vastgestelde jaarrekeningen", "de jaarverslagen … over de laatste drie
afgesloten jaren", de accountantsverklaringen en de verse cijfers van art. 2:313 lid 2, steeds "voor zover" zij ter inzage liggen of moeten liggen. `ookNietOpenbaar` (lid 2): ook de stukken
"die niet ter openbare inzage hoeven te liggen". -/
@[artikel "2:314" 1, artikel "2:314" 2]
def Titel7Cijfers.stukken (c : Titel7Cijfers) (ookNietOpenbaar : Bool) : List Titel7Stuk :=
  ((c.boekjaren.filter (·.vastgesteld)).take 3).flatMap (fun b =>
    (if ookNietOpenbaar || b.jaarrekeningLigt || b.jaarrekeningMoet then [.jaarrekening c.partij b.jaar] else []) ++
      if b.accountantsverklaring && (ookNietOpenbaar || b.verklaringLigt || b.verklaringMoet) then [.accountantsverklaring c.partij b.jaar] else []) ++
  ((c.boekjaren.take 3).filter fun b => b.jaarverslag && (ookNietOpenbaar || b.verslagLigt || b.verslagMoet)).map (fun b => .jaarverslag c.partij b.jaar) ++
  (if c.stand.tussentijdsNodig && (ookNietOpenbaar || c.jaarrekeningMoetTerInzage) then [.tussentijds c.partij] else [])

/-- Art. 2:313 lid 2: de cijfers van deze partij zijn vers genoeg: er zijn geen nieuwe nodig, of het bestuur maakte ze goed. `neergelegd`: de dag waarop het ze echt neerlegde, met het voorstel, ervoor of erna. Vanaf die dag
wordt gerekend hoe oud zij mogen zijn: "de maand waarin zij wordt neergelegd". -/
@[artikel "2:313" 2, artikel "2:314" 1]
def Titel7Cijfers.versInOrde (c : Titel7Cijfers) (neergelegd : Dag) : Bool :=
  !c.stand.tussentijdsNodig || c.tussenstand.any fun t => t.inOrde && t.neergelegd == neergelegd

/-- Art. 2:314 lid 1: wat "Elke te fuseren rechtspersoon" bij het handelsregister neerlegt of openbaar maakt: het voorstel en de stukken van alle partijen. -/
@[artikel "2:314" 1]
def titel7RegisterStukken (cs : List Titel7Cijfers) : List Titel7Stuk := .voorstel :: cs.flatMap (·.stukken false)

/-- Art. 2:314 lid 2, eerste zin: wat het bestuur op kantoor neerlegt: dezelfde stukken, ook de niet openbare, "samen met de toelichtingen van de besturen". `toelichtingen`: de partijen waarvan het bestuur een toelichting
gaf of moet geven (bij fusie: `Fusietraject.toelichtingen`). -/
@[artikel "2:314" 2]
def titel7KantoorStukken (cs : List Titel7Cijfers) (toelichtingen : List Nat) : List Titel7Stuk :=
  .voorstel :: cs.flatMap (·.stukken true) ++ toelichtingen.map .toelichting

/-- **Is de laatste jaarrekening nog niet vastgesteld, dan gaat de teller voor jaarrekeningen een jaar verder terug, die voor jaarverslagen niet.** De cijfers
over 2025 wachten nog op vaststelling: bij het register komen de jaarrekeningen over 2024, 2023 en 2022, maar de jaarverslagen over 2025, 2024 en 2023. -/
theorem art2_314_lid1_drieJaar : let j (n : Nat) (v : Bool) : Titel7Boekjaar := { jaar := n, vastgesteld := v, accountantsverklaring := n == 2024, jaarrekeningMoet := true, verklaringMoet := true, jaarverslag := true, verslagMoet := true }
    let c : Titel7Cijfers := { partij := 1, boekjaren := [j 2025 false, j 2024 true, j 2023 true, j 2022 true, j 2021 true], stand := ⟨some (Datum.nr ⟨2024, 12, 31⟩), Datum.nr ⟨2026, 5, 1⟩, false⟩, jaarrekeningMoetTerInzage := true }
    titel7RegisterStukken [c] = [.voorstel, .jaarrekening 1 2024, .accountantsverklaring 1 2024, .jaarrekening 1 2023, .jaarrekening 1 2022, .jaarverslag 1 2025, .jaarverslag 1 2024, .jaarverslag 1 2023, .tussentijds 1] := by
  decide +kernel

/-- **Een accountantsverklaring gaat alleen naar het register als zij zelf openbaar is of moet zijn.** Publiceert een kleine bv haar jaarrekening zonder de verklaring, dan blijft die verklaring op
kantoor. Ligt zij wel ter inzage, ook onverplicht, dan hoort zij erbij. -/
theorem art2_314_lid1_verklaringApart : let j : Titel7Boekjaar := { jaar := 2025, accountantsverklaring := true, jaarrekeningMoet := true, verklaringMoet := false, jaarverslag := false, verslagMoet := false }
    let c (j : Titel7Boekjaar) : Titel7Cijfers := { partij := 1, boekjaren := [j], stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), Datum.nr ⟨2026, 5, 1⟩, false⟩, jaarrekeningMoetTerInzage := true }
    titel7RegisterStukken [c j] = [.voorstel, .jaarrekening 1 2025] ∧ titel7KantoorStukken [c j] [] = [.voorstel, .jaarrekening 1 2025, .accountantsverklaring 1 2025] ∧
    titel7RegisterStukken [c { j with verklaringMoet := true }] = [.voorstel, .jaarrekening 1 2025, .accountantsverklaring 1 2025] ∧
    titel7RegisterStukken [c { j with verklaringLigt := true }] = [.voorstel, .jaarrekening 1 2025, .accountantsverklaring 1 2025] ∧
    titel7RegisterStukken [c { j with verklaringLigt := true, accountantsverklaring := false }] = [.voorstel, .jaarrekening 1 2025] := by decide +kernel

/-- **Oude cijfers opnieuw neerleggen helpt niet.** Is het laatste boekjaar te lang voorbij, dan moet er een opstelling van de laatste maanden zijn. Vergat het
bestuur haar en legt het haar later neer, dan telt de maand van die dag: een opstelling per 1 juni is op 30 september nog goed en op 1 oktober te oud. Lag zij er al een dag voor het voorstel, dan is dat ook goed. -/
theorem art2_313_lid2_versInOrde : let d := Datum.nr ⟨2026, 9, 1⟩; let c : Titel7Cijfers := { partij := 1, boekjaren := [], stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), d, false⟩, jaarrekeningMoetTerInzage := true }
    let t (per op : Dag) : Titel7Cijfers := { c with tussenstand := some (titel7Voorbeeldstand per op) }
    c.versInOrde d = false ∧ (t (Datum.nr ⟨2026, 6, 1⟩) d).versInOrde d = true ∧ (t (Datum.nr ⟨2026, 5, 31⟩) d).versInOrde d = false ∧ (t (Datum.nr ⟨2026, 6, 1⟩) (d - 1)).versInOrde (d - 1) = true ∧
    (t (Datum.nr ⟨2026, 6, 1⟩) d).versInOrde (d + 1) = false ∧ (t (Datum.nr ⟨2026, 6, 1⟩) (d + 29)).versInOrde (d + 29) = true ∧ (t (Datum.nr ⟨2026, 6, 1⟩) (d + 30)).versInOrde (d + 30) = false ∧
    { c with stand := ⟨some (Datum.nr ⟨2026, 3, 31⟩), d, false⟩ }.versInOrde d = true := by decide +kernel

/-- **Wat niet openbaar hoeft te zijn, ligt wel op kantoor.** Een kleine vereniging zonder publicatieplicht legt bij het register alleen het voorstel neer; op kantoor liggen ook haar cijfers en
de toelichting. (Een stichting hoeft niets op kantoor te leggen: `Titel7Neerlegging.inOrde`.) Wat onverplicht ter inzage ligt, gaat ook naar het register. Een partij legt ook de stukken van de ander neer. -/
theorem art2_314_lid2_ookNietOpenbaar : let j : Titel7Boekjaar := { jaar := 2025, accountantsverklaring := false, jaarrekeningMoet := false, verklaringMoet := false, jaarverslag := true, verslagMoet := false }
    let c (p : Nat) (j : Titel7Boekjaar) : Titel7Cijfers := { partij := p, boekjaren := [j], stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), Datum.nr ⟨2026, 9, 1⟩, false⟩, jaarrekeningMoetTerInzage := false }
    titel7RegisterStukken [c 1 j] = [.voorstel] ∧ titel7KantoorStukken [c 1 j] [1] = [.voorstel, .jaarrekening 1 2025, .jaarverslag 1 2025, .tussentijds 1, .toelichting 1] ∧
    titel7KantoorStukken [c 1 j] [] = [.voorstel, .jaarrekening 1 2025, .jaarverslag 1 2025, .tussentijds 1] ∧
    titel7RegisterStukken [c 1 j, c 2 { j with jaarrekeningLigt := true }] = [.voorstel, .jaarrekening 2 2025] ∧
    titel7RegisterStukken [c 1 { j with verslagLigt := true }] = [.voorstel, .jaarverslag 1 2025] ∧
    titel7RegisterStukken [c 1 { j with jaarverslag := false, verslagMoet := true }] = [.voorstel] := by decide +kernel

/-! ## Nederleggen en inzien (art. 2:314 lid 2) -/

/-- Waar de stukken voor leden en aandeelhouders zijn. -/
@[artikel "2:314" 2]
inductive Titel7Plaats where
  | kantoor | woonplaatsBestuurder | elektronisch | elders
  deriving DecidableEq, Repr

/-- Art. 2:314 lid 2, eerste zin: "ten kantore van de rechtspersoon of, bij gebreke van een kantoor, aan de woonplaats van een bestuurder", of "langs
elektronische weg toegankelijk". -/
@[artikel "2:314" 2]
def Titel7Plaats.goed (heeftKantoor : Bool) : Titel7Plaats → Bool
  | .kantoor => heeftKantoor
  | .woonplaatsBestuurder => !heeftKantoor
  | .elektronisch => true
  | .elders => false

/-- Stukken die een partij later alsnog neerlegde, bij hetzelfde voorstel. -/
@[artikel "2:314" 1, artikel "2:314" 2]
structure Titel7Aanvulling where
  op : Dag
  bijRegister : List Titel7Stuk
  opKantoor : List Titel7Stuk
  deriving DecidableEq, Repr

/-- Wat één partij neerlegde. -/
@[artikel "2:314" 1, artikel "2:314" 2]
structure Titel7Neerlegging where
  /-- De dag waarop de stukken bij het handelsregister zijn neergelegd of openbaar gemaakt, en welke. -/
  registerOp : Dag
  bijRegister : List Titel7Stuk
  /-- Hetzelfde voor het kantoor. -/
  kantoorOp : Option Dag := none
  opKantoor : List Titel7Stuk := []
  plaats : Titel7Plaats := .elders
  heeftKantoor : Bool := true
  /-- Wat er eerst ontbrak en later alsnog is neergelegd. -/
  aanvullingen : List Titel7Aanvulling := []
  deriving DecidableEq, Repr

/-- Vanaf welke dag dit stuk bij het register ligt. `none`: het ligt er niet. -/
@[artikel "2:314" 1]
def Titel7Neerlegging.registerdag (n : Titel7Neerlegging) (s : Titel7Stuk) : Option Dag :=
  ((if n.bijRegister.contains s then [n.registerOp] else []) ++ (n.aanvullingen.filter (·.bijRegister.contains s)).map (·.op)).min?

/-- Vanaf welke dag dit stuk op kantoor ligt. `none`: het ligt er niet. -/
@[artikel "2:314" 2]
def Titel7Neerlegging.kantoordag (n : Titel7Neerlegging) (s : Titel7Stuk) : Option Dag :=
  ((if n.opKantoor.contains s then n.kantoorOp.toList else []) ++ (n.aanvullingen.filter (·.opKantoor.contains s)).map (·.op)).min?

/-- Art. 2:314 lid 2, eerste zin: dit stuk ligt op dag `op` op kantoor, op de goede plaats. Kwam het later dan het voorstel, dan telt het vanaf de dag dat het er ligt. -/
@[artikel "2:314" 2]
def Titel7Neerlegging.ligtOpKantoor (n : Titel7Neerlegging) (s : Titel7Stuk) (op : Dag) : Bool := n.plaats.goed n.heeftKantoor && (n.kantoordag s).any (· ≤ op)

/-- Art. 2:314 lid 1, 2 en 6: de partij met deze rechtsvorm heeft op dag `op` alles neergelegd. Dat hoort op kantoor "Tegelijkertijd" met het register te gebeuren; wat te laat kwam, telt vanaf de dag dat het er ligt. Lid 2 geldt niet voor
een stichting. `toelichtingen`: de partijen waarvan er een toelichting bij hoort (`titel7KantoorStukken`). -/
@[artikel "2:314" 1, artikel "2:314" 2, artikel "2:314" 6]
def Titel7Neerlegging.inOrde (n : Titel7Neerlegging) (vorm : Rechtsvorm) (cs : List Titel7Cijfers) (toelichtingen : List Nat) (op : Dag) : Bool :=
  (titel7RegisterStukken cs).all (fun s => (n.registerdag s).any (· ≤ op)) &&
    (vorm == .stichting || (n.plaats.goed n.heeftKantoor && (titel7KantoorStukken cs toelichtingen).all fun s => (n.kantoordag s).any (· ≤ op)))

/-- **Een bv legt de stukken op dezelfde dag ook op kantoor, een stichting alleen bij het register.** Doet de bv dat een dag later, dan is het pas die dag in orde. Thuis bij een bestuurder mag alleen als er geen kantoor is;
op een website mag altijd. -/
theorem art2_314_lid2_tegelijk : let d := Datum.nr ⟨2026, 5, 1⟩; let cs : List Titel7Cijfers := [{ partij := 1, boekjaren := [], stand := ⟨none, d, false⟩, jaarrekeningMoetTerInzage := true }]
    let n : Titel7Neerlegging := { registerOp := d, bijRegister := [.voorstel], kantoorOp := some d, opKantoor := [.voorstel, .toelichting 1], plaats := .kantoor }
    let goed (n : Titel7Neerlegging) (v : Rechtsvorm) := n.inOrde v cs [1] d; let bv := Rechtsvorm.beslotenVennootschap
    goed n bv = true ∧ goed { n with kantoorOp := some (d + 1) } bv = false ∧ { n with kantoorOp := some (d + 1) }.inOrde bv cs [1] (d + 1) = true ∧ { n with kantoorOp := none }.inOrde bv cs [1] (d + 1) = false ∧
    goed { n with kantoorOp := none } .stichting = true ∧ goed { n with bijRegister := [] } .stichting = false ∧ goed { n with opKantoor := [.voorstel] } .vereniging = false ∧
    goed { n with plaats := .woonplaatsBestuurder } .vereniging = false ∧ goed { n with plaats := .woonplaatsBestuurder, heeftKantoor := false } .vereniging = true ∧
    goed { n with heeftKantoor := false } .vereniging = false ∧ goed { n with plaats := .elektronisch } .vereniging = true ∧
    goed { n with plaats := .elektronisch, heeftKantoor := false } .vereniging = true ∧ goed { n with plaats := .elders } .vereniging = false := by decide +kernel

/-- **Een vergeten stuk kan later alsnog worden neergelegd, en dan telt het vanaf die dag.** Dat geldt voor het register en voor het kantoor, en voor elk apart: een aanvulling op kantoor helpt niet voor het register. Hoeft een bestuur
niets toe te lichten, dan hoeft er ook geen toelichting te liggen. Lag een stuk er al, dan blijft de eerste dag tellen. -/
theorem art2_314_lid2_aanvulling : let d := Datum.nr ⟨2026, 5, 1⟩; let cs : List Titel7Cijfers := [{ partij := 1, boekjaren := [], stand := ⟨none, d, false⟩, jaarrekeningMoetTerInzage := true }]; let bv := Rechtsvorm.beslotenVennootschap
    let n : Titel7Neerlegging := { registerOp := d, bijRegister := [.voorstel], kantoorOp := some d, opKantoor := [.voorstel], plaats := .kantoor }; let later (register kantoor : List Titel7Stuk) : Titel7Neerlegging := { n with aanvullingen := [⟨d + 9, register, kantoor⟩] }
    n.inOrde bv cs [1] (d + 9) = false ∧ n.inOrde bv cs [] d = true ∧ (later [] [.toelichting 1]).inOrde bv cs [1] (d + 9) = true ∧ (later [] [.toelichting 1]).inOrde bv cs [1] (d + 8) = false ∧ (later [.toelichting 1] []).inOrde bv cs [1] (d + 9) = false ∧
    { later [.voorstel] [] with bijRegister := [] }.inOrde bv cs [] (d + 9) = true ∧ { later [.voorstel] [] with bijRegister := [] }.inOrde bv cs [] (d + 8) = false ∧ { later [] [.voorstel] with bijRegister := [] }.inOrde bv cs [] (d + 9) = false ∧
    (later [.voorstel] []).registerdag .voorstel = some d ∧ (later [] [.voorstel]).kantoordag .voorstel = some d := by decide +kernel

/-- **Alleen het voorstel bij het register is niet genoeg als de jaarrekening ook openbaar moet zijn.** Ook een stichting, die niets op kantoor hoeft te leggen, moet elk stuk bij het register neerleggen. -/
theorem art2_314_lid1_elkStuk : let d := Datum.nr ⟨2026, 5, 1⟩; let j : Titel7Boekjaar := { jaar := 2025, accountantsverklaring := false, jaarrekeningMoet := true, verklaringMoet := false, jaarverslag := false, verslagMoet := false }
    let goed (stukken : List Titel7Stuk) := ({ registerOp := d, bijRegister := stukken } : Titel7Neerlegging).inOrde .stichting [{ partij := 1, boekjaren := [j], stand := ⟨none, d, false⟩, jaarrekeningMoetTerInzage := true }] [] d
    goed [.voorstel, .jaarrekening 1 2025] = true ∧ goed [.voorstel] = false ∧ goed [.jaarrekening 1 2025] = false := by decide +kernel

/-- Als wie iemand de stukken wil zien. Bij welke rechtspersoon hij dat is, telt ook: `titel7InzageBij`. -/
@[artikel "2:314" 2]
inductive Titel7Inzager where
  | lidOfAandeelhouder
  /-- Wie "een bijzonder recht jegens de rechtspersoon" heeft, "zoals een recht op een uitkering van winst of tot het nemen van aandelen". -/
  | bijzonderGerechtigde
  /-- Art. 2:329: de houder van een certificaat dat met medewerking van de vennootschap is uitgegeven, en in een bv wie vergaderrecht heeft. -/
  | certificaathouderOfVergadergerechtigde
  | ander
  deriving DecidableEq, Repr

/-- De laatste dag van de inzage. Art. 2:314 lid 2, tweede zin: "tot het tijdstip van de fusie" en, op het adres van de verkrijgende rechtspersoon (`langer`), "nog zes
maanden nadien". `vanKracht`: de dag met ingang waarvan de fusie werkt. -/
@[artikel "2:314" 2]
def titel7InzageTotEnMet (langer : Bool) (vanKracht : Dag) : Dag := if langer then maandenNaAfloop (vanKracht - 1) 6 else vanKracht - 1

/-- Art. 2:314 lid 2, tweede zin: deze persoon mag de stukken op dag `op` inzien. `kring`: wie een ander artikel daar nog bij noemt. `vanKracht`: `none` zolang er
geen akte is. -/
@[artikel "2:314" 2]
def Titel7Inzager.mag (i : Titel7Inzager) (kring : List Titel7Inzager) (neergelegd : Dag) (langer : Bool) (vanKracht : Option Dag) (op : Dag) : Bool :=
  ([Titel7Inzager.lidOfAandeelhouder, .bijzonderGerechtigde] ++ kring).contains i && decide (neergelegd ≤ op) &&
    vanKracht.all fun v => decide (op ≤ titel7InzageTotEnMet langer v)

/-- Art. 2:314 lid 2, tweede zin: wie bij rechtspersoon `van` lid, aandeelhouder of bijzonder gerechtigde is, kan terecht op het adres van rechtspersoon `bij`: bij zijn eigen rechtspersoon, en vanaf
de dag waarop de fusie werkt ook bij een verkrijger als zijn eigen rechtspersoon een van de `partijen` was. -/
@[artikel "2:314" 2]
def titel7InzageBij (van bij : Nat) (verkrijgers partijen : List Nat) (vanKracht : Option Dag) (op : Dag) : Bool :=
  van == bij || (verkrijgers.contains bij && partijen.contains van && vanKracht.any (· ≤ op))

/-- **Een aandeelhouder van de ene bv kan voor de fusie niet bij de andere bv gaan kijken, erna wel bij de verkrijger.** Wie bij geen van de partijen hoort, kan dat nooit. -/
theorem art2_314_lid2_eigenRechtspersoon (d : Dag) : titel7InzageBij 2 2 [1] [1, 2] none d = true ∧ titel7InzageBij 2 1 [1] [1, 2] none d = false ∧ titel7InzageBij 2 1 [1] [1, 2] (some (d + 1)) d = false ∧
    titel7InzageBij 2 1 [1] [1, 2] (some d) d = true ∧ titel7InzageBij 1 2 [1] [1, 2] (some d) d = false ∧ titel7InzageBij 7 1 [1] [1, 2] (some d) d = false := by
  simp [titel7InzageBij]

/-- In welke vorm een afschrift moet komen. -/
@[artikel "2:314" 2]
inductive Titel7Afschrift where
  | geen | opPapier | papierOfElektronisch
  deriving DecidableEq, Repr

/-- Art. 2:314 lid 2, derde tot en met vijfde zin: wie mag inzien, krijgt "kosteloos een afschrift"; elektronisch "als een lid of aandeelhouder daarmee heeft
ingestemd"; helemaal niet als leden of aandeelhouders een elektronisch afschrift kunnen opslaan. -/
@[artikel "2:314" 2]
def Titel7Inzager.afschrift (i : Titel7Inzager) (mag stemtInMetElektronisch kanOpslaan : Bool) : Titel7Afschrift :=
  if !mag || kanOpslaan then .geen else if i == .lidOfAandeelhouder && stemtInMetElektronisch then .papierOfElektronisch else .opPapier

/-- Art. 2:314 lid 2, derde en vierde zin: het verzoek om een afschrift is goed afgehandeld. `gegeven`: het afschrift, elektronisch of niet, met de prijs in cent. -/
@[artikel "2:314" 2]
def Titel7Afschrift.nageleefd (a : Titel7Afschrift) (gegeven : Option (Bool × Nat)) : Bool := match a with
  | .geen => true
  | .opPapier => gegeven.any fun (elektronisch, prijs) => !elektronisch && prijs == 0
  | .papierOfElektronisch => gegeven.any fun (_, prijs) => prijs == 0

/-- **Werkt de fusie vanaf 1 juli 2026, dan liggen de stukken bij de verdwenen bv tot en met 30 juni en bij de verkrijger tot en met 31 december.** Met ingang van
30 augustus 2027 loopt de inzage door tot en met 29 februari 2028. Een leverancier mag nooit kijken, een certificaathouder alleen als een ander artikel hem noemt. -/
theorem art2_314_lid2_inzage : let n := Datum.nr ⟨2026, 4, 1⟩; let v := some (Datum.nr ⟨2026, 7, 1⟩); let lid := Titel7Inzager.lidOfAandeelhouder
    lid.mag [] n false v (Datum.nr ⟨2026, 6, 30⟩) = true ∧ lid.mag [] n false v (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    lid.mag [] n true v (Datum.nr ⟨2026, 12, 31⟩) = true ∧ lid.mag [] n true v (Datum.nr ⟨2027, 1, 1⟩) = false ∧
    lid.mag [] n false v n = true ∧ lid.mag [] n false v (n - 1) = false ∧ lid.mag [] n false none (Datum.nr ⟨2028, 1, 1⟩) = true ∧
    titel7InzageTotEnMet true (Datum.nr ⟨2027, 8, 30⟩) = Datum.nr ⟨2028, 2, 29⟩ ∧
    Titel7Inzager.bijzonderGerechtigde.mag [] n false v n = true ∧ Titel7Inzager.ander.mag [] n false v n = false ∧
    Titel7Inzager.certificaathouderOfVergadergerechtigde.mag [] n false v n = false ∧
    Titel7Inzager.certificaathouderOfVergadergerechtigde.mag [.certificaathouderOfVergadergerechtigde] n false v n = true := by decide +kernel

/-- **Een lid krijgt zijn afschrift gratis en op papier, tenzij hij met een bestand instemt of het zelf kan opslaan.** -/
theorem art2_314_lid2_afschrift : let lid := Titel7Inzager.lidOfAandeelhouder; let w := Titel7Inzager.bijzonderGerechtigde
    lid.afschrift true false false = .opPapier ∧ lid.afschrift true true false = .papierOfElektronisch ∧ lid.afschrift true true true = .geen ∧
    lid.afschrift false true false = .geen ∧ w.afschrift true true false = .opPapier ∧
    Titel7Afschrift.opPapier.nageleefd (some (false, 0)) = true ∧ Titel7Afschrift.opPapier.nageleefd (some (true, 0)) = false ∧ Titel7Afschrift.opPapier.nageleefd (some (false, 1)) = false ∧
    Titel7Afschrift.papierOfElektronisch.nageleefd (some (true, 0)) = true ∧ Titel7Afschrift.papierOfElektronisch.nageleefd (some (true, 1)) = false ∧
    Titel7Afschrift.opPapier.nageleefd none = false ∧ Titel7Afschrift.papierOfElektronisch.nageleefd none = false ∧ Titel7Afschrift.geen.nageleefd none = true := by decide

/-! ## De aankondiging (art. 2:314 lid 3 en 5) -/

/-- Waar een aankondiging staat. -/
@[artikel "2:314" 3]
inductive Titel7Blad where
  | landelijkDagblad | staatscourant | ander
  deriving DecidableEq, Repr

/-- Een aankondiging dat de stukken zijn neergelegd of raadpleegbaar zijn. -/
@[artikel "2:314" 3]
structure Titel7Aankondiging where
  op : Dag
  blad : Titel7Blad
  /-- "met opgave van de openbare registers waar zij liggen of elektronisch toegankelijk zijn". -/
  registersVermeld : Bool
  /-- "en van het adres waar zij krachtens lid 2 ter inzage liggen". -/
  adresVermeld : Bool
  deriving DecidableEq, Repr

/-- Een aankondiging in een landelijk dagblad waar alles in staat. -/
def titel7Goedeaankondiging (op : Dag) : Titel7Aankondiging := { op, blad := .landelijkDagblad, registersVermeld := true, adresVermeld := true }

/-- Art. 2:314 lid 3 en 6: in de aankondiging hoort een adres, omdat bij een van de partijen stukken "krachtens lid 2" liggen. Dat is zo zodra er een partij is die geen stichting is. -/
@[artikel "2:314" 3, artikel "2:314" 6]
def titel7AdresNodig (vormen : List Rechtsvorm) : Bool := vormen.any (· != .stichting)

/-- Art. 2:314 lid 3: de aankondiging telt: in het juiste blad, niet voor de nederlegging, en met de registers en, als dat nodig is (`titel7AdresNodig`), het adres. `blad`: bij een
grensoverschrijdende fusie of splitsing de Staatscourant. -/
@[artikel "2:314" 3, artikel "2:314" 6]
def Titel7Aankondiging.telt (a : Titel7Aankondiging) (neergelegd : Dag) (adresNodig : Bool) (blad : Titel7Blad := .landelijkDagblad) : Bool :=
  a.blad == blad && decide (neergelegd ≤ a.op) && a.registersVermeld && (a.adresVermeld || !adresNodig)

/-- Eén partij in één ronde: haar cijfers (met haar nummer), wat zij neerlegde en haar aankondiging. Per ronde is er één per partij. -/
@[artikel "2:314" 1, artikel "2:314" 3]
structure Titel7Ronde where
  cijfers : Titel7Cijfers
  neerlegging : Titel7Neerlegging
  aankondiging : Option Titel7Aankondiging
  deriving DecidableEq, Repr

/-- Wat deze partij in deze ronde deed; `none`: niets. -/
@[artikel "2:314" 1, artikel "2:314" 3]
def titel7RondeVan (ps : List Titel7Ronde) (partij : Nat) : Option Titel7Ronde := ps.find? (·.cijfers.partij == partij)

/-- Art. 2:313 lid 2: de dag waarop deze partij haar verse cijfers neerlegde: de eerste dag waarop zij bij het register of op kantoor liggen. Hoeven zij nergens te liggen, dan telt de dag van het voorstel. -/
@[artikel "2:313" 2]
def Titel7Ronde.cijfersNeergelegd (r : Titel7Ronde) : Dag :=
  let s := Titel7Stuk.tussentijds r.cijfers.partij
  ((r.neerlegging.registerdag s).toList ++ (r.neerlegging.kantoordag s).toList).min?.getD r.cijfers.stand.voorstelNeergelegd

/-- Art. 2:313 lid 2 en 2:314 lid 1, 2 en 6: "Elke" partij heeft op dag `op` alles neergelegd, met de stukken van alle partijen en met cijfers die vers genoeg zijn. `partijen`: nummer en rechtsvorm; `toelichtingen`: van wie er een toelichting
bij hoort. -/
@[artikel "2:313" 2, artikel "2:314" 1, artikel "2:314" 2, artikel "2:314" 6]
def titel7StukkenLiggen (partijen : List (Nat × Rechtsvorm)) (ps : List Titel7Ronde) (toelichtingen : List Nat) (op : Dag) : Bool :=
  partijen.all fun (n, vorm) => (titel7RondeVan ps n).any fun r =>
    r.neerlegging.inOrde vorm (ps.map (·.cijfers)) toelichtingen op && r.cijfers.versInOrde r.cijfersNeergelegd && r.neerlegging.registerdag .voorstel == some r.cijfers.stand.voorstelNeergelegd

/-- Art. 2:316 lid 2 en 2:317 lid 2: de dag waarop deze partij "de nederlegging of openbaarmaking van het voorstel" goed aankondigde. Het voorstel moet dan bij het register liggen; of alle andere stukken er ook
liggen, zegt `titel7StukkenLiggen`. -/
@[artikel "2:314" 3, artikel "2:316" 2, artikel "2:317" 2]
def Titel7Ronde.voorstelAangekondigdOp (r : Titel7Ronde) (adresNodig : Bool) (blad : Titel7Blad := .landelijkDagblad) : Option Dag :=
  (r.neerlegging.registerdag .voorstel).bind fun neergelegd => (r.aankondiging.filter (·.telt neergelegd adresNodig blad)).map (·.op)

/-- De dag waarop "alle" partijen hun voorstel hebben aangekondigd: die van de laatste. `none`: er ontbreekt er nog een. -/
@[artikel "2:314" 3, artikel "2:316" 2, artikel "2:317" 2]
def titel7AllenAangekondigd (partijen : List (Nat × Rechtsvorm)) (ps : List Titel7Ronde) (blad : Titel7Blad := .landelijkDagblad) : Option Dag :=
  let dagen := partijen.map fun (n, _) => (titel7RondeVan ps n).bind (·.voorstelAangekondigdOp (titel7AdresNodig (partijen.map (·.2))) blad)
  if dagen.all (·.isSome) then (dagen.filterMap id).foldr (fun a m => some (m.elim a (max a))) none else none

/-- Art. 2:314 lid 5: wijzigen de besturen het voorstel, "dan zijn de leden 1-4 van overeenkomstige toepassing": alleen de laatste ronde van nederlegging en
aankondiging telt. `rondes`: de oudste eerst. -/
@[artikel "2:314" 5]
def titel7Aangekondigd (partijen : List (Nat × Rechtsvorm)) (rondes : List (List Titel7Ronde)) (blad : Titel7Blad := .landelijkDagblad) : Option Dag :=
  rondes.getLast?.bind (titel7AllenAangekondigd partijen · blad)

/-- Een ronde van partij 1 of 2, die op dag `op` alles neerlegt en aankondigt. -/
def titel7Voorbeeldronde (partij : Nat) (op : Dag) : Titel7Ronde :=
  { cijfers := { partij, boekjaren := [], stand := ⟨none, op, false⟩, jaarrekeningMoetTerInzage := true }
    neerlegging := { registerOp := op, bijRegister := [.voorstel], kantoorOp := some op, opKantoor := [.voorstel, .toelichting 1, .toelichting 2], plaats := .kantoor }
    aankondiging := some (titel7Goedeaankondiging op) }

/-- **De partij uit het voorbeeld moet gewoon verse cijfers maken en openbaar maken als de oude verouderd zijn.** Zij is geen beursfonds met een halfjaarverslag (art. 2:313 lid 5), en haar jaarrekening moet ter inzage liggen (art. 2:314 lid 1 onder d). -/
theorem art2_313_lid2_voorbeeldronde : let d := Datum.nr ⟨2026, 9, 1⟩; let c := (titel7Voorbeeldronde 1 d).cijfers; let na (einde : Dag) := titel7RegisterStukken [{ c with stand := { c.stand with eindeLaatsteVastgesteld := some einde } }]
    na (Datum.nr ⟨2025, 12, 31⟩) = [.voorstel, .tussentijds 1] ∧ na (Datum.nr ⟨2026, 6, 30⟩) = [.voorstel] := by decide +kernel

/-- **Liggen verse cijfers eerst bij het register en negen dagen later ook op kantoor, dan telt de eerste dag**, en andersom ook. Liggen zij nergens, dan telt de dag van het voorstel. -/
theorem art2_313_lid2_eersteDag (d : Dag) : let na (register kantoor : List Titel7Stuk) (aanvulling : Titel7Aanvulling) := { titel7Voorbeeldronde 1 d with neerlegging := { registerOp := d + 3, bijRegister := register, kantoorOp := some (d + 3), opKantoor := kantoor, aanvullingen := [aanvulling] } }.cijfersNeergelegd
    na [.tussentijds 1] [] ⟨d + 12, [], [.tussentijds 1]⟩ = d + 3 ∧ na [] [.tussentijds 1] ⟨d + 12, [.tussentijds 1], []⟩ = d + 3 ∧ na [] [] ⟨d + 12, [.tussentijds 1], []⟩ = d + 12 ∧ na [] [] ⟨d + 12, [], []⟩ = d := by
  simp [Titel7Ronde.cijfersNeergelegd, titel7Voorbeeldronde, Titel7Neerlegging.registerdag, Titel7Neerlegging.kantoordag, List.min?]

/-- **Kondigt de ene bv op 1 mei aan en de andere op 9 mei, dan telt 9 mei.** Ontbreekt er een aankondiging, staat zij in een plaatselijk blad of noemt zij het
register niet, dan is er nog niets aangekondigd. Een gewijzigd voorstel begint opnieuw. -/
theorem art2_314_lid3_laatste : let d := Datum.nr ⟨2026, 5, 1⟩; let a := titel7Goedeaankondiging d; let bvs := [(1, Rechtsvorm.beslotenVennootschap), (2, Rechtsvorm.beslotenVennootschap)]
    let r := titel7Voorbeeldronde; let na (rs : List (List Titel7Ronde)) := titel7Aangekondigd bvs rs; let met (a : Option Titel7Aankondiging) := [[r 1 d, { r 2 d with aankondiging := a }]]
    na [[r 1 d, r 2 (d + 8)]] = some (d + 8) ∧ na [[r 1 (d + 8), r 2 d]] = some (d + 8) ∧ na (met none) = none ∧ na (met (some { a with blad := .ander })) = none ∧
    na (met (some { a with registersVermeld := false })) = none ∧ na (met (some { a with adresVermeld := false })) = none ∧ na (met (some { a with op := d - 1 })) = none ∧
    na (met (some { a with blad := .staatscourant })) = none ∧
    titel7Aangekondigd [(1, .beslotenVennootschap)] [[{ r 1 d with aankondiging := some { a with blad := .staatscourant } }]] .staatscourant = some d ∧
    na [[r 1 d, r 2 d], [r 1 (d + 60), r 2 (d + 60)]] = some (d + 60) ∧ na ([r 1 d, r 2 d] :: met none) = none ∧ na [] = none := by decide +kernel

/-- **Een partij die niets liet horen, wordt niet vergeten.** Kondigt van twee bv's alleen de eerste aan, dan hebben nog niet "alle" partijen aangekondigd en loopt er geen termijn af. -/
theorem art2_314_lid3_vergetenPartij (d : Dag) (rest : List (Nat × Rechtsvorm)) (v w : Rechtsvorm) :
    titel7Aangekondigd ((1, v) :: (2, w) :: rest) [[titel7Voorbeeldronde 1 d]] = none := by
  simp [titel7Aangekondigd, titel7AllenAangekondigd, titel7RondeVan, titel7Voorbeeldronde]

/-- **Twee stichtingen noemen geen adres, een stichting die haar eigen bv overneemt wel**: bij de bv liggen de stukken op kantoor, en dat adres hoort in beide aankondigingen. -/
theorem art2_314_lid3_adres : let d := Datum.nr ⟨2026, 5, 1⟩; let r (n : Nat) (adres : Bool) : Titel7Ronde := { titel7Voorbeeldronde n d with aankondiging := some { titel7Goedeaankondiging d with adresVermeld := adres } }
    let na (v : Rechtsvorm) (een twee : Bool) := titel7Aangekondigd [(1, .stichting), (2, v)] [[r 1 een, r 2 twee]]
    na .stichting false false = some d ∧ na .beslotenVennootschap false true = none ∧ na .beslotenVennootschap true false = none ∧ na .beslotenVennootschap true true = some d := by decide +kernel

/-- **De termijn loopt zodra het voorstel er ligt en dat is aangekondigd, ook als er een ander stuk ontbreekt.** Vergeet een partij een jaarverslag, legt zij op kantoor niets neer of zijn haar cijfers te oud, dan begint de maand
voor schuldeisers gewoon, maar zijn de stukken niet compleet. Ligt het voorstel zelf niet bij het register, dan is er niets aangekondigd. -/
theorem art2_316_lid2_alleenVoorstel : let d := Datum.nr ⟨2026, 9, 1⟩; let r := titel7Voorbeeldronde; let bvs := [(1, Rechtsvorm.beslotenVennootschap), (2, Rechtsvorm.beslotenVennootschap)]
    let uit (ps : List Titel7Ronde) := (titel7Aangekondigd bvs [ps], titel7StukkenLiggen bvs ps [1, 2] d); let na (x : Titel7Ronde) := uit [r 1 d, x]; let n := (r 2 d).neerlegging
    let jaar : Titel7Boekjaar := { jaar := 2025, accountantsverklaring := false, jaarrekeningMoet := false, verklaringMoet := false, jaarverslag := true, verslagMoet := true }
    let oud (per : Dag) : List Titel7Ronde := [1, 2].map fun p => { r p d with
      cijfers := { (r p d).cijfers with stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), d, false⟩, tussenstand := some (titel7Voorbeeldstand per d) }
      neerlegging := { n with bijRegister := [.voorstel, .tussentijds 1, .tussentijds 2], opKantoor := n.opKantoor ++ [.tussentijds 1, .tussentijds 2] } }
    na (r 2 d) = (some d, true) ∧ na { r 2 d with cijfers := { (r 2 d).cijfers with boekjaren := [jaar] } } = (some d, false) ∧ na { r 2 d with neerlegging := { n with opKantoor := [] } } = (some d, false) ∧
    na { r 2 d with neerlegging := { n with bijRegister := [] } } = (none, false) ∧ na { r 2 d with neerlegging := { n with bijRegister := [.tussentijds 2] } } = (none, false) ∧
    na { r 2 d with neerlegging := { n with registerOp := d - 1, kantoorOp := some (d - 1) } } = (some d, false) ∧
    uit (oud (Datum.nr ⟨2026, 6, 1⟩)) = (some d, true) ∧ uit (oud (Datum.nr ⟨2026, 5, 31⟩)) = (some d, false) := by decide +kernel

/-- **Wie een stuk vergat, kan dat herstellen zonder opnieuw aan te kondigen.** Legt een bv haar toelichting of haar tussentijdse cijfers pas op 20 september neer, dan blijft de aankondiging van 1 september tellen en zijn de stukken vanaf 20 september
compleet. De cijfers moeten dan wel van die dag zijn. Ligt het voorstel zelf pas op 20 september bij het register, dan telt een aankondiging van daarvoor niet. -/
theorem art2_314_lid2_aanvullingZonderNieuweMaand : let d := Datum.nr ⟨2026, 9, 1⟩; let later := Datum.nr ⟨2026, 9, 20⟩; let r := titel7Voorbeeldronde; let bvs := [(1, Rechtsvorm.beslotenVennootschap), (2, Rechtsvorm.beslotenVennootschap)]; let n := (r 2 d).neerlegging
    let na (ps : List Titel7Ronde) (op : Dag) := (titel7Aangekondigd bvs [ps], titel7StukkenLiggen bvs ps [1, 2] op); let met (n : Titel7Neerlegging) := na [r 1 d, { r 2 d with neerlegging := n }]
    let cijfers (neergelegd : Dag) : List Titel7Ronde := [1, 2].map fun p => { r p d with
      cijfers := { (r p d).cijfers with stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), d, false⟩, tussenstand := some (titel7Voorbeeldstand (Datum.nr ⟨2026, 6, 30⟩) neergelegd) }
      neerlegging := { n with aanvullingen := [⟨later, [.tussentijds 1, .tussentijds 2], [.tussentijds 1, .tussentijds 2]⟩] } }
    let toelichting : Titel7Neerlegging := { n with opKantoor := [.voorstel, .toelichting 1], aanvullingen := [⟨later, [], [.toelichting 2]⟩] }; let voorstel : Titel7Neerlegging := { n with bijRegister := [], aanvullingen := [⟨later, [.voorstel], []⟩] }
    met toelichting (later - 1) = (some d, false) ∧ met toelichting later = (some d, true) ∧ na (cijfers later) (later - 1) = (some d, false) ∧ na (cijfers later) later = (some d, true) ∧ na (cijfers d) later = (some d, false) ∧
    (met voorstel later).1 = none ∧ (na [r 1 d, { r 2 d with neerlegging := voorstel, aankondiging := some (titel7Goedeaankondiging later) }] later).1 = some later := by decide +kernel

/-- **Verse cijfers mogen er al liggen voordat het voorstel er ligt.** Vergeten twee bv's op 1 september het voorstel en leggen zij het op 20 september alsnog neer, dan hoeven de cijfers van 1 september niet opnieuw. Waren die toen al te oud, dan zijn zij nog steeds
niet goed. -/
theorem art2_313_lid2_cijfersVoorVoorstel : let d := Datum.nr ⟨2026, 9, 1⟩; let later := Datum.nr ⟨2026, 9, 20⟩; let bvs := [(1, Rechtsvorm.beslotenVennootschap), (2, Rechtsvorm.beslotenVennootschap)]
    let rs (per : Dag) : List Titel7Ronde := [1, 2].map fun p => let r := titel7Voorbeeldronde p d; { r with
      cijfers := { r.cijfers with stand := ⟨some (Datum.nr ⟨2025, 12, 31⟩), later, false⟩, tussenstand := some (titel7Voorbeeldstand per d) }
      neerlegging := { r.neerlegging with bijRegister := [.tussentijds 1, .tussentijds 2], opKantoor := [.toelichting 1, .toelichting 2, .tussentijds 1, .tussentijds 2], aanvullingen := [⟨later, [.voorstel], [.voorstel]⟩] }
      aankondiging := some (titel7Goedeaankondiging later) }
    let na (per op : Dag) := (titel7Aangekondigd bvs [rs per], titel7StukkenLiggen bvs (rs per) [1, 2] op)
    na (Datum.nr ⟨2026, 6, 1⟩) later = (some later, true) ∧ na (Datum.nr ⟨2026, 6, 1⟩) (later - 1) = (some later, false) ∧ na (Datum.nr ⟨2026, 5, 31⟩) later = (some later, false) := by decide +kernel

/-! ## Het advies van de werknemers (art. 2:314 lid 4) -/

/-- Wie een advies of opmerkingen indient; personen en rechtspersonen zijn nummers. -/
@[artikel "2:314" 4]
inductive Titel7Adviseur where
  /-- De raad van deze rechtspersonen: een ondernemingsraad kan voor meer dan een rechtspersoon zijn ingesteld. -/
  | ondernemingsraad (van : List Nat)
  | medezeggenschapsraad (van : List Nat)
  /-- Een vereniging van werknemers; `werkgevers`: de rechtspersonen waar haar leden werken. -/
  | werknemersvereniging (werkgevers : List Nat)
  | ander
  deriving DecidableEq, Repr

/-- Art. 2:314 lid 4, eerste zin: deze adviseur telt: de ondernemingsraad of medezeggenschapsraad van de partij, of een vereniging "die werknemers van de
rechtspersoon of van een dochtermaatschappij onder haar leden telt" (dochter: art. 2:24a). -/
@[artikel "2:314" 4]
def Titel7Adviseur.telt (a : Titel7Adviseur) (concern : Concern) (partij : Nat) : Bool := match a with
  | .ondernemingsraad van | .medezeggenschapsraad van => van.contains partij
  | .werknemersvereniging werkgevers => (partij :: concern.dochters partij).any werkgevers.contains
  | .ander => false

/-- Art. 2:314 lid 4 en 6: uiterlijk op deze dag ligt het schriftelijke advies op het adres van lid 2: "tegelijk met het voorstel … of onmiddellijk na ontvangst".
`none`: er hoeft niets te worden neergelegd. De inzage en het afschrift daarna gaan als bij de andere stukken (bij fusie: `Fusie.adviesinzage`). -/
@[artikel "2:314" 4, artikel "2:314" 6]
def Titel7Adviseur.neerleggenOp (a : Titel7Adviseur) (concern : Concern) (partij : Nat) (vorm : Rechtsvorm) (schriftelijk : Bool) (ontvangen voorstelNeergelegd : Dag) : Option Dag :=
  if a.telt concern partij && schriftelijk && vorm != .stichting then some (max ontvangen voorstelNeergelegd) else none

/-- **Ook een vakbond met alleen leden bij de kleindochter mag meepraten.** Een advies van voor het voorstel wordt er tegelijk bij gelegd, een later advies op de dag
van ontvangst. Mondeling commentaar, een stichting en de ondernemingsraad van een ander bedrijf vallen erbuiten. Is één ondernemingsraad er voor twee bedrijven, dan telt hij bij allebei. -/
theorem art2_314_lid4_vakbond (d : Dag) : let bond := Titel7Adviseur.werknemersvereniging [3]
    (voorbeeldConcern.dochters 1).contains 3 = true ∧ bond.telt voorbeeldConcern 1 = true ∧ bond.telt voorbeeldConcern 3 = true ∧ bond.telt voorbeeldConcern 2 = false ∧
    (Titel7Adviseur.ondernemingsraad [1]).neerleggenOp voorbeeldConcern 1 .beslotenVennootschap true (d + 5) d = some (d + 5) ∧
    (Titel7Adviseur.medezeggenschapsraad [1]).neerleggenOp voorbeeldConcern 1 .vereniging true d (d + 5) = some (d + 5) ∧
    (Titel7Adviseur.ondernemingsraad [1]).neerleggenOp voorbeeldConcern 1 .beslotenVennootschap false (d + 5) d = none ∧
    (Titel7Adviseur.ondernemingsraad [1]).neerleggenOp voorbeeldConcern 1 .stichting true (d + 5) d = none ∧
    Titel7Adviseur.ander.neerleggenOp voorbeeldConcern 1 .beslotenVennootschap true (d + 5) d = none ∧
    (Titel7Adviseur.ondernemingsraad [2]).neerleggenOp voorbeeldConcern 1 .beslotenVennootschap true (d + 5) d = none ∧
    (Titel7Adviseur.medezeggenschapsraad [2]).neerleggenOp voorbeeldConcern 1 .beslotenVennootschap true (d + 5) d = none ∧
    [1, 2, 3].map ((Titel7Adviseur.ondernemingsraad [2, 1]).telt voorbeeldConcern) = [true, true, false] ∧ [1, 2, 3].map ((Titel7Adviseur.medezeggenschapsraad [2, 1]).telt voorbeeldConcern) = [true, true, false] := by
  have h1 : max (d + 5) d = d + 5 := Nat.max_eq_left (by omega)
  have h2 : max d (d + 5) = d + 5 := Nat.max_eq_right (by omega)
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩
  · exact congrArg some h1
  · exact congrArg some h2

/-! ## Nieuws na het voorstel (art. 2:315) -/

/-- Wie het bestuur moet inlichten. -/
@[artikel "2:315" 1, artikel "2:315" 2]
inductive Titel7Ontvanger where
  | algemeneVergadering
  /-- Bij een stichting: "degenen die blijkens de statuten de fusie moeten goedkeuren". -/
  | statutaireGoedkeurders
  | anderePartij (nummer : Nat)
  deriving DecidableEq, Repr

/-- Art. 2:315 lid 1 en 2: bij "na het voorstel … gebleken belangrijke wijzigingen in de activa en de passiva die de mededelingen in het voorstel … of in de
toelichting hebben beïnvloed" licht het bestuur deze ontvangers in. Lezing: bij een stichting komen de goedkeurders in plaats van de algemene vergadering; de
andere partijen blijven. Andere lezing: een stichting hoeft alleen de goedkeurders in te lichten. -/
@[artikel "2:315" 1, artikel "2:315" 2]
def titel7InTeLichten (vorm : Rechtsvorm) (anderen : List Nat) (naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting : Bool) : List Titel7Ontvanger :=
  if naVoorstelGebleken && belangrijk && (beinvloedtVoorstel || beinvloedtToelichting) then
    (if vorm == .stichting then .statutaireGoedkeurders else .algemeneVergadering) :: anderen.map .anderePartij
  else []

/-- **Brandt na het voorstel de grootste loods af, dan horen de aandeelhouders en de andere partij dat.** Een kleine verandering, een die al bekend was en een die
niets aan de stukken verandert, hoeft niet te worden gemeld. Bij een stichting horen de goedkeurders het. -/
theorem art2_315_loods : titel7InTeLichten .beslotenVennootschap [2] true true true false = [.algemeneVergadering, .anderePartij 2] ∧
    titel7InTeLichten .beslotenVennootschap [2] true true false true = [.algemeneVergadering, .anderePartij 2] ∧
    titel7InTeLichten .stichting [2, 3] true true true true = [.statutaireGoedkeurders, .anderePartij 2, .anderePartij 3] ∧
    titel7InTeLichten .vereniging [2] false true true true = [] ∧ titel7InTeLichten .vereniging [2] true false true true = [] ∧
    titel7InTeLichten .vereniging [2] true true false false = [] := by decide

end Wetgeving.BurgerlijkWetboek
