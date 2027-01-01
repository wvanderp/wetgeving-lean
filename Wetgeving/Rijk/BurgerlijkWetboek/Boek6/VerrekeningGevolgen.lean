import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtsvorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Geldschulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding

/-!
# Burgerlijk Wetboek Boek 6: verrekening, verdere regels (art. 6:128–6:141)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De bevoegdheid en het gevolg van verrekening staan in `Verrekening.lean` (art. 6:127 en 6:129 lid 1 en 2). Hier staan de uitzonderingen, de middelen om een verklaring haar werking te ontnemen en de rekening-courant.
`Verrekeningsverklaring.rest` geeft wat er na alles overblijft.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Wanneer mag het (art. 6:130, 6:131 en 6:135) -/

/-- De overgang van een vordering, of een beslag of beperkt recht daarop, gezien vanuit de schuldenaar die wil verrekenen (art. 6:130). -/
@[artikel "6:130" 1, artikel "6:130" 2, artikel "6:130" 3]
inductive Vorderingswissel where
  /-- Lid 1: overgang onder bijzondere titel op dag `op`. -/
  | overgang (op : Dag)
  /-- Lid 2: beslag. -/
  | beslag (op : Dag)
  /-- Lid 2: een beperkt recht dat op deze dag is meegedeeld; `none` zolang dat niet is gebeurd. Leeskeuze: de dag van de mededeling telt, want lid 2 stelt die als eis. Andere lezing: de dag van de vestiging, omdat lid 1 "vóór de overgang" zegt. -/
  | beperktRecht (meegedeeld : Option Dag)
  /-- Lid 3: overgang of beperkt recht op toonder- of orderpapier, geschied volgens art. 3:93. -/
  | papierVolgens3_93
  deriving DecidableEq, Repr

/-- De tegenvordering van de schuldenaar op de oorspronkelijke schuldeiser. -/
@[artikel "6:130" 1]
structure OudeTegenvordering where
  zelfdeRechtsverhouding : Bool
  /-- De dag waarop zij aan de schuldenaar is opgekomen én opeisbaar was. -/
  opgekomenEnOpeisbaar : Option Dag
  deriving DecidableEq, Repr

/-- Art. 6:130: kan de schuldenaar haar ondanks de wissel nog in verrekening brengen? Bij toonder- en orderpapier geeft dit artikel hem dat niet. -/
@[artikel "6:130" 1, artikel "6:130" 2, artikel "6:130" 3]
def OudeTegenvordering.nogTeVerrekenen (t : OudeTegenvordering) (w : Vorderingswissel) : Bool := match w with
  | .overgang op | .beslag op => t.zelfdeRechtsverhouding || t.opgekomenEnOpeisbaar.any (· < op)
  | .beperktRecht m => m.all fun op => t.zelfdeRechtsverhouding || t.opgekomenEnOpeisbaar.any (· < op)
  | .papierVolgens3_93 => false

/-- **De klant met een klacht over de levering kan die ook tegen de factoormaatschappij verrekenen**, hoe laat zij ook opkomt. Een losse vordering op de leverancier van na de overdracht niet, en bij een wissel geen van beide. -/
theorem art6_130_factoring (op : Dag) (n : Option Dag) : (OudeTegenvordering.mk true n).nogTeVerrekenen (.overgang op) = true ∧ (OudeTegenvordering.mk false (some op)).nogTeVerrekenen (.overgang op) = false ∧
    (OudeTegenvordering.mk false (some op)).nogTeVerrekenen (.overgang (op + 1)) = true ∧ (OudeTegenvordering.mk true n).nogTeVerrekenen .papierVolgens3_93 = false := by
  simp [OudeTegenvordering.nogTeVerrekenen]

/-- Art. 3:94 lid 3 naast art. 6:130 lid 1: welke overgang telt voor schuldenaar `i` als hij op dag `verklaardOp` verrekent? Een levering kan hem pas na mededeling worden tegengeworpen; `none`: voor hem is er nog geen overgang en geldt gewoon art. 6:127.
Leeskeuze: na de mededeling telt de dag waarop de vordering overging, want lid 1 zegt "vóór de overgang". Andere lezing: dan telt de dag van de mededeling, omdat art. 3:94 lid 3 de levering pas vanaf die dag laat tegenwerpen en de schuldenaar tot dan niets kon weten.
Het gevolg van de keuze: een losse tegenvordering uit de tijd tussen overgang en mededeling kan de schuldenaar op de dag voor de mededeling nog verrekenen en op de dag zelf niet meer. Voor een tegenvordering uit dezelfde rechtsverhouding, of die al voor de overgang opgekomen en opeisbaar was, maakt het niet uit. Bij een beperkt recht (`Vorderingswissel.beperktRecht`) telt de mededeling wel, omdat lid 2 haar zelf noemt. -/
@[artikel "6:130" 1, artikel "3:94" 3]
def Cessie.wisselVoorSchuldenaar (c : Cessie) (verklaardOp : Dag) (i : Nat := 0) : Option Vorderingswissel :=
  if c.schuldenaarMoetAanVerkrijgerBetalen verklaardOp i then c.overgegaanOp.map .overgang else none

/-- **Wie een stille cessie nog niet kent, verrekent alsof er niets is gebeurd** (art. 3:94 lid 3). Verklaart hij pas na de mededeling, dan is een tegenvordering uit de tussentijd te laat: de vordering was al overgegaan toen zij opkwam. -/
theorem art6_130_stilleCessie (akte mededeling t v : Dag) (h1 : akte ≤ t) (h2 : t < mededeling) :
    let c : Cessie := { akteOp := akte, vorm := .stilAuthentiek, mededelingen := [some { op := mededeling }] }
    (v < mededeling → c.wisselVoorSchuldenaar v = none) ∧ (mededeling ≤ v → (c.wisselVoorSchuldenaar v).map (OudeTegenvordering.mk false (some t)).nogTeVerrekenen = some false) := by
  have e (v : Dag) : Cessie.schuldenaarMoetAanVerkrijgerBetalen { akteOp := akte, vorm := .stilAuthentiek, mededelingen := [some { op := mededeling }] } v = (decide (mededeling ≤ v) && decide (akte ≤ v)) := rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp [Cessie.wisselVoorSchuldenaar, e, Nat.not_le.2 h]
  · have ha : akte ≤ v := Nat.le_trans h1 (Nat.le_of_lt (Nat.lt_of_lt_of_le h2 h))
    simp [Cessie.wisselVoorSchuldenaar, e, h, ha, Cessie.overgegaanOp, GecedeerdeVordering.stilMogelijk, GecedeerdeVordering.overVanaf, OudeTegenvordering.nogTeVerrekenen]; exact h1

/-- **Een tegenvordering die nog niet opeisbaar is, helpt alleen als zij uit dezelfde rechtsverhouding komt**, na een overgang, een beslag en een meegedeeld beperkt recht. -/
theorem art6_130_nogNietOpeisbaar (z : Bool) (op : Dag) : let t : OudeTegenvordering := ⟨z, none⟩
    t.nogTeVerrekenen (.overgang op) = z ∧ t.nogTeVerrekenen (.beslag op) = z ∧ t.nogTeVerrekenen (.beperktRecht (some op)) = z := by simp [OudeTegenvordering.nogTeVerrekenen]

/-- Hoe het met het afdwingen van de vordering staat waarmee iemand wil verrekenen (art. 6:127 lid 2 en 6:131). -/
@[artikel "6:131" 1, artikel "6:131" 2]
structure Vorderingsstand where
  /-- Afgezien van verjaring en uitstel kan betaling worden afgedwongen. -/
  afdwingbaar : Bool := true
  /-- De dag waarop de bevoegdheid tot verrekening ontstond. -/
  bevoegdSinds : Dag
  /-- De laatste dag voordat de rechtsvordering verjaarde. -/
  verjaartNa : Option Dag := none
  /-- De schuldeiser verleende uitstel van betaling of van executie; `some true`: bij wijze van gunst. -/
  uitstel : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 6:131: telt de vordering als afdwingbaar op dag `d`? Een bevoegdheid die er voor de verjaring was, eindigt daardoor niet (lid 1). Uitstel bij wijze van gunst staat niet in de weg, ander uitstel wel (lid 2). -/
@[artikel "6:131" 1, artikel "6:131" 2]
def Vorderingsstand.teltAlsAfdwingbaar (v : Vorderingsstand) (d : Dag) : Bool := v.afdwingbaar && (!isVerjaard v.verjaartNa d || !isVerjaard v.verjaartNa v.bevoegdSinds) && v.uitstel.getD true

/-- **Verjaard, maar nog wel te verrekenen**, als beide schulden elkaar al voor de verjaring troffen. Ontstaat de andere schuld pas daarna, dan is het te laat. -/
theorem art6_131_verjaard (v d : Dag) (h : v < d) : ({ bevoegdSinds := v, verjaartNa := some v } : Vorderingsstand).teltAlsAfdwingbaar d = true ∧ ({ bevoegdSinds := v + 1, verjaartNa := some v } : Vorderingsstand).teltAlsAfdwingbaar d = false := by
  simp [Vorderingsstand.teltAlsAfdwingbaar, isVerjaard, h]

/-- **Wie uit coulance uitstel gaf, mag toch verrekenen; wie een betalingsregeling afsprak niet.** -/
theorem art6_131_uitstel (b d : Dag) : ({ bevoegdSinds := b, uitstel := some true } : Vorderingsstand).teltAlsAfdwingbaar d = true ∧ ({ bevoegdSinds := b, uitstel := some false } : Vorderingsstand).teltAlsAfdwingbaar d = false := by
  simp [Vorderingsstand.teltAlsAfdwingbaar, isVerjaard]

/-- Art. 6:135 onder a en b: het deel van de eigen schuld waarvoor de schuldenaar niet bevoegd is tot verrekening. `beslagvrij`: het deel van de vordering van de wederpartij waarop beslag niet geldig zou zijn. -/
@[artikel "6:135"]
def art6_135_uitgesloten (schuld beslagvrij : Nat) (opzettelijkToegebrachteSchade : Bool) : Nat := if opzettelijkToegebrachteSchade then schuld else min schuld beslagvrij

/-! ## Op toonder- en orderpapier (art. 6:128) -/

/-- Hoe de schuldeiser van een vordering aan toonder of order verrekent. -/
@[artikel "6:128" 1, artikel "6:128" 2, artikel "6:128" 3]
structure Papierverrekening where
  /-- De verklaring staat op het papier. -/
  opPapier : Bool := false
  papierAfgegeven : Bool := false
  /-- Een schriftelijke verklaring, gericht tot de wederpartij. -/
  schriftelijkGericht : Bool := false
  /-- Lid 2: de verrekening betreft niet de hele vordering, of hij heeft het papier nog voor andere rechten nodig. -/
  magHouden : Bool := false
  /-- Lid 3: de wederpartij verlangt bewijs of zekerheid. -/
  wederpartijVerlangt : Bool := true
  vernietigdOfWaardeloosAangetoond : Bool := false
  /-- Lid 3: het aantal jaren zekerheid, en hoe lang de wederpartij nog aan een vordering blootstaat. -/
  zekerheidsjaren : Option Nat := none
  verwachteJaren : Nat := 20
  deriving DecidableEq, Repr

/-- Art. 6:128: is de vordering op de voorgeschreven wijze in verrekening gebracht? Een vordering op naam kent deze vormen niet. -/
@[artikel "6:128" 1, artikel "6:128" 2, artikel "6:128" 3]
def Papierverrekening.werkt (p : Papierverrekening) (vorm : Vorderingsvorm) : Bool :=
  vorm == .opNaam || (p.opPapier && p.papierAfgegeven) || (p.magHouden && p.opPapier && p.schriftelijkGericht) ||
    (p.schriftelijkGericht && (!p.wederpartijVerlangt || p.vernietigdOfWaardeloosAangetoond || p.zekerheidsjaren.any (art6_49_zekerheidsduur p.verwachteJaren)))

/-- **Een cheque kwijt? Een brief is genoeg, met twintig jaar zekerheid**, of korter als de ander korter risico loopt. Dezelfde duur als bij betaling van zo'n papier (art. 6:49 lid 3). -/
theorem art6_128_kwijt (j v : Nat) : ({ schriftelijkGericht := true, zekerheidsjaren := some j, verwachteJaren := v } : Papierverrekening).werkt .aanToonder = art6_49_zekerheidsduur v j ∧
    ({ schriftelijkGericht := true, zekerheidsjaren := some 19 } : Papierverrekening).werkt .aanToonder = false ∧ ({ schriftelijkGericht := true } : Papierverrekening).werkt .aanOrder = false ∧ ({} : Papierverrekening).werkt .opNaam = true := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp [Papierverrekening.werkt]

/-! ## Een verklaring haar werking ontnemen (art. 6:132, 6:133, 6:137 lid 2 en 6:138 lid 2) -/

/-- De grond waarop de wederpartij nakoming van haar eigen verbintenis kon weigeren (art. 6:132). -/
@[artikel "6:132"]
inductive Weigeringsgrond where
  /-- Zij mocht haar nakoming opschorten (art. 6:52, 6:262 en 6:263). -/
  | opschorting (g : Opschortingsgrond) (b : Opschortingsbeletsel)
  /-- De rechtsvordering tegen haar is verjaard. -/
  | verjaring
  | andere (aanwezig : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:132 naast art. 6:131 lid 1: kan zij daarmee de verklaring haar werking ontnemen? Met verjaring niet: die laat de bevoegdheid tot verrekening juist bestaan. -/
@[artikel "6:132", artikel "6:131" 1]
def Weigeringsgrond.telt : Weigeringsgrond → Bool
  | .opschorting g b => g.magOpschorten b
  | .verjaring => false
  | .andere a => a

/-- Kosten, verschenen rente en hoofdsom (met lopende rente) van één schuld, in de volgorde van art. 6:44 lid 1. -/
@[artikel "6:137" 2]
structure Schulddelen where
  kosten : Nat
  rente : Nat
  hoofdsom : Nat
  deriving DecidableEq, Repr

/-- Art. 6:137 lid 2: wijkt de volgorde in de verklaring af van die van art. 6:44 lid 1? Vergeleken wordt wat er van elk deel overblijft als hetzelfde bedrag volgens dat lid wordt toegerekend. -/
@[artikel "6:137" 2]
def Schulddelen.andereVolgorde (openstaand verklaard : Schulddelen) : Bool :=
  (openstaand.kosten - verklaard.kosten, openstaand.rente - verklaard.rente, openstaand.hoofdsom - verklaard.hoofdsom) !=
    art6_44_rest (verklaard.kosten + verklaard.rente + verklaard.hoofdsom) openstaand.kosten openstaand.rente openstaand.hoofdsom

/-- Wat de wederpartij tegen een verrekeningsverklaring inbrengt. -/
@[artikel "6:132", artikel "6:133", artikel "6:137" 2, artikel "6:138" 2]
inductive Verrekeningsverweer where
  /-- Art. 6:132: zij had grond om nakoming van haar verbintenis te weigeren. -/
  | weigeringsgrond (g : Weigeringsgrond)
  /-- Art. 6:133: zij verrekent zelf, met haar eigen bevoegdheid. De twee dagen: tot wanneer de eerste en de eigen verrekening terugwerken. -/
  | eigenVerrekening (eigenBevoegd : Bool) (eersteTot eigenTot : Dag)
  /-- Art. 6:137 lid 2: wat haar verschuldigd was, met de volgens art. 6:129 berekende rente, en hoe de verklaring daarop heeft toegerekend. -/
  | andereToerekening (openstaand verklaard : Schulddelen)
  /-- Art. 6:138 lid 2: de plaatsen van voldoening verschillen en zij heeft een gerechtvaardigd belang bij nakoming. -/
  | anderePlaats (verschilt gerechtvaardigdBelang : Bool)
  deriving DecidableEq, Repr

/-- Ontneemt het verweer de verklaring haar werking? Het moet steeds onverwijld gebeuren; bij art. 6:132 vanaf het moment dat de wederpartij dit beroep kon doen. -/
@[artikel "6:132", artikel "6:133", artikel "6:137" 2, artikel "6:138" 2]
def Verrekeningsverweer.slaagt (v : Verrekeningsverweer) (onverwijld : Bool) : Bool := onverwijld && match v with
  | .weigeringsgrond g => g.telt
  | .eigenVerrekening b eerste eigen => b && decide (eigen < eerste)
  | .andereToerekening o t => o.andereVolgorde t
  | .anderePlaats v b => v && b

/-- **Wie eerst de hoofdsom wegstreept en de kosten laat staan, loopt tegen een protest aan** (art. 6:137 lid 2 en 6:44 lid 1). In de volgorde kosten, rente, hoofdsom slaagt het protest niet. -/
theorem art6_137_lid2_protest : let schuld : Schulddelen := ⟨50, 200, 1000⟩
    (Verrekeningsverweer.andereToerekening schuld ⟨0, 0, 100⟩).slaagt true = true ∧ (Verrekeningsverweer.andereToerekening schuld ⟨0, 100, 0⟩).slaagt true = true ∧
    (Verrekeningsverweer.andereToerekening schuld ⟨50, 50, 0⟩).slaagt true = false ∧ (Verrekeningsverweer.andereToerekening schuld ⟨50, 200, 300⟩).slaagt true = false ∧ (Verrekeningsverweer.andereToerekening schuld ⟨50, 100, 400⟩).slaagt true = true := by decide

/-- **Alleen wie verder terug kan, wint de wedloop om te verrekenen**; bij gelijke stand blijft de eerste verklaring staan. Te lang wachten kost elk verweer. -/
theorem art6_133_verderTerug (a b : Dag) (h : (Verrekeningsverweer.eigenVerrekening true a b).slaagt true = true) :
    (Verrekeningsverweer.eigenVerrekening true b a).slaagt true = false ∧ (Verrekeningsverweer.eigenVerrekening true a a).slaagt true = false ∧ ∀ v : Verrekeningsverweer, v.slaagt false = false := by
  simp only [Verrekeningsverweer.slaagt, Bool.true_and, decide_eq_true_eq] at h
  refine ⟨?_, ?_, fun v => by simp [Verrekeningsverweer.slaagt]⟩
  · simp [Verrekeningsverweer.slaagt]; exact Nat.le_of_lt h
  · simp [Verrekeningsverweer.slaagt]

/-! ## Het hele resultaat -/

/-- Een verrekeningsverklaring met alles wat haar werking bepaalt. Partijen, afdwingbaarheid en gescheiden vermogens staan in `tegen`; een overgang en de verjaring komen daar nog bij. -/
@[artikel "6:127" 1, artikel "6:128", artikel "6:130", artikel "6:131", artikel "6:132", artikel "6:135"]
structure Verrekeningsverklaring where
  tegen : Tegenvordering
  /-- Art. 6:130: de vordering waartegen hij verrekent, is overgegaan, beslagen of bezwaard. `tegen.zelfdeWederpartij` gaat dan over de oorspronkelijke schuldeiser. -/
  wissel : Option (OudeTegenvordering × Vorderingswissel) := none
  /-- Art. 6:131: verjaring en uitstel van de tegenvordering, op de dag van de verklaring. `tegen.afdwingbaar` laat die twee dan buiten beschouwing. -/
  stand : Option (Vorderingsstand × Dag) := none
  vorm : Vorderingsvorm := .opNaam
  papier : Papierverrekening := {}
  /-- Art. 6:135 onder a. -/
  beslagvrij : Nat := 0
  /-- Art. 6:135 onder b. -/
  opzettelijkeSchade : Bool := false
  /-- Het verweer van de wederpartij, en of het onverwijld is gevoerd. -/
  verweer : Option (Verrekeningsverweer × Bool) := none
  deriving DecidableEq, Repr

/-- De tegenvordering zoals zij voor art. 6:127 lid 2 telt, na toepassing van art. 6:130 en 6:131. -/
@[artikel "6:127" 2, artikel "6:130" 1, artikel "6:131" 1]
def Verrekeningsverklaring.tegenvordering (v : Verrekeningsverklaring) : Tegenvordering :=
  { v.tegen with zelfdeWederpartij := v.tegen.zelfdeWederpartij && v.wissel.all fun (t, w) => t.nogTeVerrekenen w
                 afdwingbaar := v.tegen.afdwingbaar && v.stand.all fun (s, d) => s.teltAlsAfdwingbaar d }

/-- Heeft de verklaring de goede vorm (art. 6:128), en heeft geen verweer haar haar werking ontnomen (art. 6:132, 6:133, 6:137 lid 2 en 6:138 lid 2)? -/
@[artikel "6:128" 1, artikel "6:132"]
def Verrekeningsverklaring.houdtStand (v : Verrekeningsverklaring) : Bool := v.papier.werkt v.vorm && !v.verweer.any fun (w, o) => w.slaagt o

/-- Wat er van de schuld en van de vordering overblijft. Alleen over het deel dat niet is uitgesloten, kan worden verrekend. -/
@[artikel "6:127" 1, artikel "6:128" 1, artikel "6:132", artikel "6:135"]
def Verrekeningsverklaring.rest (v : Verrekeningsverklaring) (schuld vordering : Nat) : Nat × Nat :=
  let buiten := art6_135_uitgesloten schuld v.beslagvrij v.opzettelijkeSchade
  let r := art6_127_lid1_rest v.tegenvordering v.houdtStand (schuld - buiten) vordering
  (buiten + r.1, r.2)

/-- **Na een overdracht verrekent de schuldenaar wat uit hetzelfde contract komt, en wat ouder is dan de overdracht** (art. 6:130 lid 1). Een losse latere tegenvordering laat alles staan, behalve als hij van de stille cessie nog niets had gehoord (art. 3:94 lid 3). -/
theorem art6_130_rest : let t : Tegenvordering := ⟨true, true, true, true, false⟩
    let na (oud : OudeTegenvordering) (w : Option Vorderingswissel) := ({ tegen := t, wissel := w.map (oud, ·) } : Verrekeningsverklaring).rest 1000 1000
    let c : Cessie := { akteOp := 10, vorm := .stilAuthentiek, mededelingen := [some { op := 20 }] }
    na ⟨true, none⟩ (some (.overgang 10)) = (0, 0) ∧ na ⟨false, some 9⟩ (some (.overgang 10)) = (0, 0) ∧ na ⟨false, some 12⟩ (some (.overgang 10)) = (1000, 1000) ∧
    na ⟨false, some 12⟩ (c.wisselVoorSchuldenaar 14) = (0, 0) ∧ na ⟨false, some 12⟩ (c.wisselVoorSchuldenaar 20) = (1000, 1000) := by decide

/-- **Verjaring is geen grond om een verrekening tegen te houden** (art. 6:131 lid 1 en 6:132). Kon A al verrekenen voordat zijn vordering verjaarde, dan vallen beide schulden weg, ook als B zich meteen op verjaring beroept. Kon hij het pas daarna, dan blijft alles staan.
Mocht B zijn betaling opschorten, dan slaagt zijn beroep wel, en ook met een andere grond om te weigeren. -/
theorem art6_132_verjaring (v d : Dag) (h : v < d) : let t : Tegenvordering := ⟨true, true, true, true, false⟩
    let na (sinds : Dag) (g : Weigeringsgrond) := ({ tegen := t, stand := some ({ bevoegdSinds := sinds, verjaartNa := some v }, d), verweer := some (.weigeringsgrond g, true) } : Verrekeningsverklaring).rest 1000 1000
    na v .verjaring = (0, 0) ∧ na (v + 1) .verjaring = (1000, 1000) ∧ na v (.opschorting (.algemeen true true) {}) = (1000, 1000) ∧ na v (.opschorting (.algemeen true false) {}) = (0, 0) ∧
    na v (.andere true) = (1000, 1000) ∧ na v (.andere false) = (0, 0) := by
  have ht (s : Dag) : ({ bevoegdSinds := s, verjaartNa := some v } : Vorderingsstand).teltAlsAfdwingbaar d = !decide (v < s) := by simp [Vorderingsstand.teltAlsAfdwingbaar, isVerjaard, h]
  have ho (b : Bool) : (Opschortingsgrond.algemeen true b).magOpschorten {} = b := by cases b <;> decide
  simp [Verrekeningsverklaring.rest, Verrekeningsverklaring.tegenvordering, Verrekeningsverklaring.houdtStand, Tegenvordering.magVerrekenen, ht, ho, Verrekeningsverweer.slaagt, Weigeringsgrond.telt,
    Papierverrekening.werkt, art6_135_uitgesloten, art6_127_lid1_rest]

/-- **De beslagvrije voet blijft ook bij verrekening heel.** Wie € 1.500 loon moet betalen en € 1.000 tegoed heeft, moet bij een beslagvrij deel van € 1.200 toch € 1.200 betalen en houdt € 700 tegoed. -/
theorem art6_135_a_beslagvrij : let t : Tegenvordering := ⟨true, true, true, true, false⟩
    ({ tegen := t, beslagvrij := 120000 } : Verrekeningsverklaring).rest 150000 100000 = (120000, 70000) ∧ ({ tegen := t } : Verrekeningsverklaring).rest 150000 100000 = (50000, 0) := by decide

/-- **Wie opzettelijk schade deed, kan die niet wegstrepen tegen wat hij nog krijgt.** -/
theorem art6_135_b_opzet (t : Tegenvordering) (s v : Nat) : ({ tegen := t, opzettelijkeSchade := true } : Verrekeningsverklaring).rest s v = (s, v) := by
  simp [Verrekeningsverklaring.rest, art6_135_uitgesloten, art6_127_lid1_rest]

/-- Een geslaagd verweer ontneemt deze verklaring haar werking: door haar gaat niets teniet. Bij art. 6:133 heeft de eigen verrekening van de wederpartij wel gevolg; dat is een nieuwe `Verrekeningsverklaring`. -/
theorem Verrekeningsverklaring.rest_verweer (v : Verrekeningsverklaring) (w : Verrekeningsverweer) (s t : Nat) (h : w.slaagt true = true) : ({ v with verweer := some (w, true) } : Verrekeningsverklaring).rest s t = (s, t) := by
  have hb : art6_135_uitgesloten s v.beslagvrij v.opzettelijkeSchade ≤ s := by
    unfold art6_135_uitgesloten; split
    · exact Nat.le_refl s
    · exact Nat.min_le_left _ _
  simp [Verrekeningsverklaring.rest, Verrekeningsverklaring.houdtStand, h, art6_127_lid1_rest, Nat.add_sub_cancel' hb]

/-! ## Koers, volgorde en plaats (art. 6:129 lid 3, 6:137 lid 1 en 6:138 lid 1) -/

/-- Art. 6:129 lid 3: de koers is die van een wederzijdse betaling op de dag van de verrekening, ook al werkt zij verder terug. -/
@[artikel "6:129" 3]
def art6_129_lid3_waarde (k : Koersbron) (bedrag : Nat) (dagVerrekening : Dag) : Nat := k.omgerekend bedrag dagVerrekening

/-- **De verrekening werkt terug, de koers niet.** -/
theorem art6_129_lid3_koersNietTerug (sinds verklaard : Dag) (h : sinds < verklaard) : let k : Koersbron := { verschaffing := fun d => if d < verklaard then 12000 else 10000 }
    art6_129_lid3_waarde k 100000 verklaard = 100000 ∧ k.omgerekend 100000 (art6_129_werktTerugTot sinds none) = 120000 := by
  simp [art6_129_lid3_waarde, Koersbron.omgerekend, Koersbron.koers, art6_129_werktTerugTot, h]

/-- Art. 6:137 lid 1: zegt de verklaring niet welke verbintenissen zijn bedoeld, dan geldt de volgorde van art. 6:43 lid 2 en, binnen een verbintenis, die van art. 6:44 lid 1 (`art6_137_perDeel`). Uitkomst: per schuld het verrekende bedrag, en wat overblijft. -/
@[artikel "6:137" 1]
def art6_137_toerekenen (bedrag : Nat) (schulden : List SchuldVoorToerekening) (aangegeven : Option Nat) : List (Nat × Nat) × Nat := art6_43_toerekenen bedrag schulden aangegeven

/-- Een schuld met haar kosten, rente en hoofdsom, voor de toerekening van art. 6:137 lid 1. -/
@[artikel "6:137" 1]
structure SchuldMetDelen where
  nummer : Nat
  delen : Schulddelen
  opeisbaar : Bool := true
  gewicht : Nat := 1
  ontstaan : Dag

/-- Dezelfde schuld voor art. 6:43 lid 2: daar telt alleen het hele bedrag. -/
@[artikel "6:137" 1]
def SchuldMetDelen.alsGeheel (s : SchuldMetDelen) : SchuldVoorToerekening := ⟨s.nummer, s.delen.kosten + s.delen.rente + s.delen.hoofdsom, s.opeisbaar, s.gewicht, s.ontstaan⟩

/-- Art. 6:137 lid 1 met art. 6:43 lid 2 en 6:44 lid 1: wat er na de verrekening van elke schuld overblijft aan kosten, verschenen rente en hoofdsom. -/
@[artikel "6:137" 1]
def art6_137_perDeel (bedrag : Nat) (schulden : List SchuldMetDelen) (aangegeven : Option Nat) : List (Nat × Nat × Nat × Nat) :=
  let perSchuld := (art6_137_toerekenen bedrag (schulden.map (·.alsGeheel)) aangegeven).1
  schulden.map fun s => (s.nummer, art6_44_rest ((perSchuld.lookup s.nummer).getD 0) s.delen.kosten s.delen.rente s.delen.hoofdsom)

/-- **Een verklaring zonder nadere aanduiding eet eerst de kosten en de rente van de drukkendste schuld op**, en komt dan pas aan de hoofdsom en aan de volgende schuld toe. Wijst de verklaring een schuld aan, dan geldt binnen die schuld dezelfde volgorde. -/
theorem art6_137_lid1_kostenEerst : let a : SchuldMetDelen := { nummer := 1, delen := ⟨50, 200, 1000⟩, gewicht := 1, ontstaan := 1 }
    let b : SchuldMetDelen := { nummer := 2, delen := ⟨40, 60, 300⟩, gewicht := 2, ontstaan := 9 }
    art6_137_perDeel 90 [a, b] none = [(1, 50, 200, 1000), (2, 0, 10, 300)] ∧ art6_137_perDeel 500 [a, b] none = [(1, 0, 150, 1000), (2, 0, 0, 0)] ∧ art6_137_perDeel 100 [a, b] (some 1) = [(1, 0, 150, 1000), (2, 40, 60, 300)] := by decide +kernel

/-- **Zwijgt de verklaring, dan gaat de drukkendste opeisbare schuld eerst**; wijst zij een schuld aan, dan die. -/
theorem art6_137_drukkendste : let a : SchuldVoorToerekening := ⟨1, 500, true, 1, 1⟩
    let b : SchuldVoorToerekening := ⟨2, 500, true, 2, 9⟩
    art6_137_toerekenen 600 [a, b] none = ([(2, 500), (1, 100)], 0) ∧ art6_137_toerekenen 600 [a, b] (some 1) = ([(1, 500)], 100) := by decide +kernel

/-- Art. 6:138 lid 1: een verschil in de plaats van voldoening sluit verrekening niet uit, maar wie verrekent, vergoedt de schade doordat niet over en weer op de juiste plaats wordt voldaan. -/
@[artikel "6:138" 1]
def art6_138_lid1_vergoeding (plaatsVerschilt : Bool) (schadeDaardoor : Nat) : Nat := if plaatsVerschilt then schadeDaardoor else 0

/-- **De wederpartij kiest: de schade vergoed krijgen, of, met een goede reden, de verrekening tegenhouden.** -/
theorem art6_138_keuze (s : Nat) (g : Bool) : art6_138_lid1_vergoeding true s = s ∧ art6_138_lid1_vergoeding false s = 0 ∧ (Verrekeningsverweer.anderePlaats true g).slaagt true = g ∧ (Verrekeningsverweer.anderePlaats false g).slaagt true = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Verrekening en andere middelen (art. 6:134, 6:136, 6:139 en 6:141) -/

/-- Is de schuldenaar voor deze schuld bevoegd tot verrekening? Art. 6:127 en 6:130–6:131, en voor een deel of geheel niet volgens art. 6:135. -/
@[artikel "6:127" 2, artikel "6:135"]
def Verrekeningsverklaring.bevoegd (v : Verrekeningsverklaring) (schuld : Nat) : Bool := v.tegenvordering.magVerrekenen && decide (art6_135_uitgesloten schuld v.beslagvrij v.opzettelijkeSchade < schuld)

/-- Art. 6:134: een ontbinding wegens niet-nakoming houdt geen stand als de schuldenaar uit de wederkerige overeenkomst, "die tot verrekening bevoegd is", daarvan onverwijld gebruik maakt. `v`: zijn verklaring.
Leeskeuze: is hij maar voor een deel van de schuld bevoegd, of is zijn vordering kleiner, dan is dat naar de tekst genoeg. Andere lezing: voor de rest blijft hij tekortschieten, en daarvoor blijft de ontbinding staan. -/
@[artikel "6:134"]
def art6_134_ontbonden (magOntbinden : Bool) (v : Verrekeningsverklaring) (schuld : Nat) (onverwijld : Bool) : Bool := magOntbinden && !(v.bevoegd schuld && v.houdtStand && onverwijld)

/-- **Wie nog geld tegoed heeft, kan een ontbinding wegens zijn betalingsachterstand terugdraaien door meteen te verrekenen**, bijvoorbeeld de huurder van een auto. Wacht hij, dan blijft de ontbinding staan; is hij niet bevoegd, ook (`art6_134_onbevoegd`). Zonder verzuim was ontbinden al niet mogelijk (art. 6:265).
Het artikel gaat over ontbinding door een verklaring (art. 6:267 lid 1). Bij huur van een gebouwde onroerende zaak kan dat meestal niet (art. 7:231 lid 1). -/
theorem art6_134_huurder (t : Tekortkoming) (d : Dag) (v : Verrekeningsverklaring) (s : Nat) (h : v.bevoegd s = true) (hs : v.houdtStand = true) : art6_134_ontbonden (t.magOntbinden d true) v s true = false ∧
    art6_134_ontbonden (t.magOntbinden d true) v s false = t.magOntbinden d true := by simp [art6_134_ontbonden, h, hs]

/-- **Een schuld waarop geen beslag mogelijk is, is niet weg te strepen om een ontbinding tegen te houden** (art. 6:135 onder a). Is een deel wel voor beslag vatbaar, dan is de schuldenaar daarvoor bevoegd. Bij schade door opzet is hij niet bevoegd (onder b), en een verrekening die zelf haar werking verloor, helpt ook niet.
De arbeidsovereenkomst is hier geen voorbeeld: die ontbindt alleen de rechter (art. 7:686). -/
theorem art6_134_onbevoegd : let t : Tegenvordering := ⟨true, true, true, true, false⟩
    let ontbonden (v : Verrekeningsverklaring) := art6_134_ontbonden true v 1500 true
    ontbonden { tegen := t, beslagvrij := 1500 } = true ∧ ontbonden { tegen := t, beslagvrij := 1499 } = false ∧ ontbonden { tegen := t } = false ∧ ontbonden { tegen := t, opzettelijkeSchade := true } = true ∧
    ontbonden { tegen := { t with afdwingbaar := false } } = true ∧ ontbonden { tegen := t, verweer := some (.weigeringsgrond (.andere true), true) } = true := by decide

/-- Art. 6:136: de rechter kan de vordering toewijzen ondanks een beroep op verrekening dat niet eenvoudig is vast te stellen. `overigensToewijsbaar`: de vordering is verder toewijsbaar. -/
@[artikel "6:136"]
def art6_136_magPasseren (overigensToewijsbaar verweerEenvoudigVastTeStellen : Bool) : Bool := overigensToewijsbaar && !verweerEenvoudigVastTeStellen

/-- **Een ingewikkelde tegenvordering houdt een heldere rekening niet tegen**, een eenvoudig vast te stellen tegenvordering wel. Is de vordering zelf niet toewijsbaar, dan helpt dit artikel de eiser niet. -/
theorem art6_136_ingewikkeld (v : Nakomingsvordering) (h : art3_296_lid1_veroordeling v = true) : art6_136_magPasseren (art3_296_lid1_veroordeling v) false = true ∧ art6_136_magPasseren (art3_296_lid1_veroordeling v) true = false ∧
    art6_136_magPasseren false false = false := by simp [art6_136_magPasseren, h]

/-- De borg, of iemand wiens goed voor de schuld van een ander is verbonden (art. 6:139). -/
@[artikel "6:139" 1, artikel "6:139" 2]
structure Zekerheidsgever where
  aansprakelijkVoor : Nat
  /-- Lid 1: het bedrag waarvoor de schuldeiser nu met een opeisbare schuld aan de schuldenaar kan verrekenen. -/
  nuVerrekenbaar : Nat := 0
  /-- Lid 2: het bedrag waarvoor de schuldeiser zo'n bevoegdheid heeft laten verloren gaan. -/
  verlorenGegaan : Nat := 0
  /-- Lid 2: hij had daarvoor een redelijke grond. -/
  redelijkeGrond : Bool := false
  /-- Lid 2: hem treft schuld. -/
  schuld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:139 lid 2: waarvoor de zekerheidsgever definitief is bevrijd. -/
@[artikel "6:139" 2]
def Zekerheidsgever.bevrijd (z : Zekerheidsgever) : Nat := if z.redelijkeGrond || !z.schuld then 0 else min z.aansprakelijkVoor z.verlorenGegaan

/-- Art. 6:139 lid 1 en 2: wat de schuldeiser nu van hem kan vragen. -/
@[artikel "6:139" 1, artikel "6:139" 2]
def Zekerheidsgever.nuTeBetalen (z : Zekerheidsgever) : Nat := z.aansprakelijkVoor - z.bevrijd - z.nuVerrekenbaar

/-- **De bank die geld van de schuldenaar onder zich heeft, moet dat eerst gebruiken; geeft zij het zonder reden terug, dan is de borg voor dat bedrag vrij.** -/
theorem art6_139_borg : ({ aansprakelijkVoor := 1000, nuVerrekenbaar := 400 } : Zekerheidsgever).nuTeBetalen = 600 ∧ ({ aansprakelijkVoor := 1000, nuVerrekenbaar := 400 } : Zekerheidsgever).bevrijd = 0 ∧
    ({ aansprakelijkVoor := 1000, verlorenGegaan := 400 } : Zekerheidsgever).nuTeBetalen = 600 ∧ ({ aansprakelijkVoor := 1000, verlorenGegaan := 400, redelijkeGrond := true } : Zekerheidsgever).nuTeBetalen = 1000 := by decide

/-- Art. 6:141: na verrekening gelden art. 6:48 lid 1 en 2 overeenkomstig: recht op een kwitantie en op teruggave van het bewijsstuk van een schuld die (deels) teniet ging. -/
@[artikel "6:141"]
def art6_141_kwitantie (verrekendBedrag : Nat) (afwijking bestaatBewijsstuk belangBijBehoud aantekening : Bool) : Bool × Bool :=
  let k := art6_48_kwitantie afwijking false bestaatBewijsstuk belangBijBehoud aantekening
  if verrekendBedrag = 0 then (false, false) else (k.1, k.2.1)

/-- **Wie door verrekening betaalt, krijgt net als bij contante betaling een kwitantie.** De bevoegdheid om zonder kwitantie op te schorten (art. 6:48 lid 3) wordt niet genoemd: er is niets meer op te schorten. -/
theorem art6_141_alsBetaling (b : Nat) (h : b ≠ 0) (a s g t : Bool) : art6_141_kwitantie b a s g t = ((art6_48_kwitantie a false s g t).1, (art6_48_kwitantie a false s g t).2.1) ∧ art6_141_kwitantie 0 a s g t = (false, false) := by
  simp [art6_141_kwitantie, h]

/-! ## De rekening-courant (art. 6:140) -/

/-- De mededeling van het saldo na de jaarlijkse afsluiting (art. 6:140 lid 2 en 3). -/
@[artikel "6:140" 2, artikel "6:140" 3]
structure Saldomededeling where
  /-- De dag waarop de rekening is afgesloten. -/
  afgeslotenOp : Dag
  saldo : Int
  /-- De "opgave van de aan deze nog niet eerder medegedeelde posten". -/
  opgave : List (Dag × Int)
  /-- De posten die de wederpartij al uit een vorige opgave kende. -/
  eerderMeegedeeld : List (Dag × Int) := []
  /-- Lid 3: de laatste dag van de redelijke tijd om te protesteren; hoe lang die duurt, is een open norm. -/
  redelijkeTijdTot : Dag
  protestOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 6:140 lid 2: kent de wederpartij nu elke post waaruit het saldo is samengesteld? Twee gelijke posten moeten ook twee keer zijn opgegeven. -/
@[artikel "6:140" 2]
def Saldomededeling.volledig (m : Saldomededeling) (posten : List (Dag × Int)) : Bool :=
  (posten.filter (·.1 ≤ m.afgeslotenOp)).all fun p => decide (posten.count p ≤ (m.eerderMeegedeeld ++ m.opgave).count p)

/-- Een rekening waarin partijen hun geldvorderingen en -schulden opnemen. Een post is positief als de houder iets te vorderen krijgt. -/
@[artikel "6:140" 1, artikel "6:140" 2, artikel "6:140" 3]
structure RekeningCourant where
  /-- De posten in de volgorde waarin partijen tot verrekening bevoegd werden. -/
  posten : List (Dag × Int)
  /-- Lid 2 en 3: de mededelingen van het saldo, na elke afsluiting één, de oudste eerst. -/
  mededelingen : List Saldomededeling := []
  deriving DecidableEq, Repr

/-- Art. 6:140 lid 1: "op ieder tijdstip" is alleen het saldo verschuldigd. -/
@[artikel "6:140" 1]
def RekeningCourant.saldoOp (r : RekeningCourant) (d : Dag) : Int := ((r.posten.filter (·.1 ≤ d)).map (·.2)).sum

/-- Art. 6:140 lid 1: een bijschrijving gaat af van de schulden "in de volgorde waarin partijen [...] tot verrekening bevoegd worden". De lijst staat in die volgorde. "Artikel 137 is niet van toepassing": of een schuld drukkender is, telt niet. Uitkomst: per schuld het verrekende bedrag, en wat overblijft. -/
@[artikel "6:140" 1]
def art6_140_lid1_toerekenen (bedrag : Nat) : List SchuldVoorToerekening → List (Nat × Nat) × Nat
  | [] => ([], bedrag)
  | s :: rest =>
    let nu := min bedrag s.openstaand
    let r := art6_140_lid1_toerekenen (bedrag - nu) rest
    (if nu = 0 then r.1 else (s.nummer, nu) :: r.1, r.2)

/-- **In de rekening-courant gaat de eerste schuld voor, bij gewone verrekening de drukkendste.** Dezelfde twee schulden en hetzelfde bedrag geven dus een andere uitkomst dan art. 6:137. -/
theorem art6_140_lid1_niet137 : let a : SchuldVoorToerekening := ⟨1, 500, true, 1, 1⟩
    let b : SchuldVoorToerekening := ⟨2, 500, true, 2, 9⟩
    art6_140_lid1_toerekenen 600 [a, b] = ([(1, 500), (2, 100)], 0) ∧ art6_137_toerekenen 600 [a, b] none = ([(2, 500), (1, 100)], 0) ∧
    art6_140_lid1_toerekenen 500 [a, b] = ([(1, 500)], 0) ∧ art6_140_lid1_toerekenen 501 [a, b] = ([(1, 500), (2, 1)], 0) ∧ art6_140_lid1_toerekenen 1200 [a, b] = ([(1, 500), (2, 500)], 200) := by decide +kernel

/-- Art. 6:140 lid 2: is op dag `d` een nieuwe afsluiting met mededeling nodig? De partij die de rekening bijhoudt, sluit haar jaarlijks af. -/
@[artikel "6:140" 2]
def art6_140_lid2_afsluiten (vorigeAfsluiting d : Dag) : Bool := decide (jarenLater vorigeAfsluiting 1 ≤ d)

/-- Art. 6:140 lid 3: geldt het meegedeelde saldo op dag `d` als vastgesteld? De redelijke tijd is dan voorbij en er is niet op tijd geprotesteerd. Leeskeuze: zonder volledige opgave van de posten is het saldo niet "ingevolge het vorige lid" medegedeeld en komt het niet vast te staan. Andere lezing: het staat vast, behalve voor de vergeten post. -/
@[artikel "6:140" 2, artikel "6:140" 3]
def Saldomededeling.staatVast (m : Saldomededeling) (posten : List (Dag × Int)) (d : Dag) : Bool :=
  m.volledig posten && decide (m.redelijkeTijdTot < d) && !m.protestOp.any (· ≤ m.redelijkeTijdTot)

/-- Art. 6:140 lid 3: het laatste saldo dat op dag `d` is vastgesteld. Een nieuw overzicht dat nog niet vaststaat, laat het vorige staan. -/
@[artikel "6:140" 3]
def RekeningCourant.vastgesteld (r : RekeningCourant) (d : Dag) : Option Int := ((r.mededelingen.filter (·.staatVast r.posten d)).getLast?).map (·.saldo)

/-- Art. 6:140 lid 4: kan op dag `d` met succes een beroep worden gedaan op verjaring of op een vervaltermijn van een post van dag `postOp`? `laatsteDag`: de laatste dag van die termijn. Is een saldo waarin de post zit op dag `d` vastgesteld, dan niet meer. Een post van na de afsluiting zit er niet in. -/
@[artikel "6:140" 4]
def RekeningCourant.postVerjaardOfVervallen (r : RekeningCourant) (postOp : Dag) (laatsteDag : Option Dag) (d : Dag) : Bool :=
  isVerjaard laatsteDag d && !r.mededelingen.any fun m => m.staatVast r.posten d && decide (postOp ≤ m.afgeslotenOp)

/-- Art. 6:140 lid 4: de laatste dag van de vordering tot betaling van het saldo: "door verloop van vijf jaren na de dag, volgende op die waarop de rekening is geëindigd en het saldo opeisbaar is geworden". Beide moeten zijn gebeurd.
Leeskeuze: naar de letter. Andere bepalingen, zoals art. 3:307 lid 1, zeggen "na de aanvang van de dag, volgende op die waarop"; hier ontbreekt "de aanvang van", dus die volgende dag telt zelf niet mee. Andere lezing: hetzelfde bedoeld als bij art. 3:307, en dan eindigt de termijn een dag eerder. -/
@[artikel "6:140" 4]
def art6_140_lid4_laatsteDag (geeindigd opeisbaar : Dag) : Dag := ({ feit := max geeindigd opeisbaar + 1, jaren := 5 } : Verjaringstermijn).laatsteDag

/-- Art. 6:140 lid 5: de rechtsverhouding tussen partijen kan iets anders meebrengen dan lid 1–4. -/
@[artikel "6:140" 5]
def art6_140_lid5_geldt {α : Type} (volgensDeWet : α) (volgensRechtsverhouding : Option α) : α := volgensRechtsverhouding.getD volgensDeWet

/-- **Zwijgen over het jaaroverzicht heeft gevolgen, maar pas als de redelijke tijd om is.** Dan staat het saldo vast, ook als het bedrag niet klopt met de posten. Een protest op de laatste dag is nog op tijd, een dag later niet. -/
theorem art6_140_zwijgen (posten : List (Dag × Int)) (s : Int) (a t : Dag) : let r (p : Option Dag) : RekeningCourant := { posten, mededelingen := [{ afgeslotenOp := a, saldo := s, opgave := posten, redelijkeTijdTot := t, protestOp := p }] }
    (r none).vastgesteld t = none ∧ (r none).vastgesteld (t + 1) = some s ∧ (r (some t)).vastgesteld (t + 1) = none ∧ (r (some (t + 1))).vastgesteld (t + 1) = some s ∧ (RekeningCourant.mk posten []).vastgesteld t = none := by
  simp [RekeningCourant.vastgesteld, Saldomededeling.staatVast, Saldomededeling.volledig]

/-- **Een nieuw jaaroverzicht haalt een eerdere vaststelling niet weg** (lid 4): stond op dag `d` een saldo vast waar de post in zit, dan is die post ook op elke latere dag niet meer als verjaard of vervallen weg te strepen, welke mededelingen er ook bij komen. -/
theorem art6_140_lid4_blijftVast (r : RekeningCourant) (nieuw : List Saldomededeling) (postOp : Dag) (l : Option Dag) (d later : Dag) (hd : d ≤ later) (h : ∃ m ∈ r.mededelingen, m.staatVast r.posten d = true ∧ postOp ≤ m.afgeslotenOp) :
    ({ r with mededelingen := r.mededelingen ++ nieuw } : RekeningCourant).postVerjaardOfVervallen postOp l later = false := by
  obtain ⟨m, hm, hv, hp⟩ := h
  have hv' : m.staatVast r.posten later = true := by
    simp only [Saldomededeling.staatVast, Bool.and_eq_true, decide_eq_true_eq] at hv ⊢
    exact ⟨⟨hv.1.1, Nat.lt_of_lt_of_le hv.1.2 hd⟩, hv.2⟩
  have ha : ((r.mededelingen ++ nieuw).any fun m => m.staatVast r.posten later && decide (postOp ≤ m.afgeslotenOp)) = true := List.any_eq_true.2 ⟨m, List.mem_append_left _ hm, by simp [hv', hp]⟩
  simp [RekeningCourant.postVerjaardOfVervallen, ha]

/-- **Twee jaaroverzichten naast elkaar.** Het eerste (afgesloten op dag 365) staat vast vanaf dag 396, het tweede (dag 730) vanaf dag 761. Op dag 740 geldt dus nog het eerste saldo, en de post van dag 10 blijft beschermd. Protesteert de wederpartij op tijd tegen het tweede, dan blijft dat zo; alleen de post van dag 400 staat dan nog open. -/
theorem art6_140_tweeOverzichten : let posten : List (Dag × Int) := [(10, 500), (400, 200)]
    let r (p : Option Dag) : RekeningCourant := { posten, mededelingen := [{ afgeslotenOp := 365, saldo := 500, opgave := [(10, 500)], redelijkeTijdTot := 395 },
      { afgeslotenOp := 730, saldo := 700, opgave := [(400, 200)], eerderMeegedeeld := [(10, 500)], redelijkeTijdTot := 760, protestOp := p }] }
    (r none).vastgesteld 740 = some 500 ∧ (r none).vastgesteld 761 = some 700 ∧ (r (some 750)).vastgesteld 800 = some 500 ∧ (r none).postVerjaardOfVervallen 10 (some 300) 740 = false ∧ (r (some 750)).postVerjaardOfVervallen 10 (some 300) 800 = false ∧
    (r (some 750)).postVerjaardOfVervallen 400 (some 600) 800 = true ∧ (r none).postVerjaardOfVervallen 400 (some 600) 740 = true ∧ (r none).postVerjaardOfVervallen 400 (some 600) 800 = false := by decide

/-- **Een saldo zonder opgave van de nieuwe posten zet niets vast** (lid 2 en 3). Wat de wederpartij al uit een vorige opgave kende, hoeft er niet nog eens bij, en een post van na de afsluiting ook niet. Van twee gelijke posten is één keer noemen te weinig. -/
theorem art6_140_lid2_opgave : let vast (posten opgave eerder : List (Dag × Int)) := (RekeningCourant.mk posten [{ afgeslotenOp := 365, saldo := 300, opgave := opgave, eerderMeegedeeld := eerder, redelijkeTijdTot := 395 }]).vastgesteld 396
    vast [(10, 500), (365, -200)] [(10, 500)] [] = none ∧ vast [(10, 500), (365, -200)] [(365, -200)] [(10, 500)] = some 300 ∧ vast [(10, 500), (366, -200)] [(10, 500)] [] = some 300 ∧
    vast [(10, 150), (10, 150)] [(10, 150)] [] = none ∧ vast [(10, 150), (10, 150)] [(10, 150), (10, 150)] [] = some 300 := by decide

/-- **Een oude post is niet meer als verjaard of vervallen weg te strepen zodra het saldo vaststaat**, daarvoor nog wel (lid 4). De termijn van deze post liep af op dag 300; de tijd om te protesteren op dag 395. Voor een post van na de afsluiting op dag 365 verandert er niets. -/
theorem art6_140_lid4_posten : let r : RekeningCourant := { posten := [(10, 500), (365, -200)], mededelingen := [{ afgeslotenOp := 365, saldo := 300, opgave := [(10, 500), (365, -200)], redelijkeTijdTot := 395 }] }
    r.postVerjaardOfVervallen 10 (some 300) 300 = false ∧ r.postVerjaardOfVervallen 10 (some 300) 301 = true ∧ r.postVerjaardOfVervallen 10 (some 300) 395 = true ∧ r.postVerjaardOfVervallen 10 (some 300) 396 = false ∧
    r.postVerjaardOfVervallen 365 (some 300) 396 = false ∧ r.postVerjaardOfVervallen 366 (some 380) 396 = true := by decide

/-- **In de rekening-courant is geen verklaring nodig.** Een bijschrijving verlaagt de schuld meteen; bij gewone verrekening (art. 6:127) verandert er zonder verklaring niets. -/
theorem art6_140_vanzelf (t : Tegenvordering) : let r : RekeningCourant := { posten := [(1, -500), (3, 200)] }
    r.saldoOp 2 = -500 ∧ r.saldoOp 3 = -300 ∧ art6_127_lid1_rest t false 500 200 = (500, 200) := by
  refine ⟨by decide, by decide, by simp [art6_127_lid1_rest]⟩

/-- **De vijf jaar beginnen pas als de rekening is beëindigd en het saldo opeisbaar is**, hoe oud de posten ook zijn. Is dat op 1 maart 2020 zo, dan is 2 maart 2025 de laatste dag; met de woorden van art. 3:307 was dat 1 maart 2025. Is een van beide pas op 1 juni zover, dan 2 juni 2025. -/
theorem art6_140_lid4_verjaring : let maart := Datum.nr ⟨2020, 3, 1⟩
    let juni := Datum.nr ⟨2020, 6, 1⟩
    art6_140_lid4_laatsteDag maart maart = Datum.nr ⟨2025, 3, 2⟩ ∧ ({ feit := maart, jaren := 5 } : Verjaringstermijn).laatsteDag = Datum.nr ⟨2025, 3, 1⟩ ∧
    art6_140_lid4_laatsteDag maart juni = Datum.nr ⟨2025, 6, 2⟩ ∧ art6_140_lid4_laatsteDag juni maart = Datum.nr ⟨2025, 6, 2⟩ := by decide +kernel

/-- **Na een afsluiting op oudejaarsdag is de volgende een jaar later aan de beurt**, niet eerder (lid 2). -/
theorem art6_140_lid2_jaarlijks : art6_140_lid2_afsluiten (Datum.nr ⟨2025, 12, 31⟩) (Datum.nr ⟨2026, 12, 30⟩) = false ∧ art6_140_lid2_afsluiten (Datum.nr ⟨2025, 12, 31⟩) (Datum.nr ⟨2026, 12, 31⟩) = true := by decide +kernel

/-- **Een bank kan afspreken dat zwijgen niet genoeg is** (lid 5): dan geldt een saldo zonder uitdrukkelijk akkoord niet als vastgesteld. -/
theorem art6_140_lid5_afspraak (r : RekeningCourant) (d : Dag) : art6_140_lid5_geldt (r.vastgesteld d) (some none) = none ∧ art6_140_lid5_geldt (r.vastgesteld d) none = r.vastgesteld d := ⟨rfl, rfl⟩

/-- **Een half afgewerkt papier verrekent niets.** De verklaring moet op het papier staan én het papier moet worden afgegeven; wie het mag houden, richt daarnaast een brief tot de wederpartij (art. 6:128). -/
theorem art6_128_vormen : ({ opPapier := true, papierAfgegeven := true } : Papierverrekening).werkt .aanOrder = true ∧ ({ opPapier := true } : Papierverrekening).werkt .aanOrder = false ∧ ({ papierAfgegeven := true } : Papierverrekening).werkt .aanOrder = false ∧
    ({ opPapier := true, magHouden := true } : Papierverrekening).werkt .aanOrder = false ∧ ({ schriftelijkGericht := true, magHouden := true } : Papierverrekening).werkt .aanOrder = false ∧ ({ opPapier := true, schriftelijkGericht := true } : Papierverrekening).werkt .aanOrder = false ∧
    ({ opPapier := true, schriftelijkGericht := true, magHouden := true } : Papierverrekening).werkt .aanOrder = true := by decide

/-- **Een brief alleen is genoeg als niemand bewijs vraagt, of als vaststaat dat het papier waardeloos is** (art. 6:128 lid 3). -/
theorem art6_128_lid3_brief : ({ schriftelijkGericht := true, wederpartijVerlangt := false } : Papierverrekening).werkt .aanToonder = true ∧ ({ schriftelijkGericht := true, vernietigdOfWaardeloosAangetoond := true } : Papierverrekening).werkt .aanToonder = true := by decide

/-- **Een pandrecht telt voor de schuldenaar vanaf de mededeling.** Wat daarvoor opeisbaar werd, of uit dezelfde verhouding komt, blijft verrekenbaar; wat op de dag zelf opkomt niet (art. 6:130 lid 2). -/
theorem art6_130_lid2_pand (m : Dag) : (OudeTegenvordering.mk false (some m)).nogTeVerrekenen (.beperktRecht (some m)) = false ∧ (OudeTegenvordering.mk false (some m)).nogTeVerrekenen (.beperktRecht (some (m + 1))) = true ∧
    (OudeTegenvordering.mk true none).nogTeVerrekenen (.beperktRecht (some m)) = true ∧ (OudeTegenvordering.mk false none).nogTeVerrekenen (.beperktRecht none) = true := by simp [OudeTegenvordering.nogTeVerrekenen]

end Wetgeving.BurgerlijkWetboek
