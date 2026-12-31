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
  /-- Lid 2: een beperkt recht dat op dag `op` is meegedeeld; `none` zolang dat niet is gebeurd. -/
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

/-- **Bij een cessie telt de dag waarop de vordering overging** (art. 3:94), en die ligt bij een stille cessie voor de mededeling. Een tegenvordering die in de tussentijd opkwam, valt volgens de tekst buiten lid 1. -/
theorem art6_130_stilleCessie (akte mededeling t : Dag) (h1 : akte ≤ t) (_h2 : t < mededeling) :
    let c : Cessie := { akteOp := akte, vorm := .stilAuthentiek, mededelingen := [some { op := mededeling }] }
    c.overgegaanOp.map (fun d => (OudeTegenvordering.mk false (some t)).nogTeVerrekenen (.overgang d)) = some false := by
  simp [Cessie.overgegaanOp, GecedeerdeVordering.stilMogelijk, GecedeerdeVordering.overVanaf, OudeTegenvordering.nogTeVerrekenen]; exact h1

/-- Hoe het met het afdwingen van de vordering staat waarmee iemand wil verrekenen (art. 6:127 lid 2 en 6:131). -/
@[artikel "6:131" 1, artikel "6:131" 2]
structure Vorderingsstand where
  /-- Afgezien van verjaring en uitstel kan betaling worden afgedwongen. -/
  afdwingbaar : Bool := true
  /-- De dag waarop de bevoegdheid tot verrekening ontstond. -/
  bevoegdSinds : Dag
  /-- De laatste dag voordat de rechtsvordering verjaarde. -/
  verjaartNa : Option Dag := none
  /-- De schuldeiser verleende uitstel; `bijWijzeVanGunst`: alleen als gunst. -/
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

/-- Wat de wederpartij tegen een verrekeningsverklaring inbrengt. -/
@[artikel "6:132", artikel "6:133", artikel "6:137" 2, artikel "6:138" 2]
inductive Verrekeningsverweer where
  /-- Art. 6:132: zij had grond om nakoming van haar verbintenis te weigeren, zoals opschorting of verjaring. -/
  | weigeringsgrond (aanwezig : Bool)
  /-- Art. 6:133: zij verrekent zelf, met haar eigen bevoegdheid. De twee dagen: tot wanneer de eerste en de eigen verrekening terugwerken. -/
  | eigenVerrekening (eigenBevoegd : Bool) (eersteTot eigenTot : Dag)
  /-- Art. 6:137 lid 2: hoofdsom, kosten en rente zijn anders toegerekend dan art. 6:44 lid 1 voorschrijft. -/
  | andereToerekening (wijktAf : Bool)
  /-- Art. 6:138 lid 2: de plaatsen van voldoening verschillen en zij heeft een gerechtvaardigd belang bij nakoming. -/
  | anderePlaats (verschilt gerechtvaardigdBelang : Bool)
  deriving DecidableEq, Repr

/-- Ontneemt het verweer de verklaring haar werking? Het moet steeds onverwijld gebeuren; bij art. 6:132 vanaf het moment dat de wederpartij dit beroep kon doen. -/
@[artikel "6:132", artikel "6:133", artikel "6:137" 2, artikel "6:138" 2]
def Verrekeningsverweer.slaagt (v : Verrekeningsverweer) (onverwijld : Bool) : Bool := onverwijld && match v with
  | .weigeringsgrond a => a
  | .eigenVerrekening b eerste eigen => b && decide (eigen < eerste)
  | .andereToerekening w => w
  | .anderePlaats v b => v && b

/-- **Alleen wie verder terug kan, wint de wedloop om te verrekenen**; bij gelijke stand blijft de eerste verklaring staan. Te lang wachten kost elk verweer. -/
theorem art6_133_verderTerug (a b : Dag) (h : (Verrekeningsverweer.eigenVerrekening true a b).slaagt true = true) :
    (Verrekeningsverweer.eigenVerrekening true b a).slaagt true = false ∧ (Verrekeningsverweer.eigenVerrekening true a a).slaagt true = false ∧ ∀ v : Verrekeningsverweer, v.slaagt false = false := by
  simp only [Verrekeningsverweer.slaagt, Bool.true_and, decide_eq_true_eq] at h
  refine ⟨?_, ?_, fun v => by simp [Verrekeningsverweer.slaagt]⟩
  · simp [Verrekeningsverweer.slaagt]; exact Nat.le_of_lt h
  · simp [Verrekeningsverweer.slaagt]

/-! ## Het hele resultaat -/

/-- Een verrekeningsverklaring met alles wat haar werking bepaalt. -/
@[artikel "6:127" 1, artikel "6:128", artikel "6:132", artikel "6:135"]
structure Verrekeningsverklaring where
  tegen : Tegenvordering
  vorm : Vorderingsvorm := .opNaam
  papier : Papierverrekening := {}
  /-- Art. 6:135 onder a. -/
  beslagvrij : Nat := 0
  /-- Art. 6:135 onder b. -/
  opzettelijkeSchade : Bool := false
  /-- Het verweer van de wederpartij, en of het onverwijld is gevoerd. -/
  verweer : Option (Verrekeningsverweer × Bool) := none
  deriving DecidableEq, Repr

/-- Wat er van de schuld en van de vordering overblijft. Alleen over het deel dat niet is uitgesloten, kan worden verrekend. -/
@[artikel "6:127" 1, artikel "6:128" 1, artikel "6:132", artikel "6:135"]
def Verrekeningsverklaring.rest (v : Verrekeningsverklaring) (schuld vordering : Nat) : Nat × Nat :=
  let buiten := art6_135_uitgesloten schuld v.beslagvrij v.opzettelijkeSchade
  let r := art6_127_lid1_rest v.tegen (v.papier.werkt v.vorm && !v.verweer.any fun (w, o) => w.slaagt o) (schuld - buiten) vordering
  (buiten + r.1, r.2)

/-- **De beslagvrije voet blijft ook bij verrekening heel.** Wie € 1.500 loon moet betalen en € 1.000 tegoed heeft, moet bij een beslagvrij deel van € 1.200 toch € 1.200 betalen en houdt € 700 tegoed. -/
theorem art6_135_a_beslagvrij : let t : Tegenvordering := ⟨true, true, true, true, false⟩
    ({ tegen := t, beslagvrij := 120000 } : Verrekeningsverklaring).rest 150000 100000 = (120000, 70000) ∧ ({ tegen := t } : Verrekeningsverklaring).rest 150000 100000 = (50000, 0) := by decide

/-- **Wie opzettelijk schade deed, kan die niet wegstrepen tegen wat hij nog krijgt.** -/
theorem art6_135_b_opzet (t : Tegenvordering) (s v : Nat) : ({ tegen := t, opzettelijkeSchade := true } : Verrekeningsverklaring).rest s v = (s, v) := by
  simp [Verrekeningsverklaring.rest, art6_135_uitgesloten, art6_127_lid1_rest]

/-- Een geslaagd verweer laat beide verbintenissen heel. -/
theorem Verrekeningsverklaring.rest_verweer (v : Verrekeningsverklaring) (w : Verrekeningsverweer) (s t : Nat) (h : w.slaagt true = true) : ({ v with verweer := some (w, true) } : Verrekeningsverklaring).rest s t = (s, t) := by
  have hb : art6_135_uitgesloten s v.beslagvrij v.opzettelijkeSchade ≤ s := by
    unfold art6_135_uitgesloten; split
    · exact Nat.le_refl s
    · exact Nat.min_le_left _ _
  simp [Verrekeningsverklaring.rest, h, art6_127_lid1_rest, Nat.add_sub_cancel' hb]

/-! ## Koers, volgorde en plaats (art. 6:129 lid 3, 6:137 lid 1 en 6:138 lid 1) -/

/-- Art. 6:129 lid 3: de koers is die van een wederzijdse betaling op de dag van de verrekening, ook al werkt zij verder terug. -/
@[artikel "6:129" 3]
def art6_129_lid3_waarde (k : Koersbron) (bedrag : Nat) (dagVerrekening : Dag) : Nat := k.omgerekend bedrag dagVerrekening

/-- **De verrekening werkt terug, de koers niet.** -/
theorem art6_129_lid3_koersNietTerug (sinds verklaard : Dag) (h : sinds < verklaard) : let k : Koersbron := { verschaffing := fun d => if d < verklaard then 12000 else 10000 }
    art6_129_lid3_waarde k 100000 verklaard = 100000 ∧ k.omgerekend 100000 (art6_129_werktTerugTot sinds none) = 120000 := by
  simp [art6_129_lid3_waarde, Koersbron.omgerekend, Koersbron.koers, art6_129_werktTerugTot, h]

/-- Art. 6:137 lid 1: zegt de verklaring niet welke verbintenissen zijn bedoeld, dan geldt de volgorde van art. 6:43 lid 2 en, binnen een verbintenis, die van art. 6:44 lid 1. Uitkomst: per schuld het verrekende bedrag, en wat overblijft. -/
@[artikel "6:137" 1]
def art6_137_toerekenen (bedrag : Nat) (schulden : List SchuldVoorToerekening) (aangegeven : Option Nat) : List (Nat × Nat) × Nat := art6_43_toerekenen bedrag schulden aangegeven

/-- **Zwijgt de verklaring, dan gaat de drukkendste opeisbare schuld eerst**, en daarbinnen eerst de kosten, dan de rente. -/
theorem art6_137_drukkendste : let a : SchuldVoorToerekening := ⟨1, 500, true, 1, 1⟩
    let b : SchuldVoorToerekening := ⟨2, 500, true, 2, 9⟩
    art6_137_toerekenen 600 [a, b] none = ([(2, 500), (1, 100)], 0) ∧ art6_137_toerekenen 600 [a, b] (some 1) = ([(1, 500)], 100) ∧ art6_44_rest 100 50 200 1000 = (0, 150, 1000) := by decide +kernel

/-- Art. 6:138 lid 1: een verschil in de plaats van voldoening sluit verrekening niet uit, maar wie verrekent, vergoedt de schade doordat niet over en weer op de juiste plaats wordt voldaan. -/
@[artikel "6:138" 1]
def art6_138_lid1_vergoeding (plaatsVerschilt : Bool) (schadeDaardoor : Nat) : Nat := if plaatsVerschilt then schadeDaardoor else 0

/-- **De wederpartij kiest: de schade vergoed krijgen, of, met een goede reden, de verrekening tegenhouden.** -/
theorem art6_138_keuze (s : Nat) (g : Bool) : art6_138_lid1_vergoeding true s = s ∧ art6_138_lid1_vergoeding false s = 0 ∧ (Verrekeningsverweer.anderePlaats true g).slaagt true = g ∧ (Verrekeningsverweer.anderePlaats false g).slaagt true = false := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Verrekening en andere middelen (art. 6:134, 6:136, 6:139 en 6:141) -/

/-- Art. 6:134: een ontbinding wegens niet-nakoming houdt geen stand als de tot verrekening bevoegde schuldenaar uit de wederkerige overeenkomst onverwijld verrekent. -/
@[artikel "6:134"]
def art6_134_ontbonden (magOntbinden : Bool) (t : Tegenvordering) (onverwijldVerrekend : Bool) : Bool := magOntbinden && !(t.magVerrekenen && onverwijldVerrekend)

/-- **Wie nog geld tegoed heeft, kan een ontbinding wegens zijn betalingsachterstand terugdraaien door meteen te verrekenen.** Zonder verzuim was ontbinden al niet mogelijk (art. 6:265). -/
theorem art6_134_huurder (t : Tekortkoming) (d : Dag) (v : Tegenvordering) (h : v.magVerrekenen = true) : art6_134_ontbonden (t.magOntbinden d true) v true = false ∧
    art6_134_ontbonden (t.magOntbinden d true) v false = t.magOntbinden d true := by simp [art6_134_ontbonden, h]

/-- Art. 6:136: de rechter kan de vordering toewijzen ondanks een beroep op verrekening dat niet eenvoudig is vast te stellen. `overigensToewijsbaar`: de vordering is verder toewijsbaar. -/
@[artikel "6:136"]
def art6_136_magPasseren (overigensToewijsbaar verweerEenvoudigVastTeStellen : Bool) : Bool := overigensToewijsbaar && !verweerEenvoudigVastTeStellen

/-- **Een ingewikkelde tegenvordering houdt een heldere rekening niet tegen.** De tegenvordering zelf vervalt daardoor niet: over de verrekening is dan niet beslist. -/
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

/-- Een rekening waarin partijen hun geldvorderingen en -schulden opnemen. Een post is positief als de houder iets te vorderen krijgt. -/
@[artikel "6:140" 1, artikel "6:140" 2, artikel "6:140" 3]
structure RekeningCourant where
  /-- De posten in de volgorde waarin partijen tot verrekening bevoegd werden. -/
  posten : List (Dag × Int)
  /-- Lid 2 en 3: het saldo dat bij de jaarlijkse afsluiting is meegedeeld, met opgave van de nieuwe posten. -/
  meegedeeld : Option Int := none
  /-- Lid 3: de wederpartij protesteerde binnen redelijke tijd. -/
  tijdigGeprotesteerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:140 lid 1: "op ieder tijdstip" is alleen het saldo verschuldigd. -/
@[artikel "6:140" 1]
def RekeningCourant.saldoOp (r : RekeningCourant) (d : Dag) : Int := ((r.posten.filter (·.1 ≤ d)).map (·.2)).sum

/-- Art. 6:140 lid 2: is op dag `d` een nieuwe afsluiting met mededeling nodig? De partij die de rekening bijhoudt, sluit haar jaarlijks af. -/
@[artikel "6:140" 2]
def art6_140_lid2_afsluiten (vorigeAfsluiting d : Dag) : Bool := decide (jarenLater vorigeAfsluiting 1 ≤ d)

/-- Art. 6:140 lid 3: het saldo dat als vastgesteld geldt. -/
@[artikel "6:140" 3]
def RekeningCourant.vastgesteld (r : RekeningCourant) : Option Int := if r.tijdigGeprotesteerd then none else r.meegedeeld

/-- Art. 6:140 lid 4: kan na dag `d` nog een beroep worden gedaan op verjaring van een afzonderlijke post? Na de vaststelling niet meer. -/
@[artikel "6:140" 4]
def RekeningCourant.postVerjaard (r : RekeningCourant) (postVerjaartNa : Option Dag) (d : Dag) : Bool := r.vastgesteld.isNone && isVerjaard postVerjaartNa d

/-- Art. 6:140 lid 4: de laatste dag van de vordering tot betaling van het saldo: vijf jaar na de dag waarop de rekening is geëindigd en het saldo opeisbaar is. -/
@[artikel "6:140" 4]
def art6_140_lid4_laatsteDag (geeindigd opeisbaar : Dag) : Dag := ({ feit := max geeindigd opeisbaar, jaren := 5 } : Verjaringstermijn).laatsteDag

/-- Art. 6:140 lid 5: de rechtsverhouding tussen partijen kan iets anders meebrengen dan lid 1–4. -/
@[artikel "6:140" 5]
def art6_140_lid5_geldt {α : Type} (volgensDeWet : α) (volgensRechtsverhouding : Option α) : α := volgensRechtsverhouding.getD volgensDeWet

/-- **Zwijgen over het jaaroverzicht heeft gevolgen.** Zonder protest staat het saldo vast, ook als het niet klopt met de posten, en verjaring van een oude post helpt dan niet meer. -/
theorem art6_140_zwijgen (posten : List (Dag × Int)) (s : Int) (v : Option Dag) (d : Dag) : let r : RekeningCourant := { posten, meegedeeld := some s }
    r.vastgesteld = some s ∧ r.postVerjaard v d = false ∧ ({ r with tijdigGeprotesteerd := true } : RekeningCourant).vastgesteld = none ∧ ({ r with tijdigGeprotesteerd := true } : RekeningCourant).postVerjaard v d = isVerjaard v d := by
  simp [RekeningCourant.vastgesteld, RekeningCourant.postVerjaard]

/-- **In de rekening-courant is geen verklaring nodig.** Een bijschrijving verlaagt de schuld meteen; bij gewone verrekening (art. 6:127) verandert er zonder verklaring niets. -/
theorem art6_140_vanzelf (t : Tegenvordering) : let r : RekeningCourant := { posten := [(1, -500), (3, 200)] }
    r.saldoOp 2 = -500 ∧ r.saldoOp 3 = -300 ∧ art6_127_lid1_rest t false 500 200 = (500, 200) := by
  refine ⟨by decide, by decide, by simp [art6_127_lid1_rest]⟩

/-- **De vijf jaar beginnen pas als de rekening is beëindigd**, hoe oud de posten ook zijn; is het saldo dan nog niet opeisbaar, dan nog later. -/
theorem art6_140_lid4_verjaring (e o : Dag) (h : e ≤ o) : art6_140_lid4_laatsteDag e o = termijnEinde o 5 ∧ art6_140_lid4_laatsteDag o e = termijnEinde o 5 ∧
    art6_140_lid2_afsluiten (Datum.nr ⟨2025, 12, 31⟩) (Datum.nr ⟨2026, 12, 30⟩) = false ∧ art6_140_lid2_afsluiten (Datum.nr ⟨2025, 12, 31⟩) (Datum.nr ⟨2026, 12, 31⟩) = true := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · simp [art6_140_lid4_laatsteDag, Verjaringstermijn.laatsteDag, Nat.max_eq_right h]
  · simp [art6_140_lid4_laatsteDag, Verjaringstermijn.laatsteDag, Nat.max_eq_left h]

/-- **Een bank kan afspreken dat zwijgen niet genoeg is** (lid 5): dan geldt een saldo zonder uitdrukkelijk akkoord niet als vastgesteld. -/
theorem art6_140_lid5_afspraak (r : RekeningCourant) : art6_140_lid5_geldt r.vastgesteld (some none) = none ∧ art6_140_lid5_geldt r.vastgesteld none = r.vastgesteld := ⟨rfl, rfl⟩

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
