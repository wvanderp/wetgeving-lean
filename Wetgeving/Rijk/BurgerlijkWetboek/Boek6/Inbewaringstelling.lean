import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 6: aanwijzing, bewaring en derden bij schuldeisersverzuim

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:65: de schuldenaar die een passende soortzaak heeft aangewezen en dat heeft
meegedeeld, hoeft tijdens het verzuim alleen die zaak af te leveren. Hij mag nog steeds
een andere zaak afleveren die ook aan de verbintenis beantwoordt. De uitkomst geeft
achtereenvolgens de plicht om een andere passende zaak af te leveren en de bevoegdheid daartoe. -/
@[artikel "6:65"]
def Schuldeisersverzuim.andereSoortzaak (s : Schuldeisersverzuim) (d : Dag)
    (passendeZaakAangewezen verwittigd andereZaakPast : Bool) : Bool × Bool :=
  (andereZaakPast && !(passendeZaakAangewezen && verwittigd && s.op d), andereZaakPast)

/-- De aanwijzing beperkt de afleveringsplicht pas na kennisgeving en laat de
bevoegdheid tot aflevering van een andere passende zaak intact. -/
theorem art6_65_aanwijzing (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) :
    s.andereSoortzaak d true true true = (false, true) ∧
    s.andereSoortzaak d true false true = (true, true) ∧
    s.andereSoortzaak d true true false = (false, false) := by
  simp [Schuldeisersverzuim.andereSoortzaak, h]

/-- Art. 6:66 en 6:67: geld in wettelijke consignatie, of een zaak bij een bewaarder die
ter plaatse van aflevering beroepsmatig zulke zaken bewaart. -/
@[artikel "6:66", artikel "6:67"]
inductive Bewaarwijze where
  | geldsom (wettelijkGeconsigneerd : Bool)
  | zaak (beroepsbewaarderVoorDezeSoort terPlaatseVanAflevering : Bool)

/-- Art. 6:67: de gevolgde wijze van bewaring moet passen bij de prestatie. -/
@[artikel "6:67"]
def Bewaarwijze.geldig : Bewaarwijze → Bool
  | .geldsom geconsigneerd => geconsigneerd
  | .zaak beroepsbewaarder terPlaatse => beroepsbewaarder && terPlaatse

/-- Art. 6:66 en 6:67: tijdens schuldeisersverzuim mag de schuldenaar de zaak of
geldsom ten behoeve van de schuldeiser op de voorgeschreven wijze in bewaring stellen. -/
@[artikel "6:66", artikel "6:67"]
def Bewaarwijze.magInBewaring (b : Bewaarwijze) (s : Schuldeisersverzuim) (d : Dag) : Bool :=
  s.op d && b.geldig

/-- Een inbewaringstelling: hoe, vanaf welke dag, en hoe zij eindigde. -/
@[artikel "6:66", artikel "6:69" 1, artikel "6:69" 2]
structure Bewaring where
  wijze : Bewaarwijze
  op : Dag
  /-- Art. 6:69 lid 1: de dag waarop de schuldeiser het in bewaring gestelde aanvaardde. -/
  aanvaard : Option Dag := none
  /-- Art. 6:69 lid 2: de dag waarop de bewaargever het terugnam. -/
  teruggenomen : Option Dag := none

/-- Is het verschuldigde op dag `d` bevoegd in bewaring? De schuldeiser moet in verzuim zijn geweest toen het in bewaring werd gegeven (art. 6:66), en het is nog niet aanvaard of teruggenomen. -/
@[artikel "6:66", artikel "6:69" 1, artikel "6:69" 2]
def Bewaring.duurt (b : Bewaring) (s : Schuldeisersverzuim) (d : Dag) : Bool :=
  b.wijze.magInBewaring s b.op && decide (b.op ≤ d) && b.aanvaard.all (d < ·) && b.teruggenomen.all (d < ·)

/-- Art. 6:68: "Gedurende de bewaring" loopt over een geldsom geen rente ten laste van de schuldenaar. Alleen een bevoegde bewaring telt, dus bij verzuim van de schuldeiser (art. 6:66). De rente loopt tot de dag van de bewaring;
`tot` telt zelf niet mee. Neemt de bewaargever het geld terug, dan loopt er vanaf die dag weer rente, als die overigens verschuldigd is; leeskeuze: als een nieuw tijdvak, zonder rente op de eerdere rente. Na aanvaarding is het geld voldaan. -/
@[artikel "6:68"]
def Bewaring.rente (b : Bewaring) (s : Schuldeisersverzuim) (voet : Dag → Nat) (hoofdsom : Nat) (van tot : Dag) : Nat :=
  match b.wijze with
  | .geldsom _ =>
    if b.wijze.magInBewaring s b.op && decide (b.op < tot) then
      (if b.op ≤ van then 0 else art6_119_rente voet hoofdsom van b.op) + ((b.teruggenomen.filter (· < tot)).elim 0 fun terug => art6_119_rente voet hoofdsom (max van terug) tot)
    else art6_119_rente voet hoofdsom van tot
  | .zaak .. => art6_119_rente voet hoofdsom van tot

/-- **Consigneren stopt de rente vanaf die dag, maar alleen als de schuldeiser in verzuim is en de wettelijke weg is gevolgd.** Wie geld stort terwijl de schuldeiser niets fout deed, betaalt gewoon rente door. Bij een zaak zegt art. 6:68 niets. -/
theorem art6_68_consignatie (v : Dag → Nat) (h : Nat) (s : Schuldeisersverzuim) (op van tot : Dag) (hs : s.op op = true) (ht : op < tot) :
    (op ≤ van → ({ wijze := .geldsom true, op := op } : Bewaring).rente s v h van tot = 0) ∧
    (van < op → ({ wijze := .geldsom true, op := op } : Bewaring).rente s v h van tot = art6_119_rente v h van op) ∧
    ({ wijze := .geldsom false, op := op } : Bewaring).rente s v h van tot = art6_119_rente v h van tot ∧
    ({ wijze := .zaak true true, op := op } : Bewaring).rente s v h van tot = art6_119_rente v h van tot ∧
    (∀ s' : Schuldeisersverzuim, s'.op op = false → ({ wijze := .geldsom true, op := op } : Bewaring).rente s' v h van tot = art6_119_rente v h van tot) := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, ?_, rfl, fun s' h' => ?_⟩
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, Bewaarwijze.geldig, hs, ht, h1]
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, Bewaarwijze.geldig, hs, ht, Nat.not_le.mpr h1]
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, Bewaarwijze.geldig]
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, h']

/-- **Wie het gestorte geld terugneemt, betaalt vanaf die dag weer rente** (art. 6:68, "gedurende de bewaring"). Nam hij het pas op of na `tot` terug, of aanvaardde de schuldeiser het, dan niet. -/
theorem art6_68_teruggenomen (v : Dag → Nat) (h : Nat) (s : Schuldeisersverzuim) (op terug tot : Dag) (hs : s.op op = true) (ho : op < tot) (ht : op ≤ terug) :
    let kas (t a : Option Dag) : Bewaring := { wijze := .geldsom true, op := op, teruggenomen := t, aanvaard := a }
    (terug < tot → (kas (some terug) none).rente s v h op tot = art6_119_rente v h terug tot) ∧ (tot ≤ terug → (kas (some terug) none).rente s v h op tot = 0) ∧ (kas none (some terug)).rente s v h op tot = 0 := by
  refine ⟨fun h1 => ?_, fun h1 => ?_, ?_⟩
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, Bewaarwijze.geldig, hs, ho, h1, Option.filter, Nat.max_eq_right ht]
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, Bewaarwijze.geldig, hs, ho, Nat.not_lt.mpr h1, Option.filter]
  · simp [Bewaring.rente, Bewaarwijze.magInBewaring, Bewaarwijze.geldig, hs, ho]

/-- Over een tijdvak dat eindigt voordat het geld in bewaring ging, verandert art. 6:68 niets. -/
theorem art6_68_ervoor (b : Bewaring) (s : Schuldeisersverzuim) (v : Dag → Nat) (h : Nat) (van tot : Dag) (ht : tot ≤ b.op) :
    b.rente s v h van tot = art6_119_rente v h van tot := by
  unfold Bewaring.rente
  split
  · simp [Nat.not_lt.mpr ht]
  · rfl

/-- Art. 6:69 lid 2: mag de bewaargever het op dag `d` terugnemen? Zolang de bewaring duurt, dus tot de schuldeiser het heeft aanvaard. -/
@[artikel "6:69" 2]
def Bewaring.magTerugnemen (b : Bewaring) (s : Schuldeisersverzuim) (d : Dag) : Bool := b.duurt s d

/-- Art. 6:69 lid 1: de dag waarop de schuldeiser zijn verzuim zuivert. Gedurende de bewaring kan dat "slechts" door het in bewaring gestelde te aanvaarden. `medewerking`: de dag vanaf wanneer hij het beletsel op een andere manier opheft en opgeheven houdt.
Is er op die dag een bevoegde bewaring, dan helpt dat pas vanaf de dag waarop de bewaargever het terugneemt. -/
@[artikel "6:69" 1]
def Bewaring.gezuiverdOp (b : Bewaring) (s : Schuldeisersverzuim) (medewerking : Option Dag) : Option Dag :=
  eerste b.aanvaard (medewerking.bind fun m => if b.duurt s m then b.teruggenomen else some m)

/-- Het schuldeisersverzuim na zuivering: de laatste dag is de dag ervoor. -/
@[artikel "6:69" 1]
def Schuldeisersverzuim.naZuivering (s : Schuldeisersverzuim) (op : Option Dag) : Schuldeisersverzuim :=
  { s with totEnMet := eerste s.totEnMet (op.map (· - 1)) }

/-- **Ligt het geld in de consignatiekas, dan is "stuur het toch maar op" niet genoeg**: het verzuim van de schuldeiser eindigt pas als hij het gestorte geld aanvaardt. Zonder bevoegde bewaring, ervoor, of nadat de schuldenaar het
terugnam, kan hij zijn verzuim wel op een andere manier zuiveren. Terugnemen kan vanaf de dag van bewaring tot de dag van aanvaarding, en maar één keer. -/
theorem art6_69_alleenAanvaarden :
    let s : Schuldeisersverzuim := { grond := .verhindering true true, van := 1 }
    let kas : Bewaring := { wijze := .geldsom true, op := 5 }
    let na (b : Bewaring) (m : Option Dag) (d : Dag) := (s.naZuivering (b.gezuiverdOp s m)).op d
    na kas (some 8) 20 = true ∧ na { kas with aanvaard := some 9 } (some 8) 8 = true ∧ na { kas with aanvaard := some 9 } (some 8) 9 = false ∧
    na { kas with teruggenomen := some 8 } (some 8) 8 = false ∧ [8, 9, 20].map (na { kas with teruggenomen := some 9 } (some 8)) = [true, false, false] ∧ na { kas with teruggenomen := some 9 } none 20 = true ∧ na kas (some 4) 4 = false ∧ na kas (some 5) 5 = true ∧
    na { kas with wijze := .geldsom false } (some 8) 7 = true ∧ na { kas with wijze := .geldsom false } (some 8) 8 = false ∧
    [4, 5, 8, 9].map ({ kas with aanvaard := some 9 }.magTerugnemen s) = [false, true, true, false] ∧ [8, 9].map ({ kas with teruggenomen := some 9 }.magTerugnemen s) = [true, false] ∧ ({ kas with wijze := .geldsom false }.magTerugnemen s 8) = false := by decide

/-- Zuivering verlengt het verzuim van de schuldeiser nooit: een eerder einde blijft staan. -/
theorem art6_69_nietVerlengd (s : Schuldeisersverzuim) (e z : Dag) (h : s.totEnMet = some e) : (s.naZuivering none).totEnMet = some e ∧ (s.naZuivering (some z)).totEnMet = some (min e (z - 1)) := by
  simp [Schuldeisersverzuim.naZuivering, h, eerste]

/-- Art. 6:70: rekening tussen schuldeiser, bewaargever en bewaarder, in centen. Het
eerste bedrag is de terugbetaling aan de bewaargever, het tweede de vordering die
door die betaling op de bewaarder overgaat. -/
@[artikel "6:70"]
def art6_70_afrekening (afgegeven : Bool) (kosten doorSchuldeiser doorBewaargever : Nat) : Bool × Nat × Nat :=
  (decide (kosten ≤ doorSchuldeiser),
    if afgegeven then (doorBewaargever, min doorBewaargever (kosten - doorSchuldeiser)) else (0, 0))

/-- Een te vroege afgifte heft de verplichting tot terugbetaling niet op. Pas na afgifte
en terugbetaling verhaalt de bewaarder het tekort, tot het terugbetaalde bedrag. -/
theorem art6_70_teVroegeAfgifte :
    art6_70_afrekening false 500 350 200 = (false, 0, 0) ∧
    art6_70_afrekening true 500 350 200 = (false, 200, 150) ∧
    art6_70_afrekening true 500 500 200 = (true, 200, 0) := by decide

/-- Art. 6:71: wanneer de rechtsvordering tegen de schuldenaar uiterlijk verjaart.
De vorderingen worden ingevoerd met hun toepasselijke termijnen uit Boek 3. -/
@[artikel "6:71"]
def art6_71_laatsteDag (tegenSchuldenaar uitlevering : Vordering) : Option Dag :=
  eerste tegenSchuldenaar.laatsteDag uitlevering.laatsteDag

/-- Als een vordering tot uitlevering eerder verjaart dan de vordering tot nakoming
uit de overeenkomst, is ook die laatste uiterlijk op de eerste datum verjaard. -/
theorem art6_71_uitlevering (opeisbaar : Dag) (uitlevering : Vordering) (dag : Dag)
    (h : uitlevering.laatsteDag = some dag) (eerder : dag ≤ termijnEinde opeisbaar 5) :
    art6_71_laatsteDag (.nakomingOvereenkomst opeisbaar) uitlevering = some dag := by
  rw [art6_71_laatsteDag, (art3_324_vonnis opeisbaar).1, h]
  simp [eerste, Nat.min_eq_right eerder]

/-- Art. 6:72: de gevolgen van het schuldeisersverzuim werken voor iedere schuldenaar
die hoofdelijk tot deze verbintenis verbonden is. -/
@[artikel "6:72"]
def Schuldeisersverzuim.laatExecutieToeBijHoofdelijkheid (s : Schuldeisersverzuim)
    (d : Dag) (hoofdelijkVerbonden overigensBevoegd : Bool) : Bool :=
  (s.voorMedeschuldenaar hoofdelijkVerbonden).elim overigensBevoegd (·.laatExecutieToe d overigensBevoegd)

/-- Het executiebeletsel uit art. 6:62 kan niet worden omzeild door een andere
hoofdelijk verbonden schuldenaar aan te spreken. -/
theorem art6_72_hoofdelijkeSchuldenaren (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) :
    s.laatExecutieToeBijHoofdelijkheid d true true = s.laatExecutieToe d true ∧
    s.laatExecutieToeBijHoofdelijkheid d true true = false ∧
    s.laatExecutieToeBijHoofdelijkheid d false true = true := by
  simp [Schuldeisersverzuim.laatExecutieToeBijHoofdelijkheid, Schuldeisersverzuim.voorMedeschuldenaar, Schuldeisersverzuim.laatExecutieToe, h]

/-- **Weigert de schuldeiser het aanbod van de één, dan kan ook de ander bevrijding vragen, consigneren en zijn kosten verhalen**, als zij hoofdelijk verbonden zijn (art. 6:72 met 6:60, 6:63 en 6:66). Wie niet hoofdelijk verbonden is, heeft er niets aan.
Voor art. 6:61 en 6:64 staat hetzelfde in `Tekortkoming.art6_72_verzuimEnRisico`. -/
theorem art6_72_bevrijdingEnBewaring (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) (kosten : Nat) :
    (s.voorMedeschuldenaar true).any (·.bevrijd d true true true) = true ∧ (s.voorMedeschuldenaar true).any ((Bewaarwijze.geldsom true).magInBewaring · d) = true ∧
    (s.voorMedeschuldenaar true).map (·.kostenvergoeding kosten 0 0 kosten) = some kosten ∧ s.voorMedeschuldenaar false = none := by
  have hg : s.grond.geldt = true := by simp only [Schuldeisersverzuim.op, Bool.and_eq_true] at h; exact h.1.1
  simp [Schuldeisersverzuim.voorMedeschuldenaar, Schuldeisersverzuim.bevrijd, Bewaarwijze.magInBewaring, Bewaarwijze.geldig, Schuldeisersverzuim.kostenvergoeding, h, hg]

/-- Art. 6:73: de opgesomde gevolgen van schuldeisersverzuim gelden ook voor een derde
die een passende prestatie aanbood en bij voldoening een gerechtvaardigd belang had,
als de schuldeiser diens aanbod weigerde. -/
@[artikel "6:73"]
def art6_73_overeenkomstig (geweigerd beantwoordt gerechtvaardigdBelang : Bool) (artikelnummer : Nat) : Bool :=
  geweigerd && beantwoordt && gerechtvaardigdBelang && ([60, 62, 63, 66, 67, 68, 69, 70] : List Nat).contains artikelnummer

/-- Art. 6:73 met 6:66 en 6:67: de derde kan bij weigering van een passend aanbod
de zaak of geldsom op de voorgeschreven wijze in bewaring stellen. -/
@[artikel "6:73", artikel "6:66", artikel "6:67"]
def Bewaarwijze.derdeMagInBewaring (b : Bewaarwijze) (geweigerd beantwoordt gerechtvaardigdBelang : Bool) : Bool :=
  art6_73_overeenkomstig geweigerd beantwoordt gerechtvaardigdBelang 66 && b.geldig

/-- De geweigerde derde kan consigneren als hij daar belang bij had en het aanbod
voldeed. De speciale verjaringsgrens van art. 6:71 is voor hem niet van toepassing. -/
theorem art6_73_derde :
    (Bewaarwijze.geldsom true).derdeMagInBewaring true true true = true ∧
    (Bewaarwijze.geldsom true).derdeMagInBewaring true false true = false ∧
    (Bewaarwijze.geldsom true).derdeMagInBewaring true true false = false ∧
    (Bewaarwijze.geldsom false).derdeMagInBewaring true true true = false ∧
    art6_73_overeenkomstig true true true 71 = false := by decide

/-- **De derde krijgt precies de gevolgen van art. 6:60, 6:62, 6:63 en 6:66 tot en met 6:70**, en geen andere uit deze afdeling. -/
theorem art6_73_artikelen : ((List.range 16).map (58 + ·)).filter (art6_73_overeenkomstig true true true) = [60, 62, 63, 66, 67, 68, 69, 70] := by decide

/-- Art. 6:73: "van overeenkomstige toepassing". Voor de opgesomde artikelen werkt de weigering op dag `geweigerdOp` ten behoeve van de derde als schuldeisersverzuim vanaf die dag; `none`: het gevraagde artikel geldt niet voor hem.
Zo rekenen de regels van art. 6:60, 6:62, 6:63 en 6:66–6:70 ook voor de derde. Of de weigering de schuldeiser is toe te rekenen (art. 6:58), vraagt art. 6:73 niet. -/
@[artikel "6:73"]
def art6_73_voorDerde (geweigerdOp : Option Dag) (beantwoordt gerechtvaardigdBelang : Bool) (artikelnummer : Nat) : Option Schuldeisersverzuim :=
  geweigerdOp.bind fun d =>
    if art6_73_overeenkomstig true beantwoordt gerechtvaardigdBelang artikelnummer then some { grond := .verhindering true true, van := d } else none

/-- **Wie andermans schuld mag betalen en wordt geweigerd, kan bevrijding vragen, krijgt zijn kosten vergoed en betaalt geen rente over wat hij consigneert; de schuldeiser mag intussen niet executeren** (art. 6:60, 6:62, 6:63, 6:68 en 6:69).
De gevolgen van art. 6:61, 6:64, 6:71 en 6:72 krijgt de derde niet. Zonder weigering, passend aanbod of eigen belang geldt niets. -/
theorem art6_73_gevolgen (v : Dag → Nat) (h : Nat) : let voor := art6_73_voorDerde (some 3) true true; let kas : Bewaring := { wijze := .geldsom true, op := 4 }
    (voor 60).any (·.bevrijd 3 true true true) = true ∧ (voor 60).any (·.bevrijd 2 true true true) = false ∧ (voor 62).any (·.laatExecutieToe 3 true) = false ∧ (voor 62).any (·.laatExecutieToe 2 true) = true ∧
    (voor 63).map (·.kostenvergoeding 200 300 50 600) = some 550 ∧ (voor 68).map (kas.rente · v h 4 9) = some 0 ∧ (voor 69).any (kas.magTerugnemen · 5) = true ∧
    [61, 64, 71, 72].map voor = [none, none, none, none] ∧ art6_73_voorDerde none true true 60 = none ∧ art6_73_voorDerde (some 3) false true 60 = none ∧ art6_73_voorDerde (some 3) true false 60 = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 6:63 met 6:66 en 6:67: alleen een wettige bewaring telt als bewaarpost mee.
Andere verzuimskosten kunnen ook zonder een geldige bewaring voor vergoeding in aanmerking komen. -/
@[artikel "6:63"]
def Bewaarwijze.kostenBijVerzuim (b : Bewaarwijze) (s : Schuldeisersverzuim) (inBewaringOp : Dag)
    (aanbodskosten bewaarkosten overigeDoorVerzuim redelijk : Nat) : Nat :=
  s.kostenvergoeding aanbodskosten (if b.magInBewaring s inBewaringOp then bewaarkosten else 0)
    overigeDoorVerzuim redelijk

/-- Een zaak bij een bewaarder buiten de plaats van aflevering levert geen vergoeding
op als wettelijke bewaring. De kosten van het aanbod blijven meetellen. -/
theorem art6_63_bewaarkosten :
    let s : Schuldeisersverzuim := { grond := .verhindering true true, van := 1 }
    (Bewaarwijze.zaak true false).kostenBijVerzuim s 1 50 100 0 200 = 50 ∧
    (Bewaarwijze.zaak true true).kostenBijVerzuim s 1 50 100 0 200 = 150 := by decide

end Wetgeving.BurgerlijkWetboek
