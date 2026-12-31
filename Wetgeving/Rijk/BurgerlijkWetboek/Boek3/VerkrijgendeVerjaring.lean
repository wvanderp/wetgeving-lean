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
  /-- De dag waarop hij het bezit terugkreeg; `none`: niet. Kocht of erfde hij het terug, geef dat dan als eigen fase. -/
  terugOp : Option Dag := none
  /-- De rechthebbende kreeg het bezit, ook als de ander het opgaf en het goed daardoor weer bij de rechthebbende was, zoals een pad over diens grond. Nee: een ander die geen rechthebbende is, of niemand. -/
  aanRechthebbende : Bool := false
  /-- De dag waarop hij een rechtsvordering tot terugverkrijging instelde. -/
  vorderingIngesteldOp : Option Dag := none
  /-- Hij kreeg het bezit terug uit hoofde van die vordering, en niet doordat de ander het uit zichzelf teruggaf. -/
  terugDoorVordering : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:103 en 3:105 lid 2: onvrijwillig verlies telt niet als het bezit binnen het jaar terug is, of terugkomt door een vordering die binnen het jaar is ingesteld. -/
@[artikel "3:103", artikel "3:105" 2]
def Bezitsonderbreking.teltNiet (o : Bezitsonderbreking) : Bool :=
  o.onvrijwillig && o.terugOp.any fun terug => decide (terug ≤ jarenLater o.verlorenOp 1) || (o.terugDoorVordering && o.vorderingIngesteldOp.any (· ≤ jarenLater o.verlorenOp 1))

/-- **Een eis die wordt afgewezen, redt de verjaring niet, ook al geeft de vinder de fiets later uit zichzelf terug** (art. 3:103). Verloren op 1 maart 2020: terug op 1 maart 2021 is op tijd, een dag later niet, tenzij door een eis die uiterlijk op 1 maart 2021 is ingesteld; staat van een eis geen dag vast, dan helpt hij niet. Wie zijn bezit vrijwillig opgaf of het nooit terugkreeg, is het kwijt. -/
theorem art3_103_terug : let o (terug : Datum) (eis : Option Datum) (erdoor : Bool) : Bezitsonderbreking := { verlorenOp := Datum.nr ⟨2020, 3, 1⟩, terugOp := some terug.nr, vorderingIngesteldOp := eis.map (·.nr), terugDoorVordering := erdoor }
    (o ⟨2021, 3, 1⟩ none false).teltNiet = true ∧ (o ⟨2021, 3, 2⟩ none false).teltNiet = false ∧ (o ⟨2023, 3, 1⟩ (some ⟨2020, 6, 1⟩) false).teltNiet = false ∧ (o ⟨2023, 3, 1⟩ (some ⟨2021, 3, 1⟩) true).teltNiet = true ∧ (o ⟨2023, 3, 1⟩ (some ⟨2021, 3, 2⟩) true).teltNiet = false ∧ (o ⟨2023, 3, 1⟩ none true).teltNiet = false ∧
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

/-- Het bezit van één persoon (art. 3:102). In een reeks fasen eindigt het als de volgende begint (art. 3:117 lid 1); dat verlies hoeft niet bij `onderbrekingen` te staan. -/
@[artikel "3:102" 1, artikel "3:102" 2]
structure Bezitsfase where
  van : Dag
  opvolging : Bezitsopvolging := .zelfGenomen
  /-- Te goeder trouw bij het begin van deze fase, en ook telkens als hij daarin opnieuw begon te bezitten; was dat laatste anders, geef de tijd erna dan als eigen fase. Leeskeuze: art. 3:101 rekent vanaf het begin van het bezit, dus wie pas later te goeder trouw wordt (art. 3:118 lid 2), begint daarmee geen verjaring van art. 3:99. Andere lezing: de termijn loopt dan vanaf die dag. -/
  teGoederTrouw : Bool := true
  /-- Elk verlies van het bezit in deze fase, op volgorde. -/
  onderbrekingen : List Bezitsonderbreking := []
  deriving DecidableEq, Repr

/-- Art. 3:99 lid 2: lid 1 geldt niet voor een beschermd cultuurgoed als het bezit begon na de aanwijzing, of terwijl het deel uitmaakte van de openbare collectie of de inventarislijst. `Erfgoedbescherming.goldBijVerlies` toetst voor art. 3:310b hetzelfde op de dag van het verlies.
Leeskeuze: wordt een verjaring voortgezet (art. 3:102), dan telt het begin van het bezit waarmee zij begon. -/
@[artikel "3:99" 2]
def art3_99_uitgesloten (bescherming : Option Erfgoedbescherming) (bezitBegonnen : Dag) : Bool := bescherming.any (·.goldBijVerlies bezitBegonnen)

/-! ### Wie bezit op welke dag

Elke fase valt uiteen in stukken: elk verlies eindigt er een, elke terugkeer begint er een. Wie alle stukken op volgorde van tijd doorloopt, vindt de perioden van bezit. Daarop rekenen art. 3:99, 3:100 en 3:105. -/

/-- Een aaneengesloten tijd van bezit door één persoon. Een onderbreking die niet telt (art. 3:103), zit er gewoon in. -/
@[artikel "3:102" 1, artikel "3:102" 2, artikel "3:103"]
structure Bezitsperiode where
  van : Dag
  /-- De dag waarop hij het bezit verloor; `none`: niet. -/
  tot : Option Dag := none
  /-- De rechthebbende kreeg het bezit toen. -/
  aanRechthebbende : Bool := false
  opvolging : Bezitsopvolging := .zelfGenomen
  teGoederTrouw : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:105 lid 1: is hij op dag `d` de bezitter? Wie het bezit die dag verliest niet meer, wie het die dag krijgt wel: het gaat om het einde van de dag. -/
@[artikel "3:99" 1, artikel "3:105" 1]
def Bezitsperiode.bezitOp (p : Bezitsperiode) (d : Dag) : Bool := decide (p.van ≤ d) && p.tot.all (d < ·)

/-- Een stuk van iemands bezit, tot het eerstvolgende verlies. -/
@[artikel "3:103", artikel "3:105" 2]
structure Bezitsstuk extends Bezitsperiode where
  /-- Het verlies waarmee dit stuk eindigt, als dat niet telt omdat het bezit op tijd terugkwam. -/
  hersteldVerlies : Option Bezitsonderbreking := none
  /-- Het verlies dat met het begin van dit stuk op tijd is hersteld. -/
  herstelVan : Option Bezitsonderbreking := none

/-- De stukken van één persoon die vanaf `van` bezit. -/
@[artikel "3:103", artikel "3:105" 2]
def stukkenVanaf (teGoederTrouw : Bool) (van : Dag) (opvolging : Bezitsopvolging) (herstelVan : Option Bezitsonderbreking) : List Bezitsonderbreking → List Bezitsstuk
  | [] => [{ van, opvolging, teGoederTrouw, herstelVan }]
  | o :: rest =>
    let hersteld := if o.teltNiet then some o else none
    { van, tot := some o.verlorenOp, aanRechthebbende := o.aanRechthebbende, opvolging, teGoederTrouw, herstelVan, hersteldVerlies := hersteld } ::
      match o.terugOp with
      | none => []
      | some terug => stukkenVanaf teGoederTrouw terug .zelfGenomen hersteld rest

@[artikel "3:102" 1, artikel "3:103"]
def Bezitsfase.stukken (f : Bezitsfase) : List Bezitsstuk := stukkenVanaf f.teGoederTrouw f.van f.opvolging none f.onderbrekingen

/-- Eindigt dit stuk op de dag waarop het begint? -/
@[artikel "3:117" 1]
def Bezitsstuk.vluchtig (p : Bezitsstuk) : Bool := p.tot == some p.van

/-- Zet een stuk op volgorde van begin in een lijst. Beginnen er twee op dezelfde dag, dan gaat een stuk dat die dag ook eindigt voor: wie daarna nog bezit, kreeg het goed later. Eindigen zij die dag geen van beide, dan blijft hun volgorde zoals zij was. -/
@[artikel "3:117" 1]
def Bezitsstuk.voegIn (p : Bezitsstuk) : List Bezitsstuk → List Bezitsstuk
  | [] => [p]
  | q :: rest => if p.van < q.van ∨ p.van = q.van ∧ !q.vluchtig then p :: q :: rest else q :: p.voegIn rest

/-- Wie er na elkaar bezitten: `nu`, en daarna de stukken die later beginnen, op volgorde. Neemt een ander het goed, dan eindigt het bezit (art. 3:117 lid 1). Krijgt `nu` het op tijd terug, dan loopt diens bezit door en telt wat er tussendoor begon niet (art. 3:103 en 3:105 lid 2).
Leeskeuze: verloren twee mensen het goed na elkaar en kregen beiden het op tijd terug, dan heeft wie het eerst bezat het steeds gehad, en bezit de ander pas vanaf diens eigen terugkeer. Andere lezing: art. 3:105 lid 2 merkt ook die ander als bezitter aan over de tijd tussen verlies en terugkeer. -/
@[artikel "3:103", artikel "3:105" 2, artikel "3:117" 1]
def naElkaar (nu : Bezitsstuk) : List Bezitsstuk → List Bezitsperiode
  | [] => [nu.toBezitsperiode]
  | q :: rest =>
    if nu.tot.all (q.van < ·) then { nu.toBezitsperiode with tot := some q.van, aanRechthebbende := false } :: naElkaar q rest
    else if nu.hersteldVerlies = none then nu.toBezitsperiode :: naElkaar q rest
    else naElkaar (if q.herstelVan = nu.hersteldVerlies then { q with van := nu.van, opvolging := nu.opvolging } else nu) rest

/-- Wie er achtereenvolgens bezat in een reeks fasen, op volgorde van tijd. Nemen twee het goed op dezelfde dag, dan geldt wie het laatst in de reeks staat als de laatste, tenzij die het dezelfde dag nog verloor en de ander niet. -/
@[artikel "3:102" 1, artikel "3:102" 2, artikel "3:103", artikel "3:117" 1]
def bezitsperioden (fasen : List Bezitsfase) : List Bezitsperiode := match (fasen.flatMap (·.stukken)).foldr Bezitsstuk.voegIn [] with
  | [] => []
  | p :: rest => naElkaar p rest

theorem Bezitsstuk.voegIn_mem (p x : Bezitsstuk) (l : List Bezitsstuk) (h : x ∈ p.voegIn l) : x = p ∨ x ∈ l := by
  induction l with
  | nil => simpa [Bezitsstuk.voegIn] using h
  | cons q rest ih =>
    simp only [Bezitsstuk.voegIn] at h
    split at h
    · simpa using h
    · rcases List.mem_cons.1 h with h | h
      · simp [h]
      · rcases ih h with h | h <;> simp [h]

/-- De stukken staan op volgorde van tijd. -/
theorem Bezitsstuk.opVolgorde (l : List Bezitsstuk) : (l.foldr Bezitsstuk.voegIn []).Pairwise (·.van ≤ ·.van) := by
  have stap : ∀ (p : Bezitsstuk) (l : List Bezitsstuk), l.Pairwise (·.van ≤ ·.van) → (p.voegIn l).Pairwise (·.van ≤ ·.van) := by
    intro p l h
    induction l with
    | nil => simp [Bezitsstuk.voegIn]
    | cons q rest ih =>
      have hq := List.pairwise_cons.1 h
      simp only [Bezitsstuk.voegIn]
      split
      · rename_i hc
        have hpq : p.van ≤ q.van := hc.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, h⟩
        rcases List.mem_cons.1 hx with hx | hx
        · exact hx ▸ hpq
        · exact Nat.le_trans hpq (hq.1 x hx)
      · rename_i hc
        have hpq : q.van ≤ p.van := Nat.le_of_not_lt fun h => hc (.inl h)
        refine List.pairwise_cons.2 ⟨fun x hx => ?_, ih hq.2⟩
        rcases Bezitsstuk.voegIn_mem p x rest hx with hx | hx
        · exact hx ▸ hpq
        · exact hq.1 x hx
  induction l with
  | nil => exact .nil
  | cons p rest ih => exact stap p _ ih

/-- Elke periode is voorbij voordat de volgende begint. -/
theorem naElkaar_gescheiden (rest : List Bezitsstuk) (nu : Bezitsstuk) (h : (nu :: rest).Pairwise (·.van ≤ ·.van)) :
    (∀ p ∈ naElkaar nu rest, nu.van ≤ p.van) ∧ (naElkaar nu rest).Pairwise fun a b => ∃ t, a.tot = some t ∧ t ≤ b.van := by
  induction rest generalizing nu with
  | nil => simp [naElkaar]
  | cons q rest ih =>
    have h1 := List.pairwise_cons.1 h
    have hq := h1.1 q (by simp)
    have verder := ih q h1.2
    simp only [naElkaar]
    split
    · refine ⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun p hp => ⟨q.van, rfl, verder.1 p hp⟩, verder.2⟩⟩
      rcases List.mem_cons.1 hp with hp | hp
      · simp [hp]
      · exact Nat.le_trans hq (verder.1 p hp)
    · rename_i ht
      split
      · refine ⟨fun p hp => ?_, List.pairwise_cons.2 ⟨fun p hp => ?_, verder.2⟩⟩
        · rcases List.mem_cons.1 hp with hp | hp
          · simp [hp]
          · exact Nat.le_trans hq (verder.1 p hp)
        · cases htot : nu.tot with
          | none => simp [htot] at ht
          | some t => exact ⟨t, rfl, Nat.le_trans (by simpa [htot] using ht) (verder.1 p hp)⟩
      · have hnu : ∀ x ∈ rest, nu.van ≤ x.van := fun x hx => h1.1 x (by simp [hx])
        have hrest := (List.pairwise_cons.1 h1.2).2
        split
        · exact ih { q with van := nu.van, opvolging := nu.opvolging } (List.pairwise_cons.2 ⟨hnu, hrest⟩)
        · exact ih nu (List.pairwise_cons.2 ⟨hnu, hrest⟩)

/-- **Op elke dag is er hooguit één bezitter**, welke fasen en onderbrekingen men ook opgeeft (art. 3:117 lid 1). -/
theorem art3_117_hooguitEen (fasen : List Bezitsfase) (d : Dag) : ((bezitsperioden fasen).filter (·.bezitOp d)).length ≤ 1 := by
  have h : (bezitsperioden fasen).Pairwise fun a b => ∃ t, a.tot = some t ∧ t ≤ b.van := by
    unfold bezitsperioden
    have hv := Bezitsstuk.opVolgorde (fasen.flatMap (·.stukken))
    split
    · exact .nil
    · rename_i p rest hl
      exact (naElkaar_gescheiden rest p (hl ▸ hv)).2
  have hf := h.filter (·.bezitOp d)
  have hm : ∀ p ∈ (bezitsperioden fasen).filter (·.bezitOp d), p.bezitOp d = true := fun p hp => (List.mem_filter.1 hp).2
  match hl : (bezitsperioden fasen).filter (·.bezitOp d) with
  | [] => rw [hl]; exact Nat.zero_le _
  | [_] => rw [hl]; exact Nat.le_refl _
  | a :: b :: rest =>
    rw [hl] at hf hm
    obtain ⟨t, ht, htb⟩ := (List.pairwise_cons.1 hf).1 b (by simp)
    have ha := hm a (by simp)
    have hb := hm b (by simp)
    simp only [Bezitsperiode.bezitOp, ht, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    exact absurd (Nat.lt_of_lt_of_le ha.2 (Nat.le_trans htb hb.1)) (Nat.lt_irrefl d)

/-- **Of men een te late terugkeer bij hetzelfde bezit opschrijft of als een nieuwe fase, maakt niet uit** (art. 3:103). `ervoor`: eerdere verliezen, elk met een terugkeer. -/
theorem art3_103_schrijfwijze (f : Bezitsfase) (o : Bezitsonderbreking) (terug : Dag) (ervoor erna : List Bezitsonderbreking) (a b : List Bezitsfase)
    (h : ∀ x ∈ ervoor, x.terugOp.isSome) (hterug : o.terugOp = some terug) (hlaat : o.teltNiet = false) :
    bezitsperioden (a ++ { f with onderbrekingen := ervoor ++ o :: erna } :: b) =
      bezitsperioden (a ++ { f with onderbrekingen := ervoor ++ [{ o with terugOp := none }] } :: { van := terug, teGoederTrouw := f.teGoederTrouw, onderbrekingen := erna } :: b) := by
  have splits : ∀ (van : Dag) (w : Bezitsopvolging) (v : Option Bezitsonderbreking), stukkenVanaf f.teGoederTrouw van w v (ervoor ++ o :: erna) =
      stukkenVanaf f.teGoederTrouw van w v (ervoor ++ [{ o with terugOp := none }]) ++ stukkenVanaf f.teGoederTrouw terug .zelfGenomen none erna := by
    induction ervoor with
    | nil =>
      intro van w v
      have h0 : ({ o with terugOp := none } : Bezitsonderbreking).teltNiet = false := by simp [Bezitsonderbreking.teltNiet]
      simp [stukkenVanaf, hterug, hlaat, h0]
    | cons x xs ih =>
      intro van w v
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 (h x (by simp))
      simp [stukkenVanaf, ht, ih fun y hy => h y (by simp [hy])]
  simp [bezitsperioden, Bezitsfase.stukken, splits]

/-- **Of bij het verlies aan een ander ook de dag van dat verlies staat, maakt niet uit** (art. 3:117 lid 1): het bezit eindigt hoe dan ook als de ander begint. -/
theorem art3_117_verliesVermeld (nu q : Bezitsstuk) (rest : List Bezitsstuk) (h : nu.tot = none) :
    naElkaar nu (q :: rest) = naElkaar { nu with tot := some q.van, aanRechthebbende := false, hersteldVerlies := none } (q :: rest) := by simp [naElkaar, h]

/-- **Er bezit er steeds maar één.** De dief van dag 10 is geen bezitter meer als een ander het goed op dag 400 neemt, ook niet als die het weer kwijtraakt. Krijgt de eerste het op tijd terug, dan heeft hij het steeds gehad en de ander nooit; komt het te laat terug, dan ligt diens bezit ertussen.
Neemt die ander het later opnieuw en houdt die het, dan bezit die vanaf dat moment, ook als het voor diens eigen telling een tijdige terugkeer is, en of men dat nu zo opschrijft of als een nieuwe fase. Wisselt het goed op één dag twee keer, dan telt de laatste. -/
theorem art3_117_eenBezitter : let een (os : List Bezitsonderbreking) : Bezitsfase := { van := 10, onderbrekingen := os }; let twee : Bezitsfase := { van := 400 }
    let wie (fasen : List Bezitsfase) (d : Dag) := ((bezitsperioden fasen).filter (·.bezitOp d)).map (·.van)
    wie [een [], twee] 399 = [10] ∧ wie [een [], twee] 400 = [400] ∧ wie [een [], { twee with onderbrekingen := [{ verlorenOp := 500 }] }] 500 = [] ∧
    wie [een [{ verlorenOp := 400, terugOp := some 600 }], twee] 500 = [10] ∧ wie [een [{ verlorenOp := 400, terugOp := some 600 }], twee] 700 = [10] ∧
    wie [een [{ verlorenOp := 400, terugOp := some 900 }], twee] 500 = [400] ∧ wie [een [{ verlorenOp := 400, terugOp := some 900 }], twee] 900 = [900] ∧
    (let weer : List Bezitsfase := [een [{ verlorenOp := 400, terugOp := some 600 }, { verlorenOp := 700 }], { twee with onderbrekingen := [{ verlorenOp := 600, terugOp := some 700 }] }];
      wie weer 500 = [10] ∧ wie weer 699 = [10] ∧ wie weer 700 = [700] ∧ bezitsperioden weer = [{ van := 10, tot := some 700 }, { van := 700 }] ∧
      bezitsperioden weer = bezitsperioden [een [{ verlorenOp := 400, terugOp := some 600 }, { verlorenOp := 700 }], { twee with onderbrekingen := [{ verlorenOp := 600 }] }, { van := 700 }]) ∧
    ((bezitsperioden [een [], { van := 10, teGoederTrouw := false }]).filter (·.bezitOp 10)).map (·.teGoederTrouw) = [false] := by decide +kernel

/-- **Wie het goed kwijtraakt en dezelfde dag terug heeft, bezat het steeds**, in welke volgorde men de twee ook opschrijft (art. 3:103 met 3:117 lid 1). De een bezit sinds dag 10; een ander neemt het goed op dag 400 en is het die dag weer kwijt.
Nam de een het op dag 400 juist van een ander die het maar even had, dan bezit ook alleen de een. -/
theorem art3_117_zelfdeDag : let een : Bezitsfase := { van := 10, onderbrekingen := [{ verlorenOp := 400, terugOp := some 400 }] }; let even : Bezitsfase := { van := 400, onderbrekingen := [{ verlorenOp := 400 }] }
    bezitsperioden [een, even] = [{ van := 10 }] ∧ bezitsperioden [even, een] = [{ van := 10 }] ∧
    ([[{ van := 400 }, even], [even, { van := 400 }]].map fun fasen => ((bezitsperioden fasen).filter (·.bezitOp 400)).length) = [1, 1] := by decide +kernel

/-- Zet de volgende periode dit bezit zonder gat voort? Niet als er tussendoor niemand bezat, of de rechthebbende. -/
@[artikel "3:102" 1, artikel "3:102" 2]
def Bezitsperiode.sluitAanOp (p volgende : Bezitsperiode) : Bool := !p.aanRechthebbende && p.tot == some volgende.van

/-- Art. 3:102 en 3:116: vanaf welk bezit loopt de verjaring van art. 3:99 in deze periode, als `loopt` bij de voorganger liep? Een opvolger onder algemene titel zet voort wat er liep, ook als er niets liep. Wie het bezit anders verkreeg, zet het voort als hij te goeder trouw is. Wie het zelf nam, begint opnieuw. Een verjaring die art. 3:99 lid 2 uitsluit, begint niet, en is dus ook geen "lopende verjaring" die een ander kan voortzetten. -/
@[artikel "3:99" 1, artikel "3:99" 2, artikel "3:102" 1, artikel "3:102" 2]
def Bezitsperiode.verjaringVanaf (p : Bezitsperiode) (bescherming : Option Erfgoedbescherming) (loopt : Option Dag) : Option Dag :=
  let eigen := if p.teGoederTrouw && !art3_99_uitgesloten bescherming p.van then some p.van else none
  match p.opvolging with
  | .algemeneTitel => loopt
  | .anderszinsVerkregen => if p.teGoederTrouw then loopt.or eigen else none
  | .zelfGenomen => eigen

/-- De perioden waarin een verjaring van art. 3:99 loopt, elk met het begin van het bezit waarmee zij begon; `vorige`: hetzelfde voor de periode ervoor. -/
@[artikel "3:99" 1, artikel "3:102" 1, artikel "3:102" 2, artikel "3:103"]
def verjaringslopen (bescherming : Option Erfgoedbescherming := none) (vorige : Option (Dag × Bezitsperiode) := none) : List Bezitsperiode → List (Dag × Bezitsperiode)
  | [] => []
  | p :: rest =>
    let loopt := (vorige.filter (·.2.sluitAanOp p)).map (·.1)
    let nu := (p.verjaringVanaf bescherming loopt).map (·, p)
    nu.toList ++ verjaringslopen bescherming nu rest

/-- Art. 3:99 lid 1 en 2 en 3:101: de laatste dag van de termijn; hij begint de dag na het begin van het bezit. Het bezit moet tot en met die dag onafgebroken zijn; verlies van daarna deert niet. `none`: er is langs deze weg geen verkrijging te verwachten. `uitstel`: wanneer de verkrijging op zijn vroegst kan, gegeven het gewone einde (art. 3:100); ook dan moet hij nog bezitten.
Stuiting en verlenging van de vordering van de rechthebbende werken door (art. 3:104), maar een stuiting van voor deze verjaring niet. Leeskeuze: een verlengingsgrond wordt getoetst aan het einde van deze termijn van drie of tien jaar, want de verkrijgende verjaring wordt "dienovereenkomstig" verlengd. Andere lezing: aan het einde van de termijn van de vordering zelf, meestal twintig jaar, zodat een huwelijk in het tiende jaar niets verlengt. -/
@[artikel "3:99" 1, artikel "3:99" 2, artikel "3:101", artikel "3:104" 1]
def art3_99_laatsteDag (g : Goed) (fasen : List Bezitsfase) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) (bescherming : Option Erfgoedbescherming := none) (uitstel : Dag → Option Dag := some) : Option Dag :=
  (verjaringslopen bescherming none (bezitsperioden fasen)).findSome? fun (begin_, p) =>
    ((verjaringMet (termijnEinde begin_ (art3_99_jaren g)) (art3_99_jaren g) (stuitingen.filter (begin_ ≤ ·.op)) verlengingen).bind uitstel).filter p.bezitOp

theorem verjaringslopen_mem (b : Option Erfgoedbescherming) (ps : List Bezitsperiode) (v : Option (Dag × Bezitsperiode)) (x : Dag × Bezitsperiode) (h : x ∈ verjaringslopen b v ps) : x.2 ∈ ps := by
  induction ps generalizing v with
  | nil => simp [verjaringslopen] at h
  | cons p rest ih =>
    simp only [verjaringslopen, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at h
    rcases h with ⟨_, _, h⟩ | h
    · simp [← h]
    · simp [ih _ h]

/-- **Wie op de laatste dag niet bezit, verkrijgt niet door art. 3:99**, wat er ook is gestuit, verlengd of uitgesteld: op die dag is er iemand die bezit. Met `art3_117_hooguitEen` is dat er precies één. Dit geldt ook voor art. 3:100. -/
theorem art3_99_bezitOpLaatsteDag (g : Goed) (fasen : List Bezitsfase) (ss : List Stuiting) (vs : List Verlenging) (b : Option Erfgoedbescherming) (uitstel : Dag → Option Dag) (e : Dag)
    (h : art3_99_laatsteDag g fasen ss vs b uitstel = some e) : ∃ p ∈ bezitsperioden fasen, p.bezitOp e = true := by
  obtain ⟨x, hx, he⟩ := List.exists_of_findSome?_eq_some h
  exact ⟨x.2, verjaringslopen_mem b _ _ x hx, (Option.filter_eq_some_iff.1 he).2⟩

/-- **Een erfgenaam die van niets weet, erft de kwade trouw.** Zijn eigen goede trouw begint geen nieuwe verjaring van art. 3:99; hij moet op de twintig jaar wachten. Een koper te goeder trouw van diezelfde bezitter begint wel. -/
theorem art3_102_erfgenaam (d e : Dag) : let dief : Bezitsperiode := { van := d, tot := some e, teGoederTrouw := false }; let erfgenaam : Bezitsperiode := { van := e, opvolging := .algemeneTitel }; let koper : Bezitsperiode := { van := e, opvolging := .anderszinsVerkregen }
    verjaringslopen none none [dief, erfgenaam] = [] ∧ verjaringslopen none none [dief, koper] = [(e, koper)] := by
  simp [verjaringslopen, Bezitsperiode.verjaringVanaf, art3_99_uitgesloten]

/-- **Wie van een bezitter te goeder trouw koopt of erft, telt diens jaren mee; wie de strook zelf inneemt, begint opnieuw** (art. 3:102). Vier jaar de een en zes jaar de ander is genoeg voor een huis. Een koper te kwader trouw zet niets voort, een erfgenaam te kwader trouw wel. -/
theorem art3_102_optellen : let na (o : Bezitsopvolging) (goed : Bool) := art3_99_laatsteDag voorbeeldGrond [{ van := Datum.nr ⟨2014, 2, 8⟩ }, { van := Datum.nr ⟨2018, 2, 8⟩, opvolging := o, teGoederTrouw := goed }]
    na .anderszinsVerkregen true = some (Datum.nr ⟨2024, 2, 8⟩) ∧ na .algemeneTitel false = some (Datum.nr ⟨2024, 2, 8⟩) ∧ na .zelfGenomen true = some (Datum.nr ⟨2028, 2, 8⟩) ∧ na .anderszinsVerkregen false = none ∧ na .zelfGenomen false = none := by decide +kernel

/-- **Wie de grond na twee jaar voorgoed kwijtraakt, verkrijgt niets, ook niet als de tien jaar om zijn** (art. 3:99 lid 1). Verlies op de laatste dag, 8 februari 2024, is nog te vroeg; een dag later is hij al rechthebbende. Was het bezit binnen het jaar terug, dan loopt de verjaring door (art. 3:103).
Kwam het te laat terug, dan begint een nieuwe termijn, of men dat nu als een verlies met terugkeer opschrijft of als een nieuwe fase, en een erfgenaam van wie het bezit kwijt was, zet niets voort. Ook wie het goed krijgt op de dag dat de eigenaar het terug had, zet niets voort. -/
theorem art3_99_onafgebroken : let begin_ := Datum.nr ⟨2014, 2, 8⟩; let einde := some (Datum.nr ⟨2024, 2, 8⟩)
    let met (os : List Bezitsonderbreking) (verder : List Bezitsfase) := art3_99_laatsteDag voorbeeldGrond ({ van := begin_, onderbrekingen := os } :: verder)
    let weg (op : Datum) : Bezitsonderbreking := { verlorenOp := op.nr }; let even : Bezitsonderbreking := { verlorenOp := Datum.nr ⟨2016, 1, 1⟩, terugOp := some (Datum.nr ⟨2016, 6, 1⟩) }
    met [weg ⟨2016, 1, 1⟩] [] = none ∧ met [weg ⟨2024, 2, 8⟩] [] = none ∧ met [weg ⟨2024, 2, 9⟩] [] = einde ∧ met [even] [] = einde ∧ met [even, weg ⟨2017, 1, 1⟩] [] = none ∧
    met [weg ⟨2016, 1, 1⟩] [{ van := Datum.nr ⟨2018, 2, 8⟩ }] = some (Datum.nr ⟨2028, 2, 8⟩) ∧ met [weg ⟨2016, 1, 1⟩] [{ van := Datum.nr ⟨2018, 2, 8⟩, opvolging := .algemeneTitel }] = none ∧
    met [{ weg ⟨2016, 1, 1⟩ with terugOp := some (Datum.nr ⟨2018, 2, 8⟩) }] [] = some (Datum.nr ⟨2028, 2, 8⟩) ∧
    met [even] [{ van := Datum.nr ⟨2016, 1, 1⟩, teGoederTrouw := false }] = einde ∧ met [weg ⟨2018, 2, 8⟩] [{ van := Datum.nr ⟨2018, 2, 8⟩, opvolging := .anderszinsVerkregen }] = einde ∧
    met [{ weg ⟨2018, 2, 8⟩ with aanRechthebbende := true }] [{ van := Datum.nr ⟨2018, 2, 8⟩, opvolging := .anderszinsVerkregen }] = some (Datum.nr ⟨2028, 2, 8⟩) ∧
    met [] [{ van := Datum.nr ⟨2024, 2, 9⟩, teGoederTrouw := false }] = einde ∧ met [] [{ van := Datum.nr ⟨2024, 2, 8⟩, teGoederTrouw := false }] = none := by decide +kernel

/-- **Bezit dat op 28 februari begint, telt vanaf 1 maart** (art. 3:101): een fiets in bezit sinds 28 februari 2025 is verkregen na 29 februari 2028. -/
theorem art3_101_schrikkeldag : art3_99_laatsteDag voorbeeldFiets [{ van := Datum.nr ⟨2025, 2, 28⟩ }] = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- **Stuit de eigenaar zijn vordering, dan wacht ook de verkrijging** (art. 3:104 lid 1). Bezit van grond sinds 8 februari 2014, een erkenning op 1 februari 2024: vijf jaar erbij. Een huwelijk met de eigenaar houdt de verjaring open.
Een geding tegen een eerdere bezitter, van wie de eigenaar de grond terugkreeg, houdt de verjaring van een later bezit niet tegen. Een eis op de dag dat het bezit begint wel. -/
theorem art3_104_lid1_doorwerking : let op := Datum.nr ⟨2024, 2, 1⟩; let fasen : List Bezitsfase := [{ van := Datum.nr ⟨2014, 2, 8⟩ }]
    art3_99_laatsteDag voorbeeldGrond fasen (stuitingenVan false [(op, .erkenning)]) = some (Datum.nr ⟨2029, 2, 1⟩) ∧ art3_99_laatsteDag voorbeeldGrond fasen [] [{ grond := .echtgenotenOfPartners, van := op }] = none ∧
    art3_99_laatsteDag voorbeeldGrond [{ van := Datum.nr ⟨2004, 2, 8⟩, onderbrekingen := [{ verlorenOp := Datum.nr ⟨2012, 1, 1⟩, aanRechthebbende := true }] }, { van := Datum.nr ⟨2014, 2, 8⟩ }] (stuitingenVan false [(Datum.nr ⟨2011, 1, 1⟩, .eis .looptNog)]) = some (Datum.nr ⟨2024, 2, 8⟩) ∧
    art3_99_laatsteDag voorbeeldGrond fasen (stuitingenVan false [(Datum.nr ⟨2014, 2, 8⟩, .eis .looptNog)]) = none := by decide +kernel

/-- **Een museumstuk wordt niet door drie jaar bezit verkregen, maar wel als het de collectie al had verlaten toen het bezit begon** (art. 3:99 lid 2). Bezit sinds 1 maart 2010. Ook een aanwijzing van na het begin van het bezit houdt de verjaring niet tegen. -/
theorem art3_99_lid2_museumstuk : let bezit := Datum.nr ⟨2010, 3, 1⟩; let met (b : Erfgoedbescherming) := art3_99_laatsteDag voorbeeldFiets [{ van := bezit }] [] [] (some b); let om := some (Datum.nr ⟨2013, 3, 1⟩)
    met (.collectieOfInventarislijst (bezit - 9) none) = none ∧ met (.collectieOfInventarislijst (bezit - 9) (some bezit)) = none ∧ met (.collectieOfInventarislijst (bezit - 9) (some (bezit - 1))) = om ∧
    met (.aanwijzing bezit) = none ∧ met (.aanwijzing (bezit + 1)) = om := by decide +kernel

/-- **Wie een museumstuk koopt nadat het de collectie verliet, begint zelf een verjaring; wie het erft niet** (art. 3:99 lid 2 met 3:102). Bij de verkoper, die al bezat toen het nog in de collectie was, liep er geen. Bezit sinds 1 maart 2010, uit de collectie op 1 januari 2012, overgegaan op 1 maart 2013: de koper verkrijgt na 1 maart 2016.
Liep de verjaring bij de verkoper al wel, omdat het stuk pas later is aangewezen, dan zet de koper haar voort. -/
theorem art3_99_lid2_koper : let na (o : Bezitsopvolging) (b : Erfgoedbescherming) := art3_99_laatsteDag voorbeeldFiets [{ van := Datum.nr ⟨2010, 3, 1⟩ }, { van := Datum.nr ⟨2013, 3, 1⟩, opvolging := o }] [] [] (some b); let collectie (tot : Datum) := Erfgoedbescherming.collectieOfInventarislijst (Datum.nr ⟨2000, 1, 1⟩) (some tot.nr)
    na .anderszinsVerkregen (collectie ⟨2012, 1, 1⟩) = some (Datum.nr ⟨2016, 3, 1⟩) ∧ na .algemeneTitel (collectie ⟨2012, 1, 1⟩) = none ∧ na .anderszinsVerkregen (collectie ⟨2014, 1, 1⟩) = none ∧
    na .anderszinsVerkregen (.aanwijzing (Datum.nr ⟨2012, 1, 1⟩)) = some (Datum.nr ⟨2013, 3, 1⟩) := by decide +kernel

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

/-- Art. 3:100: wie een nalatenschap in bezit nam, verkrijgt die niet eerder dan nadat de vordering tot opeising is verjaard (art. 3:315: twintig jaar na het overlijden), met haar stuiting en verlenging. Hier voor een goed `g` dat hij anders na drie of tien jaar zou verkrijgen (art. 3:99); tot en met de latere dag moet hij onafgebroken bezitten. Voor art. 3:105: `art3_100_einde` als `laatste` in `art3_105_verkrijgers`. `none`: er is zo geen verkrijging te verwachten.
`fasen`: van hem die de nalatenschap in bezit nam en wie hem onder algemene titel opvolgt. Een koper van een los goed nam geen nalatenschap in bezit; voor diens bezit geldt art. 3:99 zelf. -/
@[artikel "3:100"]
def art3_100_laatsteDag (g : Goed) (fasen : List Bezitsfase) (overlijden : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) (bescherming : Option Erfgoedbescherming := none) : Option Dag :=
  art3_99_laatsteDag g fasen stuitingen verlengingen bescherming fun gewoon => ((Bezitsaanspraak.vordering (.nalatenschap overlijden)).laatsteDag stuitingen verlengingen).map (max gewoon)

/-- Art. 3:100 naast art. 3:105: de laatste dag voor wie sinds `begin_` een goed uit de nalatenschap bezit, ook te kwader trouw. -/
@[artikel "3:100", artikel "3:105" 1]
def art3_100_einde (overlijden : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) (begin_ : Dag) : Option Dag :=
  ((Bezitsaanspraak.vordering (.beeindigingBezit begin_)).laatsteDag stuitingen verlengingen).bind fun e => ((Bezitsaanspraak.vordering (.nalatenschap overlijden)).laatsteDag stuitingen verlengingen).map (max e)

/-- **Een valse erfgenaam te goeder trouw wordt pas na twintig jaar eigenaar van het huis, niet na tien**, en na een stuiting op 1 juni 2023 pas na 1 juni 2028. Zolang een eis van de echte erfgenaam loopt, gebeurt er niets. Begon zijn bezit pas vijftien jaar na het overlijden, dan moet hij ook de tien jaar volmaken.
Raakt hij het huis na twaalf jaar voorgoed kwijt, dan verkrijgt hij niets, ook al waren de tien jaar om; verlies na 8 februari 2024 deert niet. -/
theorem art3_100_twintig : let dood := Datum.nr ⟨2004, 2, 8⟩; let na (d : Dag) (os : List Bezitsonderbreking) (ss : List Stuiting) := art3_100_laatsteDag voorbeeldGrond [{ van := d, onderbrekingen := os }] dood ss; let op := Datum.nr ⟨2023, 6, 1⟩
    na dood [] [] = some (Datum.nr ⟨2024, 2, 8⟩) ∧ na dood [] (stuitingenVan false [(op, .erkenning)]) = some (Datum.nr ⟨2028, 6, 1⟩) ∧ na dood [] (stuitingenVan false [(op, .eis .looptNog)]) = none ∧
    na (Datum.nr ⟨2019, 2, 8⟩) [] [] = some (Datum.nr ⟨2029, 2, 8⟩) ∧ na dood [{ verlorenOp := Datum.nr ⟨2016, 1, 1⟩ }] [] = none ∧ na dood [{ verlorenOp := Datum.nr ⟨2024, 2, 8⟩ }] [] = none ∧ na dood [{ verlorenOp := Datum.nr ⟨2024, 2, 9⟩ }] [] = some (Datum.nr ⟨2024, 2, 8⟩) := by decide +kernel

/-- Art. 3:105: is de bezitter op dag `op` rechthebbende? Hij moet het goed bezitten op het tijdstip waarop de verjaring wordt voltooid, dus als dag `laatste` om is; goede trouw doet er niet toe. Wie het voor dat tijdstip onvrijwillig verloor en het erna op de wijze van lid 2 terugkreeg, wordt als bezitter aangemerkt.
`bezit`: de fasen van deze persoon, leeg als hij nooit bezitter was. `laatste`: van de vordering tegen dit bezit; bezaten er meer na elkaar, of had de rechthebbende het tussendoor terug, dan zoekt `art3_105_verkrijgers` uit welke dag dat is. -/
@[artikel "3:105" 1, artikel "3:105" 2]
def art3_105_verkrijgt (laatste : Option Dag) (bezit : List Bezitsfase) (op : Dag) : Bool := laatste.any fun l => isVerjaard (some l) op && (bezitsperioden bezit).any (·.bezitOp l)

/-- Hoe wie eerst voor een ander hield, het bezit kreeg: van die ander, zoals een huurder die het huis koopt, of zelf genomen door tegenspraak. -/
@[artikel "3:111", artikel "3:102" 2]
def Titelverandering.opvolging : Titelverandering → Bezitsopvolging
  | .handelingVanDieAnder .. => .anderszinsVerkregen
  | .tegenspraak _ => .zelfGenomen

/-- Het bezit na elke verandering. `nu`: de fase waarin hij voor zichzelf houdt, als die loopt. Bij elke verandering begint een fase, met de goede trouw van dat moment, of eindigt zij doordat hij voor de ander gaat houden: dan heeft die ander het bezit (art. 3:117 lid 1).
Was hij het goed voor dat einde al kwijt aan een derde, dan heeft de ander het daarna dus terug. Is dat de rechthebbende, dan telt ook dat eerdere verlies als `aanRechthebbende`: diens vordering begint opnieuw. -/
@[artikel "3:111", artikel "3:117" 1, artikel "3:314" 2]
def bezitNaVerandering (f : Bezitsfase) (anderIsRechthebbende : Bool) (nu : Option Bezitsfase) : List (Dag × Titelverandering) → List Bezitsfase
  | [] => nu.toList
  | (op, v) :: rest => match nu, v.voorZichzelf with
    | none, true => bezitNaVerandering f anderIsRechthebbende (some { f with van := op, opvolging := v.opvolging, teGoederTrouw := v.teGoederTrouw, onderbrekingen := f.onderbrekingen.filter (op ≤ ·.verlorenOp) }) rest
    | some p, false =>
      let verlies : Bezitsonderbreking := { onvrijwillig := false, verlorenOp := op, aanRechthebbende := anderIsRechthebbende }
      let eerder := (p.onderbrekingen.filter (·.verlorenOp < op)).map fun o => { o with aanRechthebbende := o.aanRechthebbende || o.terugOp.isNone && anderIsRechthebbende }
      { p with onderbrekingen := eerder ++ [verlies] } :: bezitNaVerandering f anderIsRechthebbende none rest
    | _, _ => bezitNaVerandering f anderIsRechthebbende nu rest

/-- De fasen van bezit van iemand die het goed onder zich heeft; leeg als hij het steeds voor een ander hield (art. 3:107 lid 1). Begon hij als houder, dan begint zijn bezit pas op de dag van de verandering (art. 3:111), en telt de goede trouw die daar is opgegeven; `f.teGoederTrouw` geldt voor wie meteen bezat. Ging hij later voor de ander houden, dan eindigt het bezit die dag, en blijft staan wat hij eerder had: een verkrijging die al was voltooid, vervalt daardoor niet.
`anderIsRechthebbende`: hij voor wie hij hield, is de rechthebbende. Staat alleen vast dát hij voor een ander houdt (art. 3:109), dan is er geen bezit; staat ook vast sinds wanneer, geef dat dan als verandering.
`f.onderbrekingen`: elk verlies terwijl hij voor zichzelf hield. Een terugkeer (`terugOp`) van na de dag waarop hij voor de ander ging houden, past hier niet: wat hij toen terugkreeg, hield hij voor die ander.
De uitkomst geldt alleen voor deze ene persoon en is niet met fasen van een derde samen te voegen: wat hier achteraf `aanRechthebbende` heet, kan een derde intussen jaren hebben bezeten en al hebben verkregen. -/
@[artikel "3:107" 1, artikel "3:111", artikel "3:105" 1]
def Houdfeiten.bezit (h : Houdfeiten) (f : Bezitsfase) (anderIsRechthebbende : Bool) : List Bezitsfase :=
  if h.bewezenVoorAnder then []
  else bezitNaVerandering f anderIsRechthebbende (if h.begonVoorAnder then none else some f) h.veranderingen

/-- **Raakt hij het goed kwijt op de dag zelf waarop hij voor de ander gaat houden, dan telt dat verlies niet apart**: zijn bezit eindigt die dag toch al. Een verlies van een dag eerder telt wel. -/
theorem bezitNaVerandering_zelfdeDag (a : Bool) : let bezit (os : List Bezitsonderbreking) := ({ veranderingen := [(500, .handelingVanDieAnder false)] } : Houdfeiten).bezit { van := 100, onderbrekingen := os } a
    bezit [{ verlorenOp := 500 }] = bezit [] ∧ bezit [{ verlorenOp := 499 }] ≠ bezit [] := by cases a <;> decide

/-- **Wie bewust een strook grond van de buren inpikt, is na twintig jaar eigenaar.** Bezit sinds 8 februari 2004 is op 9 februari 2024 genoeg, een dag later begonnen niet. -/
theorem art3_105_landje : let na (begin_ : Datum) := art3_105_verkrijgt (Bezitsaanspraak.vordering (.beeindigingBezit begin_.nr)).laatsteDag [{ van := begin_.nr, teGoederTrouw := false }] (Datum.nr ⟨2024, 2, 9⟩)
    na ⟨2004, 2, 8⟩ = true ∧ na ⟨2004, 2, 9⟩ = false := by decide +kernel

/-- **Wie een onrechtmatige toestand later tot bezit maakt, wordt eerder eigenaar dan twintig jaar na het begin van dat bezit** (art. 3:314 lid 2). De toestand kon vanaf 8 februari 2000 worden bestreden, het bezit begon op 8 februari 2005. -/
theorem art3_105_voortzetting : let bezit := Datum.nr ⟨2005, 2, 8⟩; let na (toestand : Option Dag) := art3_105_verkrijgt (Bezitsaanspraak.vordering (.beeindigingBezit bezit toestand)).laatsteDag [{ van := bezit }] (Datum.nr ⟨2020, 2, 9⟩)
    na (some (Datum.nr ⟨2000, 2, 8⟩)) = true ∧ na none = false := by decide +kernel

/-- **Wie het goed kwijt is als de twintig jaar om zijn, krijgt niets, tenzij hij het op tijd terughaalt** (art. 3:105 lid 2). De termijn eindigt met dag 5000. Verloren op dag 4900: terug op dag 5000 of binnen het jaar is goed, twee jaar later alleen door een eis van binnen het jaar.
Verlies op dag 5001 deert niet meer, op dag 5000 wel. Wie op dag 5000 nog bezitter wordt, is op tijd, een dag later niet. Een verlies van lang geleden dat voor het einde is goedgemaakt, telt niet, hoe lang het ook duurde. -/
theorem art3_105_lid2_terug : let krijgt (os : List Bezitsonderbreking) := art3_105_verkrijgt (some 5000) [{ van := 100, onderbrekingen := os }] 9999
    krijgt [] = true ∧ krijgt [{ verlorenOp := 4900 }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5000, onvrijwillig := false }] = true ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5001, onvrijwillig := false }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5100 }] = true ∧
    krijgt [{ verlorenOp := 4900, terugOp := some 5700 }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5700, vorderingIngesteldOp := some 5000 }] = false ∧ krijgt [{ verlorenOp := 4900, terugOp := some 5700, vorderingIngesteldOp := some 5000, terugDoorVordering := true }] = true ∧
    krijgt [{ verlorenOp := 5000 }] = false ∧ krijgt [{ verlorenOp := 5001 }] = true ∧ krijgt [{ verlorenOp := 1000, terugOp := some 3000 }, { verlorenOp := 4900 }] = false ∧ krijgt [{ verlorenOp := 1000, terugOp := some 3000 }] = true ∧
    art3_105_verkrijgt (some 5000) [{ van := 5000 }] 9999 = true ∧ art3_105_verkrijgt (some 5000) [{ van := 5001 }] 9999 = false ∧ art3_105_verkrijgt none [{ van := 100 }] 9999 = false := by decide +kernel

/-- **Een dief van een beschermd schilderij wordt pas na dertig jaar eigenaar** (art. 3:105 met 3:310b), van een gewone fiets na twintig. Bezit sinds 1 januari 2000, de eigenaar weet niet waar het is: de laatste dag is 31 december 2029. -/
theorem art3_105_cultuurgoed : let weg := Datum.nr ⟨2000, 1, 1⟩; let tot (b : Option Erfgoedbescherming) := (Bezitsaanspraak.vordering (opeisingCultuurgoed b weg none weg)).laatsteDag
    tot (some (.aanwijzing (weg - 1))) = some (Datum.nr ⟨2029, 12, 31⟩) ∧ tot none = some (Datum.nr ⟨2020, 1, 1⟩) ∧
    art3_105_verkrijgt (tot (some (.aanwijzing (weg - 1)))) [{ van := weg, teGoederTrouw := false }] (Datum.nr ⟨2029, 12, 31⟩) = false ∧ art3_105_verkrijgt (tot (some (.aanwijzing (weg - 1)))) [{ van := weg, teGoederTrouw := false }] (Datum.nr ⟨2030, 1, 1⟩) = true := by decide +kernel

/-- **Een toegewezen eis tot afgifte die niet wordt uitgevoerd, maakt de bezitter alsnog eigenaar**, twintig jaar na de uitspraak (art. 3:104 lid 2). Loopt er nog hoger beroep, dan niet. Een aanmaning op 1 juni 2022 geeft de eigenaar tot en met 1 juni 2027 (art. 3:325). -/
theorem art3_104_lid2_nietUitgevoerd : let u : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2004, 2, 1⟩ }; let brief := Datum.nr ⟨2022, 6, 1⟩; let stuiting : List Stuiting := [⟨brief, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg brief⟩]
    let na (a : Bezitsaanspraak) (ss : List Stuiting) (op : Datum) := art3_105_verkrijgt (a.laatsteDag ss) [{ van := Datum.nr ⟨2000, 1, 1⟩, teGoederTrouw := false }] op.nr
    na (.toegewezen u) [] ⟨2024, 2, 1⟩ = false ∧ na (.toegewezen u) [] ⟨2024, 2, 2⟩ = true ∧ na (.toegewezen { u with aantasting := some { ingesteld := u.uitspraak + 30 } }) [] ⟨2024, 2, 2⟩ = false ∧
    na (.toegewezen u) stuiting ⟨2027, 6, 1⟩ = false ∧ na (.toegewezen u) stuiting ⟨2027, 6, 2⟩ = true := by decide +kernel

/-- **Goede trouw maakt bij roerende zaken zeventien jaar verschil met de vordering van art. 3:306, bij grond tien.** -/
theorem art3_99_verschil (d : Dag) : (Bezitsaanspraak.vordering (.beeindigingBezit d)).laatsteDag = some (termijnEinde d (art3_99_jaren voorbeeldFiets + 17)) ∧ (Bezitsaanspraak.vordering (.beeindigingBezit d)).laatsteDag = some (termijnEinde d (art3_99_jaren voorbeeldGrond + 10)) := ⟨rfl, rfl⟩

/-- **Huur, pacht en bruikleen verjaren in tien jaar, ook die van een fiets**: zij rusten niet op de zaak. Het vruchtgebruik van een fiets rust er wel op en volgt haar drie jaar. -/
theorem art3_99_huur (g : Goed) : art3_99_jaren (.beperktRecht .huur g) = 10 ∧ art3_99_jaren (.beperktRecht .pacht g) = 10 ∧ art3_99_jaren (.beperktRecht .bruikleen g) = 10 ∧
    art3_99_jaren (.beperktRecht .vruchtgebruik voorbeeldFiets) = 3 := ⟨rfl, rfl, rfl, by decide⟩

/-- Art. 3:105 en 3:314 lid 2: de perioden, elk met de dag waarop een niet-rechthebbende bezitter werd. Hoe de een na de ander aan het bezit kwam, maakt niet uit: zolang de rechthebbende het niet terugkreeg, loopt diens vordering door. Is zij voltooid (`laatste`) voordat iemand gaat bezitten, dan begint tegen die nieuwe bezitter een nieuwe termijn.
Leeskeuzes: bezit dat de eerste op de wijze van art. 3:103 op tijd terugkreeg, geldt ook hier als niet onderbroken. En lag het goed een tijd bij niemand, dan loopt de termijn door; andere lezing: zonder bezitter valt er geen bezit te beëindigen, dus begint hij bij de volgende opnieuw. -/
@[artikel "3:105" 1, artikel "3:314" 2]
def bezitZonderRecht (laatste : Dag → Option Dag) (vanaf : Option Dag := none) : List Bezitsperiode → List (Dag × Bezitsperiode)
  | [] => []
  | p :: rest =>
    let begin_ := (vanaf.filter fun d => (laatste d).all (p.van ≤ ·)).getD p.van
    (begin_, p) :: bezitZonderRecht laatste (if p.aanRechthebbende then none else some begin_) rest

/-- Art. 3:105: wie van deze bezitters verkreeg voor dag `op`? Alleen wie bezat op het tijdstip waarop de verjaring werd voltooid. `laatste`: de laatste dag van de vordering tegen wie sinds een dag bezit; zonder meer twintig jaar, zonder stuiting of verlenging. -/
@[artikel "3:105" 1, artikel "3:105" 2, artikel "3:314" 2]
def art3_105_verkrijgers (fasen : List Bezitsfase) (op : Dag) (laatste : Dag → Option Dag := fun d => (Bezitsaanspraak.vordering (.beeindigingBezit d)).laatsteDag) : List Bezitsperiode :=
  ((bezitZonderRecht laatste none (bezitsperioden fasen)).filter fun (begin_, p) => (laatste begin_).any fun l => isVerjaard (some l) op && p.bezitOp l).map (·.2)

theorem bezitZonderRecht_mem (laatste : Dag → Option Dag) (ps : List Bezitsperiode) (v : Option Dag) (x : Dag × Bezitsperiode) (h : x ∈ bezitZonderRecht laatste v ps) : x.2 ∈ ps := by
  induction ps generalizing v with
  | nil => simp [bezitZonderRecht] at h
  | cons p rest ih =>
    rcases List.mem_cons.1 h with h | h
    · simp [h]
    · simp [ih _ h]

/-- **Wie op de laatste dag niet bezit, verkrijgt niet door art. 3:105**: elke verkrijger bezat op de laatste dag van een termijn die voorbij is. Loopt er geen termijn af, dan verkrijgt niemand. Met `art3_117_hooguitEen` is er per laatste dag hooguit één verkrijger. -/
theorem art3_105_bezitOpLaatsteDag (fasen : List Bezitsfase) (op : Dag) (laatste : Dag → Option Dag) (p : Bezitsperiode) (h : p ∈ art3_105_verkrijgers fasen op laatste) :
    p ∈ bezitsperioden fasen ∧ ∃ begin_ l, laatste begin_ = some l ∧ l < op ∧ p.bezitOp l = true := by
  simp only [art3_105_verkrijgers, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨b, q⟩, ⟨hm, hl⟩, rfl⟩ := h
  refine ⟨bezitZonderRecht_mem _ _ _ _ hm, b, ?_⟩
  cases hb : laatste b with
  | none => simp [hb] at hl
  | some l => exact ⟨l, rfl, by simpa [hb, isVerjaard] using hl⟩

/-- **Ook dieven tellen elkaars jaren op, maar alleen de laatste wordt eigenaar.** De een bezit sinds 8 februari 2004, de ander nam het hem in 2014 af: op 9 februari 2024 is het van de tweede. Verliest die het voor die tijd, dan van niemand. Of het verlies van de eerste apart is vermeld, maakt niet uit.
Had de eigenaar het tussendoor terug, dan begint alles opnieuw, ook voor dezelfde dief; kreeg die het binnen het jaar terug, dan niet. -/
theorem art3_105_opvolgers : let in2014 := Datum.nr ⟨2014, 2, 8⟩; let een (os : List Bezitsonderbreking) : Bezitsfase := { van := Datum.nr ⟨2004, 2, 8⟩, teGoederTrouw := false, onderbrekingen := os }; let twee (os : List Bezitsonderbreking) : Bezitsfase := { van := in2014, teGoederTrouw := false, onderbrekingen := os }
    let na (fasen : List Bezitsfase) (op : Datum) := (art3_105_verkrijgers fasen op.nr).map (·.van); let terug (op : Datum) (eigenaar : Bool) : Bezitsonderbreking := { verlorenOp := in2014, terugOp := some op.nr, aanRechthebbende := eigenaar }
    na [een [], twee []] ⟨2024, 2, 8⟩ = [] ∧ na [een [], twee []] ⟨2024, 2, 9⟩ = [in2014] ∧ na [een [{ verlorenOp := in2014 }], twee []] ⟨2024, 2, 9⟩ = [in2014] ∧ na [een [], twee [{ verlorenOp := Datum.nr ⟨2020, 1, 1⟩ }]] ⟨2034, 2, 9⟩ = [] ∧
    na [een [{ verlorenOp := in2014 - 9, aanRechthebbende := true }], twee []] ⟨2024, 2, 9⟩ = [] ∧ na [een [{ verlorenOp := in2014 - 9, aanRechthebbende := true }], twee []] ⟨2034, 2, 9⟩ = [in2014] ∧ na [een [{ verlorenOp := in2014, aanRechthebbende := true }], twee []] ⟨2024, 2, 9⟩ = [] ∧
    na [een [terug ⟨2018, 2, 8⟩ true]] ⟨2024, 2, 9⟩ = [] ∧ na [een [terug ⟨2018, 2, 8⟩ true]] ⟨2038, 2, 9⟩ = [Datum.nr ⟨2018, 2, 8⟩] ∧ na [een [terug ⟨2018, 2, 8⟩ false]] ⟨2024, 2, 9⟩ = [Datum.nr ⟨2018, 2, 8⟩] ∧ na [een [terug ⟨2014, 9, 1⟩ true]] ⟨2024, 2, 9⟩ = [Datum.nr ⟨2004, 2, 8⟩] := by decide +kernel

/-- **Op het beslissende moment is er één verkrijger, ook als het goed net van hand wisselt** (art. 3:105). Verloor de eerste het goed op 1 januari 2024 en kreeg hij het binnen het jaar terug, dan verkrijgt hij en niet wie het op 8 februari 2024 had (lid 2). Kwam het te laat terug, dan is het van die ander.
Wie het goed pas na de voltooiing neemt, van een nieuwe eigenaar of terwijl niemand het bezat, begint zelf twintig jaar. Wie het nog op de laatste dag zelf neemt, verkrijgt aan het einde ervan.
Zolang een geding de vordering openhoudt, zoals hier die tegen het bezit sinds 2004, begint tegen een volgende bezitter geen eigen termijn. Wie het na een tijdig herstel van de eerste opnieuw neemt en houdt, verkrijgt twintig jaar na het begin van de eerste. -/
theorem art3_105_eenVerkrijger : let weg := Datum.nr ⟨2024, 1, 1⟩; let een (os : List Bezitsonderbreking) : Bezitsfase := { van := Datum.nr ⟨2004, 2, 8⟩, teGoederTrouw := false, onderbrekingen := os }; let twee (van : Dag) : Bezitsfase := { van, teGoederTrouw := false }
    let na (fasen : List Bezitsfase) (op : Datum) := (art3_105_verkrijgers fasen op.nr).map (·.van); let terug (op : Datum) : Bezitsonderbreking := { verlorenOp := weg, terugOp := some op.nr }; let in2025 := Datum.nr ⟨2025, 6, 1⟩
    na [een [terug ⟨2024, 12, 1⟩], twee weg] ⟨2026, 1, 1⟩ = [Datum.nr ⟨2004, 2, 8⟩] ∧ na [een [terug ⟨2025, 2, 1⟩], twee weg] ⟨2026, 1, 1⟩ = [weg] ∧
    na [een [{ verlorenOp := weg }], twee in2025] ⟨2045, 6, 1⟩ = [] ∧ na [een [{ verlorenOp := weg }], twee in2025] ⟨2045, 6, 2⟩ = [in2025] ∧ na [een [], twee in2025] ⟨2045, 6, 2⟩ = [Datum.nr ⟨2004, 2, 8⟩, in2025] ∧
    na [een [], twee (Datum.nr ⟨2024, 2, 8⟩)] ⟨2024, 2, 9⟩ = [Datum.nr ⟨2024, 2, 8⟩] ∧
    art3_105_verkrijgers [een [], twee weg] (Datum.nr ⟨2060, 1, 1⟩) (fun d => if d = Datum.nr ⟨2004, 2, 8⟩ then none else some (termijnEinde d 20)) = [] ∧
    (let neemt := Datum.nr ⟨2014, 2, 8⟩; let kwijt := Datum.nr ⟨2014, 9, 1⟩; let weer := Datum.nr ⟨2015, 1, 1⟩;
      na [een [{ verlorenOp := neemt, terugOp := some kwijt }, { verlorenOp := weer }], { twee neemt with onderbrekingen := [{ verlorenOp := kwijt, terugOp := some weer }] }] ⟨2024, 2, 9⟩ = [weer]) := by decide +kernel

/-- **Ook een valse erfgenaam die beter weet, wacht tot de vordering van de echte erfgenaam is verjaard** (art. 3:100 met 3:105). Overlijden en bezit op 8 februari 2004: eigenaar op 9 februari 2024. Erkent hij in 2023 het recht van de ander, dan pas na 1 juni 2028, en als hij het huis in 2026 kwijtraakt nooit. Nam hij het huis pas in 2010 in bezit, dan duurt het tot 2030. -/
theorem art3_100_kwadeTrouw : let dood := Datum.nr ⟨2004, 2, 8⟩; let na (os : List Bezitsonderbreking) (ss : List Stuiting) (op : Datum) := !(art3_105_verkrijgers [{ van := dood, teGoederTrouw := false, onderbrekingen := os }] op.nr (art3_100_einde dood ss [])).isEmpty; let erkend := stuitingenVan false [(Datum.nr ⟨2023, 6, 1⟩, .erkenning)]
    na [] [] ⟨2024, 2, 8⟩ = false ∧ na [] [] ⟨2024, 2, 9⟩ = true ∧ na [] erkend ⟨2028, 6, 1⟩ = false ∧ na [] erkend ⟨2028, 6, 2⟩ = true ∧ na [{ verlorenOp := Datum.nr ⟨2026, 1, 1⟩ }] erkend ⟨2028, 6, 2⟩ = false ∧
    art3_100_einde dood [] [] (Datum.nr ⟨2010, 2, 8⟩) = some (Datum.nr ⟨2030, 2, 8⟩) := by decide +kernel

/-- **Een huurder wordt nooit eigenaar door verjaring, hoe lang hij er ook woont**: hij houdt voor een ander en bezit dus niet (art. 3:111). -/
theorem art3_105_huurder (l : Option Dag) (f : Bezitsfase) (a : Bool) (op : Dag) : art3_105_verkrijgt l (Houdfeiten.bezit { begonnenAlsHouder := true } f a) op = false := by
  cases l <;> simp [art3_105_verkrijgt, Houdfeiten.bezit, Houdfeiten.begonVoorAnder, bezitNaVerandering, bezitsperioden]

/-- **Spreekt de huurder het recht van de verhuurder tegen, dan tellen zijn jaren als huurder niet mee** (art. 3:111 met 3:105). Huur sinds 8 februari 2004, tegenspraak op 1 maart 2020: in 2024 is hij geen eigenaar, op 2 maart 2040 wel. Een verlies van voor de tegenspraak doet er niet toe, een verlies op die dag wel. Wie nooit huurde, is het in 2024 wel, en van wie vaststaat dat hij voor een ander houdt, niet.
Koopt hij het huis in 2020 te goeder trouw van een verhuurder die het zelf sinds 2014 te goeder trouw bezat, dan zet hij diens verjaring voort (art. 3:102 lid 2). -/
theorem art3_105_tegenspraak : let f : Bezitsfase := { van := Datum.nr ⟨2004, 2, 8⟩, teGoederTrouw := false }; let op2020 := Datum.nr ⟨2020, 3, 1⟩; let na (h : Houdfeiten) (f : Bezitsfase) (op : Datum) := !(art3_105_verkrijgers (h.bezit f true) op.nr).isEmpty
    let tegen : Houdfeiten := { begonnenAlsHouder := true, veranderingen := [(op2020, .tegenspraak)] }; let koop : Houdfeiten := { begonnenAlsHouder := true, veranderingen := [(op2020, .handelingVanDieAnder true)] }
    na tegen f ⟨2024, 2, 9⟩ = false ∧ na tegen f ⟨2040, 3, 1⟩ = false ∧ na tegen f ⟨2040, 3, 2⟩ = true ∧ na {} f ⟨2024, 2, 9⟩ = true ∧ na { bewezenVoorAnder := true } f ⟨2024, 2, 9⟩ = false ∧
    na tegen { f with onderbrekingen := [{ verlorenOp := op2020 - 1 }] } ⟨2040, 3, 2⟩ = true ∧ na tegen { f with onderbrekingen := [{ verlorenOp := op2020 }] } ⟨2040, 3, 2⟩ = false ∧
    na { tegen with begonnenAlsHouder := false, rechtsverhoudingTotHoudenVoorAnder := true } f ⟨2024, 2, 9⟩ = false ∧
    art3_99_laatsteDag voorbeeldGrond ({ van := Datum.nr ⟨2014, 2, 8⟩ } :: koop.bezit { f with teGoederTrouw := true } true) = some (Datum.nr ⟨2024, 2, 8⟩) := by decide +kernel

/-- **Wie na twintig jaar bezit weer voor een ander gaat houden, blijft eigenaar** (art. 3:105 met 3:111): de verkrijging was al voltooid. Tegenspraak op 1 januari 2000, weer houder in 2021 of op 2 januari 2020: verkregen. Weer houder op de laatste dag, 1 januari 2020: niet.
Spreekt hij de ander in 2012 opnieuw tegen, dan begint hij opnieuw als de ander intussen rechthebbende was. Was die dat niet, dan had de echte rechthebbende het goed nooit terug, en loopt diens termijn sinds 2000 door. Staat voor de dag waarop hij weer houder werd ook een verlies aan een derde vermeld, dan telt dat hij weer houder werd. -/
theorem art3_105_weerHouder : let begin_ := Datum.nr ⟨2000, 1, 1⟩; let laatste := Datum.nr ⟨2020, 1, 1⟩; let f : Bezitsfase := { van := begin_ - 900, teGoederTrouw := false }
    let bezit (f : Bezitsfase) (rechthebbende : Bool) (later : List (Dag × Titelverandering)) := ({ begonnenAlsHouder := true, veranderingen := (begin_, .tegenspraak) :: later } : Houdfeiten).bezit f rechthebbende
    let na (fasen : List Bezitsfase) (op : Datum) := (art3_105_verkrijgers fasen op.nr).map (·.van); let weer (op : Dag) : Dag × Titelverandering := (op, .handelingVanDieAnder false); let in2012 := Datum.nr ⟨2012, 1, 1⟩; let opnieuw := [weer (Datum.nr ⟨2010, 1, 1⟩), (in2012, .tegenspraak)]
    na (bezit f true [weer (Datum.nr ⟨2021, 1, 1⟩)]) ⟨2022, 1, 1⟩ = [begin_] ∧ na (bezit f true [weer (laatste + 1)]) ⟨2022, 1, 1⟩ = [begin_] ∧ na (bezit f true [weer laatste]) ⟨2022, 1, 1⟩ = [] ∧
    na (bezit { f with onderbrekingen := [{ verlorenOp := Datum.nr ⟨2010, 1, 1⟩ }] } true opnieuw) ⟨2020, 1, 2⟩ = [] ∧
    na (bezit f true opnieuw) ⟨2020, 1, 2⟩ = [] ∧ na (bezit f true opnieuw) ⟨2032, 1, 2⟩ = [in2012] ∧ na (bezit f false opnieuw) ⟨2020, 1, 2⟩ = [in2012] := by decide +kernel

/-- **Een dief die de eigenaar erkent en van die gaat huren, wordt geen eigenaar** (art. 3:105 met 3:107 lid 1 en 3:111). Bezit sinds 1 januari 2000, huur vanaf 1 januari 2010: in 2020 verkrijgt hij niets. Was hij al twintig jaar bezitter, dan blijft hij eigenaar. -/
theorem art3_105_diefWordtHuurder : let begin_ := Datum.nr ⟨2000, 1, 1⟩; let na (huurt : Datum) (op : Datum) := (art3_105_verkrijgers (({ veranderingen := [(huurt.nr, .handelingVanDieAnder false)] } : Houdfeiten).bezit { van := begin_, teGoederTrouw := false } true) op.nr).map (·.van)
    na ⟨2010, 1, 1⟩ ⟨2020, 1, 2⟩ = [] ∧ na ⟨2010, 1, 1⟩ ⟨2050, 1, 1⟩ = [] ∧ na ⟨2020, 1, 1⟩ ⟨2050, 1, 1⟩ = [] ∧ na ⟨2020, 1, 2⟩ ⟨2050, 1, 1⟩ = [begin_] := by decide +kernel

/-- **Goede trouw bij de koop helpt niet bij een latere tegenspraak** (art. 3:99 met 3:111 en 3:118). Een huurder koopt het huis op 1 januari 2000, wordt in 2005 weer houder en spreekt de ander in 2010 tegen. Weet hij dan beter, dan geldt art. 3:99 niet; was hij alleen in 2000 te kwader trouw, dan verkrijgt hij na 1 januari 2020.
Wie meteen bezat, begint met de goede trouw van `f`. -/
theorem art3_99_goedeTrouwPerVerandering : let in2010 := Datum.nr ⟨2010, 1, 1⟩; let na (h : Houdfeiten) (f : Bezitsfase) := art3_99_laatsteDag voorbeeldGrond (h.bezit f true)
    let huurder (koop tegen : Bool) : Houdfeiten := { begonnenAlsHouder := true, veranderingen := [(Datum.nr ⟨2000, 1, 1⟩, .handelingVanDieAnder true koop), (Datum.nr ⟨2005, 1, 1⟩, .handelingVanDieAnder false), (in2010, .tegenspraak tegen)] }
    let f (goed : Bool) : Bezitsfase := { van := Datum.nr ⟨1990, 1, 1⟩, teGoederTrouw := goed }
    na (huurder true false) (f true) = none ∧ na (huurder false true) (f false) = some (Datum.nr ⟨2020, 1, 1⟩) ∧
    na {} (f true) = some (Datum.nr ⟨2000, 1, 1⟩) ∧ na {} (f false) = none := by decide +kernel

/-- **Kreeg de rechthebbende het goed terug, dan begint de termijn opnieuw, ook als het eerst nog bij een derde was** (art. 3:105 met 3:314 lid 2). Tegenspraak in 2000, een derde neemt het goed in 2009, in 2010 houdt hij het weer voor de ander en in 2012 spreekt hij opnieuw tegen: na 1 januari 2032 is het van hem, niet in 2022.
Was die ander geen rechthebbende, dan loopt de termijn sinds 2000 door. En wie het goed na jaren zelf van de derde terugkreeg en daarna de twintig jaar volmaakte, is eigenaar, ook al ging hij later voor de ander houden. -/
theorem art3_105_terugNaDerde : let in2012 := Datum.nr ⟨2012, 1, 1⟩; let h : Houdfeiten := { begonnenAlsHouder := true, veranderingen := [(Datum.nr ⟨2000, 1, 1⟩, .tegenspraak), (Datum.nr ⟨2010, 1, 1⟩, .handelingVanDieAnder false), (in2012, .tegenspraak)] }
    let na (rechthebbende : Bool) (op : Datum) := (art3_105_verkrijgers (h.bezit { van := 0, onderbrekingen := [{ verlorenOp := Datum.nr ⟨2009, 1, 1⟩ }] } rechthebbende) op.nr).map (·.van)
    na true ⟨2022, 1, 1⟩ = [] ∧ na true ⟨2032, 1, 1⟩ = [] ∧ na true ⟨2032, 1, 2⟩ = [in2012] ∧ na false ⟨2022, 1, 1⟩ = [in2012] ∧
    (let h : Houdfeiten := { begonnenAlsHouder := true, veranderingen := [(Datum.nr ⟨2000, 1, 1⟩, .tegenspraak), (Datum.nr ⟨2021, 1, 1⟩, .handelingVanDieAnder false)] };
      (art3_105_verkrijgers (h.bezit { van := 0, onderbrekingen := [{ verlorenOp := Datum.nr ⟨2003, 1, 1⟩, terugOp := some (Datum.nr ⟨2006, 1, 1⟩) }] } true) (Datum.nr ⟨2022, 1, 1⟩)).map (·.van)) = [Datum.nr ⟨2006, 1, 1⟩] := by decide +kernel

/-- Art. 3:106: is de vordering van een beperkt gerechtigde tegen de hoofdgerechtigde tot opheffing van een strijdige toestand op dag `op` verjaard, dan is zijn recht teniet voor zover die toestand de uitoefening belette. Is zijn eis toegewezen, dan telt de verjaring van de tenuitvoerlegging (art. 3:104 lid 2). Delen in willekeurige eenheden. -/
@[artikel "3:106"]
def art3_106_resterend (omvangRecht belet : Nat) (aanspraak : Bezitsaanspraak) (op : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Nat :=
  if isVerjaard (aanspraak.laatsteDag stuitingen verlengingen) op then omvangRecht - belet else omvangRecht

/-- **Laat de buurman een muur over een deel van het pad twintig jaar staan, dan is het recht van overpad daar weg, en voor de rest niet** (art. 3:106). Een pad van vier meter, een meter versperd sinds 1 maart 2004. Een erkenning in 2023 geeft vijf jaar erbij, en met een vonnis van 1 maart 2010 zijn het twintig jaar vanaf dat vonnis. -/
theorem art3_106_overpad : let muur := Datum.nr ⟨2004, 3, 1⟩; let v := Bezitsaanspraak.vordering (.algemeen muur); let vonnis := Bezitsaanspraak.toegewezen { uitspraak := Datum.nr ⟨2010, 3, 1⟩ }; let na := Datum.nr ⟨2024, 3, 2⟩
    art3_106_resterend 4 1 v (Datum.nr ⟨2024, 3, 1⟩) = 4 ∧ art3_106_resterend 4 1 v na = 3 ∧ art3_106_resterend 4 1 v na (stuitingenVan false [(Datum.nr ⟨2023, 3, 1⟩, .erkenning)]) = 4 ∧
    art3_106_resterend 4 1 vonnis (Datum.nr ⟨2030, 3, 1⟩) = 4 ∧ art3_106_resterend 4 1 vonnis (Datum.nr ⟨2030, 3, 2⟩) = 3 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
