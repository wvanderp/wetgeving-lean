import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.OpenbareVoorbereiding
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Indiening
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Verwijzing

/-!
# Awb, afdeling 3.4a en 3.5 (art. 3:19–3:29): samenhangende besluiten

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 3:19 is afdeling 3.4a (informatie), art. 3:20–3:29 is afdeling 3.5 (coördinatie). `O` zijn de bestuursorganen.
Alle dagen lopen op de echte kalender; de Algemene termijnenwet is al verwerkt.

Tegen het coördinatiebesluit (art. 3:20 onder b) en de besluiten van art. 3:21 lid 3 en 3:25 lid 1 onder h staat geen
beroep open (art. 8:4 lid 1 onder e, in `H08/Bevoegdheid.lean`).
-/

namespace Wetgeving.Awb

open Wetgeving.AlgemeneTermijnenwet (einddag Termijnduur)
open Wetgeving.Kalender (datumVan)

/-! ## Afdeling 3.4a: informatie -/

/-- Een ander besluit dat voor de activiteit van de aanvrager van belang kan zijn, en wat hem daarover is gemeld. -/
@[artikel "3:19"]
structure Art3_19_AnderBesluit where
  /-- Lid 1: het besluit wordt op aanvraag genomen. -/
  opAanvraag : Bool
  /-- Lid 1: het bestuursorgaan kan redelijkerwijs aannemen dat het nodig is voor de activiteit. -/
  aannemelijkNodig : Bool
  /-- Lid 2 onder a: naam en adres van het bevoegde bestuursorgaan zijn vermeld. -/
  orgaanVermeld : Bool := false
  /-- Lid 2 onder b: het wettelijk voorschrift is vermeld. -/
  grondslagVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:19 lid 1 en 2: over elk ander besluit dat waarschijnlijk nodig is, heeft de aanvrager een volledige
kennisgeving gekregen. `activiteit`: er is een besluit nodig om een activiteit te mogen verrichten, of een besluit over
een financiële aanspraak daarvoor.

Het bestuursorgaan "bevordert" de kennisgeving. Dit is de strenge lezing, waarin het resultaat telt; volgens een ruimere
lezing is een redelijke inspanning genoeg. -/
@[artikel "3:19" 1, artikel "3:19" 2]
def art3_19_voldaan (activiteit : Bool) (andere : List Art3_19_AnderBesluit) : Bool :=
  !activiteit || andere.all fun b =>
    !(b.opAanvraag && b.aannemelijkNodig) || (b.orgaanVermeld && b.grondslagVermeld)

/-! ## Toepassing van afdeling 3.5 -/

/-- Art. 3:20: waardoor afdeling 3.5 van toepassing is. -/
@[artikel "3:20"]
inductive Art3_20_Grondslag (O : Type) where
  /-- a -/
  | wettelijkVoorschrift
  /-- b: een coördinatiebesluit van deze bestuursorganen. -/
  | coordinatiebesluit (genomenDoor : List O)
  deriving DecidableEq, Repr

/-- Een gecoördineerde voorbereiding. -/
@[artikel "3:20", artikel "3:21"]
structure Coordinatie (O : Type) where
  /-- Per te coördineren besluit het bevoegde bestuursorgaan. -/
  bevoegden : List O
  grondslag : Art3_20_Grondslag O
  /-- Art. 3:21 lid 1: het aangewezen coördinerend bestuursorgaan. -/
  coordinerend : O
  /-- Art. 3:21 lid 2: dat orgaan stemt met zijn aanwijzing in. -/
  instemming : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:20: een wettelijk voorschrift, of een coördinatiebesluit van alle bestuursorganen die tot de besluiten bevoegd
zijn. -/
@[artikel "3:20"]
def Coordinatie.grondslagGeldig {O : Type} [DecidableEq O] (c : Coordinatie O) : Bool :=
  match c.grondslag with
  | .wettelijkVoorschrift => true
  | .coordinatiebesluit door => c.bevoegden.all (door.contains ·)

/-- Art. 3:21 lid 1 en 2: de aanwijzing is geldig. Is het orgaan in een coördinatiebesluit aangewezen en niet tot elk van
de besluiten bevoegd, dan moet het instemmen. Aanwijzing bij wettelijk voorschrift vraagt geen instemming. -/
@[artikel "3:21" 1, artikel "3:21" 2]
def Coordinatie.aanwijzingGeldig {O : Type} [DecidableEq O] (c : Coordinatie O) : Bool :=
  match c.grondslag with
  | .wettelijkVoorschrift => true
  | .coordinatiebesluit _ => c.bevoegden.all (· == c.coordinerend) || c.instemming

/-- Zijn verschillende organen bevoegd, dan is bij een coördinatiebesluit altijd instemming nodig, ook als het aangewezen
orgaan zelf een van de besluiten neemt. -/
theorem art3_21_lid2_verschillendeOrganen {O : Type} [DecidableEq O] (c : Coordinatie O) (door : List O) (o : O)
    (hg : c.grondslag = .coordinatiebesluit door) (ho : o ∈ c.bevoegden) (hne : o ≠ c.coordinerend) :
    c.aanwijzingGeldig = c.instemming := by
  have : c.bevoegden.all (· == c.coordinerend) = false := by
    rw [List.all_eq_false]; exact ⟨o, ho, by simpa using hne⟩
  simp [Coordinatie.aanwijzingGeldig, hg, this]

/-- Art. 3:21 lid 3: het coördinerend bestuursorgaan kan een besluit buiten de afdeling houden als redelijkerwijs geen
versnelling in betekenende mate en ook geen andere aanmerkelijke voordelen te verwachten zijn. -/
@[artikel "3:21" 3]
def art3_21_lid3_magUitzonderen (versnellingTeVerwachten andereVoordelen : Bool) : Bool :=
  !(versnellingTeVerwachten || andereVoordelen)

/-- Art. 3:21 lid 3: de afdeling geldt voor een besluit niet, niet verder of pas later. -/
@[artikel "3:21" 3]
inductive Art3_21_Uitzondering where
  | niet
  | nietVerder (vanaf : Dag)
  | later (vanaf : Dag)
  deriving DecidableEq, Repr

/-- Art. 3:20 en 3:21: geldt afdeling 3.5 op dag `nu` voor een besluit? `u` is het besluit van lid 3, als dat is genomen;
of het genomen mocht worden, zegt `art3_21_lid3_magUitzonderen`. -/
@[artikel "3:20", artikel "3:21" 3]
def afdeling3_5_geldt {O : Type} [DecidableEq O] (c : Coordinatie O) (u : Option Art3_21_Uitzondering)
    (nu : Dag) : Bool :=
  c.grondslagGeldig && c.aanwijzingGeldig &&
    match u with
    | none => true
    | some .niet => false
    | some (.nietVerder d) => decide (nu < d)
    | some (.later d) => decide (d ≤ nu)

/-- Art. 3:22: hoe de bestuursorganen samenwerken. -/
@[artikel "3:22" 1, artikel "3:22" 2]
structure Art3_22_Samenwerking where
  /-- Lid 1: het coördinerend bestuursorgaan bevordert een doelmatige en samenhangende voorbereiding. -/
  voorbereidingBevorderd : Bool
  /-- Lid 1: per bevoegd orgaan: het houdt rekening met de samenhang tussen de aanvragen en tussen de besluiten. -/
  samenhangBetrokken : List Bool
  /-- Lid 2: per bevoegd orgaan: het verleent de nodige medewerking. -/
  medewerking : List Bool
  deriving DecidableEq, Repr

/-- Art. 3:22 lid 1 en 2. Of aan de onderdelen is voldaan, is telkens een open norm. -/
@[artikel "3:22" 1, artikel "3:22" 2]
def art3_22_voldaan (s : Art3_22_Samenwerking) : Bool :=
  s.voorbereidingBevorderd && s.samenhangBetrokken.all id && s.medewerking.all id

/-! ## Aanvragen en beslistermijn -/

/-- Een aanvraag bij het coördinerend bestuursorgaan (art. 3:23). -/
@[artikel "3:23"]
structure Art3_23_Aanvraag where
  ingediend : Dag
  /-- Bij verzending per post kan dit later zijn dan `ingediend`. -/
  ontvangen : Dag
  /-- Lid 3, slot: het coördinerend bestuursorgaan betrekt de aanvraag ook als zij te laat is. -/
  tochBetrokken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:23 lid 1: de laatste dag om een aanvraag in te dienen: zes weken na ontvangst van de eerste, tenzij het
coördinerend bestuursorgaan een andere termijn bepaalt (`anders`, de laatste dag daarvan). -/
@[artikel "3:23" 1]
def art3_23_lid1_laatsteDag (aanvragen : List Art3_23_Aanvraag) (anders : Option Dag := none) : Option Dag :=
  match anders with
  | some d => some d
  | none => (aanvragen.map (·.ontvangen)).min?.bind (einddag · (.weken 6))

/-- Art. 3:23 lid 3: de aanvragen die in de gecoördineerde voorbereiding meedoen. -/
@[artikel "3:23" 3]
def art3_23_lid3_betrokken (aanvragen : List Art3_23_Aanvraag) (anders : Option Dag := none) :
    List Art3_23_Aanvraag :=
  aanvragen.filter fun a => a.tochBetrokken || (art3_23_lid1_laatsteDag aanvragen anders).any (a.ingediend ≤ ·)

/-- Art. 3:23 lid 2 en 3:27 lid 1, tweede zin: het coördinerend bestuursorgaan zendt terstond een afschrift aan de
bevoegde organen. Aan zichzelf hoeft het niets te zenden. -/
@[artikel "3:23" 2, artikel "3:27" 1]
def art3_23_lid2_afschriften {O : Type} [DecidableEq O] (c : Coordinatie O) (terstondGezondenAan : List O) : Bool :=
  c.bevoegden.all fun o => o == c.coordinerend || terstondGezondenAan.contains o

/-- Art. 3:23 lid 4: de aanvraag wordt niet behandeld, omdat een wettelijk voorschrift dat bepaalt zolang de aanvraag om
het andere besluit ontbreekt. -/
@[artikel "3:23" 4]
def art3_23_lid4_nietBehandelen (voorschriftBepaaltDit andereAanvraagIngediend : Bool) : Bool :=
  voorschriftBepaaltDit && !andereAanvraagIngediend

/-- Art. 3:23 lid 5: het coördinerend bestuursorgaan mag zelf, ook namens een ander betrokken orgaan, een besluit
aanvragen dat een besluit van hemzelf uitvoert. `uitvoeringVan`: wie het uit te voeren besluit nam, als dat er is. -/
@[artikel "3:23" 5]
def art3_23_lid5_magAanvragen {O : Type} [DecidableEq O] (c : Coordinatie O) (uitvoeringVan : Option O) : Bool :=
  uitvoeringVan == some c.coordinerend

/-- Art. 3:24: de eerste dag van de beslistermijn van alle besluiten: de dag waarop de laatste aanvraag is ontvangen.
Laat weg wat volgens art. 3:23 lid 4 niet wordt behandeld.

Gekozen lezing: een aanvraag die volgens art. 3:23 lid 3 buiten de coördinatie valt, telt niet als laatste aanvraag. De
tekst zegt dat niet uitdrukkelijk; anders zou een te late aanvraag alle andere besluiten vertragen. -/
@[artikel "3:24"]
def art3_24_eersteDag (aanvragen : List Art3_23_Aanvraag) (anders : Option Dag := none) : Option Dag :=
  ((art3_23_lid3_betrokken aanvragen anders).map (·.ontvangen)).max?

/-- Art. 3:24: de laatste dag om te beslissen bij een beslistermijn van deze duur. De dag van ontvangst telt zelf mee, dus
de termijn begint op de dag na `eersteDag - 1`, net als bij art. 3:16. -/
@[artikel "3:24"]
def art3_24_uitersteDag (aanvragen : List Art3_23_Aanvraag) (duur : Termijnduur) (anders : Option Dag := none) :
    Option Dag :=
  (art3_24_eersteDag aanvragen anders).bind fun d => einddag (d - 1) duur

/-! ## Voorbereiding -/

/-- De onderdelen van art. 3:25 lid 1. -/
@[artikel "3:25" 1]
inductive Art3_25_Onderdeel where
  /-- De terinzageleggingen van art. 3:11, 3:14 en 3:44 lid 1 onder a zijn in ieder geval bij het coördinerend
  bestuursorgaan. -/
  | a
  /-- Mondelinge zienswijzen kunnen over alle ontwerpbesluiten samen worden gegeven. -/
  | b
  /-- Zienswijzen gaan naar het coördinerend bestuursorgaan. -/
  | c
  /-- Staat één ontwerp voor een ieder open, dan staan alle ontwerpen dat; zie `art3_25_d_magZienswijze`. -/
  | d
  /-- Geen zienswijzen over een onderliggend besluit buiten de coördinatie; zie `art3_25_e_onderwerpToegestaan`. -/
  | e
  /-- Het coördinerend bestuursorgaan geeft gelegenheid om op zienswijzen te reageren. -/
  | f
  /-- Het coördinerend bestuursorgaan doet de mededelingen, kennisgevingen en toezendingen van afdeling 3.4 en 3.6. -/
  | g
  /-- Eén beslistermijn; zie `art3_25_h_uitersteDag`. -/
  | h
  /-- De terinzagelegging door het coördinerend bestuursorgaan bepaalt het begin van de beroepstermijn; zie
  `art3_25_i_laatsteDagBeroep`. -/
  | i
  deriving DecidableEq, Repr

/-- Art. 3:25 lid 1, aanhef: geldt afdeling 3.4 voor één van de besluiten, dan voor alle. -/
@[artikel "3:25" 1]
def art3_25_afdeling3_4 (perBesluit : List Bool) : Bool := perBesluit.any id

/-- Art. 3:25 lid 1 en 2: zonder afdeling 3.4 gelden alleen de onderdelen b tot en met h, zo nodig overeenkomstig. -/
@[artikel "3:25" 1, artikel "3:25" 2]
def Art3_25_Onderdeel.geldt (afdeling3_4 : Bool) : Art3_25_Onderdeel → Bool
  | .a | .i => afdeling3_4
  | _ => true

/-- Art. 3:25: elk onderdeel dat geldt, is nageleefd. -/
@[artikel "3:25" 1, artikel "3:25" 2]
def art3_25_voldaan (perBesluit : List Bool) (nageleefd : Art3_25_Onderdeel → Bool) : Bool :=
  [Art3_25_Onderdeel.a, .b, .c, .d, .e, .f, .g, .h, .i].all fun o =>
    !o.geldt (art3_25_afdeling3_4 perBesluit) || nageleefd o

/-- Eén besluit met afdeling 3.4 is genoeg om voor alle gecoördineerde besluiten een beschikking van rechtswege uit te
sluiten (art. 3:10 lid 4), ook waar een wettelijk voorschrift die voor een afzonderlijk besluit wel regelt. -/
theorem art3_25_nooitVanRechtswege (perBesluit : List Bool) (h : true ∈ perBesluit) (aangewezen : Bool)
    (uiterste nu : Dag) (b : Option Dag) :
    art4_20b_beschikking (art3_10_lid4_fictie aangewezen (art3_25_afdeling3_4 perBesluit)) uiterste nu b = none := by
  have : art3_25_afdeling3_4 perBesluit = true := List.any_eq_true.2 ⟨true, h, rfl⟩
  rw [this]; exact art3_10_lid4_nooitVanRechtswege aangewezen uiterste nu b

/-- Art. 3:25 lid 1 onder d, met art. 3:15: `openVoorIeder` zegt per ontwerpbesluit of een ieder een zienswijze kan
geven. -/
@[artikel "3:25" 1]
def art3_25_d_magZienswijze (belanghebbende : Bool) (openVoorIeder : List Bool) : Bool :=
  art3_15_magZienswijze belanghebbende (openVoorIeder.any id)

/-- Art. 3:25 lid 1 onder e: voert een ontwerpbesluit een ander besluit uit dat niet in de coördinatie zit, dan kan een
zienswijze daar niet over gaan. -/
@[artikel "3:25" 1]
def art3_25_e_onderwerpToegestaan (overOnderliggendBesluit onderliggendGecoordineerd : Bool) : Bool :=
  !overOnderliggendBesluit || onderliggendGecoordineerd

/-- Art. 3:25 lid 1 onder h: de laatste dag om de besluiten te nemen. `bepaald` is de laatste dag die het coördinerend
bestuursorgaan stelt. `eigen` zijn de uiterste dagen die voor de besluiten afzonderlijk gelden, gerekend vanaf het begin
van art. 3:24; de laatste daarvan is de bovengrens. Bepaalt het coördinerend bestuursorgaan niets, dan geldt hier die
bovengrens. Volgens een andere lezing houdt elk besluit dan zijn eigen termijn. -/
@[artikel "3:25" 1]
def art3_25_h_uitersteDag (bepaald : Option Dag) (eigen : List Dag) : Option Dag :=
  match bepaald, eigen.max? with
  | some b, some m => some (min b m)
  | some b, none => some b
  | none, m => m

/-- Het coördinerend bestuursorgaan kan de langste termijn wel verkorten, maar niet verlengen. -/
theorem art3_25_h_bovengrens (b : Option Dag) (eigen : List Dag) (m d : Dag) (hm : eigen.max? = some m)
    (h : art3_25_h_uitersteDag b eigen = some d) : d ≤ m := by
  cases b <;> simp [art3_25_h_uitersteDag, hm] at h <;> subst h
  · exact Nat.le_refl _
  · exact Nat.min_le_right _ _

/-- Een besluit met een korte termijn mag dus wachten op het besluit met de langste. -/
example : art3_25_h_uitersteDag none [56, 180] = some 180 ∧ art3_25_h_uitersteDag (some 100) [56, 180] = some 100 := by
  decide

/-- Art. 3:25 lid 1 onder i, met art. 6:7 en 6:8 lid 1 en 4: de laatste dag om beroep in te stellen, als afdeling 3.4 is
toegepast. `terInzage` is de dag van terinzagelegging door het coördinerend bestuursorgaan.

Gekozen lezing: onderdeel i bepaalt alleen welke terinzagelegging in art. 6:8 lid 4 telt. Een besluit dat niet tot
belanghebbenden is gericht, volgt dan lid 1. Volgens een ruimere lezing begint de termijn voor alle besluiten met de
terinzagelegging, mede omdat zij voor het beroep als één besluit gelden (art. 3:28). -/
@[artikel "3:25" 1]
def art3_25_i_laatsteDagBeroep (gerichtTotBelanghebbenden : Bool) (bekendgemaakt terInzage : Dag) : Option Dag :=
  art6_8_laatsteDag (art6_8_beginpuntBeroep gerichtTotBelanghebbenden true bekendgemaakt terInzage)

/-- Vallen bekendmaking en terinzagelegging op één dag, dan maakt de lezing niet uit. -/
theorem art3_25_i_zelfdeDag (d : Dag) (g g' : Bool) :
    art3_25_i_laatsteDagBeroep g d d = art3_25_i_laatsteDagBeroep g' d d := by
  cases g <;> cases g' <;> rfl

/-! ## Bekendmaking, bezwaar en administratief beroep -/

/-- Alle dagen in de lijst zijn dezelfde. -/
def opEenDag (l : List Dag) : Bool := l.all fun d => l.head? == some d

/-- Wanneer een genomen besluit is bekendgemaakt en ter inzage gelegd (art. 3:26). -/
@[artikel "3:26"]
structure Art3_26_Besluit where
  /-- Lid 1: het bevoegde orgaan zond het zo spoedig mogelijk aan het coördinerend bestuursorgaan. -/
  spoedigToegezonden : Bool
  /-- Lid 2: de bekendmaking door het coördinerend bestuursorgaan. -/
  bekendgemaakt : Dag
  /-- Lid 2: de terinzagelegging door het coördinerend bestuursorgaan. -/
  terInzage : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:26 lid 1 en 2: de besluiten zijn tegelijk bekendgemaakt en, als afdeling 3.4 is toegepast, tegelijk ter inzage
gelegd. "Gelijktijdig" is gelezen als: op dezelfde dag, telkens voor de besluiten onderling. -/
@[artikel "3:26" 1, artikel "3:26" 2]
def art3_26_voldaan (afdeling3_4 : Bool) (l : List Art3_26_Besluit) : Bool :=
  l.all (·.spoedigToegezonden) && opEenDag (l.map (·.bekendgemaakt)) &&
    (!afdeling3_4 || (l.all (·.terInzage.isSome) && opEenDag (l.filterMap (·.terInzage))))

/-- Art. 3:27 lid 1, eerste zin: bezwaar en administratief beroep gaan, anders dan volgens art. 6:4, naar het coördinerend
bestuursorgaan. Voor beroep bij de bestuursrechter blijft art. 6:4 gelden. -/
@[artikel "3:27" 1]
def art3_27_lid1_indienenBij {O : Type} (c : Coordinatie O) (genomenDoor beroepsorgaan : O) (r : Rechtsmiddel) :
    Art1_5_GevraagdBij O :=
  match r with
  | .bezwaar | .administratiefBeroep => .bestuursorgaan c.coordinerend
  | .beroepBijBestuursrechter => art6_4_indienenBij genomenDoor beroepsorgaan r

/-- Art. 3:27 lid 2: wie wordt gehoord, kan dat over alle bestreden besluiten samen. `B` zijn de besluiten. -/
@[artikel "3:27" 2]
def art3_27_lid2_gezamenlijkHoren {B : Type} [DecidableEq B] (bestreden onderwerpVanHoorzitting : List B) : Bool :=
  bestreden.all (onderwerpVanHoorzitting.contains ·)

/-- Een beslissing op bezwaar of administratief beroep (art. 3:27 lid 3). -/
@[artikel "3:27" 3]
structure Art3_27_Beslissing where
  /-- Het bevoegde orgaan zond haar zo spoedig mogelijk aan het coördinerend bestuursorgaan. -/
  spoedigToegezonden : Bool
  bekendgemaakt : Dag
  /-- Het coördinerend bestuursorgaan deed de mededelingen van art. 7:12 lid 3 of 7:26 lid 4. -/
  mededelingenGedaan : Bool
  deriving DecidableEq, Repr

/-- Art. 3:27 lid 3. -/
@[artikel "3:27" 3]
def art3_27_lid3_voldaan (l : List Art3_27_Beslissing) : Bool :=
  l.all (fun b => b.spoedigToegezonden && b.mededelingenGedaan) && opEenDag (l.map (·.bekendgemaakt))

/-- Art. 3:27 lid 4: het coördinerend bestuursorgaan wijst een verzoek om rechtstreeks beroep in ieder geval af volgens
art. 7:1a lid 2, en ook als een bezwaarschrift tegen een van de andere besluiten zo'n verzoek niet bevat. -/
@[artikel "3:27" 4]
def art3_27_lid4_afwijzen (tegenZelfdeBesluit tegenAndereBesluiten : List Art7_1a_Bezwaarschrift) : Bool :=
  art7_1a_lid2_afwijzen tegenZelfdeBesluit || tegenAndereBesluiten.any (!·.verzoekRechtstreeksBeroep)

/-- Bevinding: een kennelijk niet-ontvankelijk bezwaar zonder verzoek staat niet aan rechtstreeks beroep in de weg als het
tegen hetzelfde besluit is gericht, maar wel als het tegen een ander gecoördineerd besluit is gericht. -/
theorem art3_27_lid4_kennelijkNietOntvankelijk :
    art3_27_lid4_afwijzen [⟨false, true⟩] [] = false ∧ art3_27_lid4_afwijzen [] [⟨false, true⟩] = true := by decide

/-! ## Beroep bij de bestuursrechter -/

/-- Art. 3:28 met art. 1:2: voor het beroep zijn de besluiten samen één besluit. Wie bij een van de besluiten
belanghebbende is, is dat dus bij het geheel. `rechtstreeks` geeft per besluit welke belangen er rechtstreeks bij
betrokken zijn. Welke beroepsgronden dan slagen, blijft buiten beschouwing. Volgens een engere lezing blijft het beroep
beperkt tot het onderdeel waarbij iemand belang heeft. -/
@[artikel "3:28"]
def art3_28_belanghebbende {B : Type} (w : Art1_2_Betrokkene B) (rechtstreeks : List (B → Prop)) : Prop :=
  art1_2_belanghebbende w fun b => ∃ r ∈ rechtstreeks, r b

theorem art3_28_belanghebbendeBijEen {B : Type} (w : Art1_2_Betrokkene B) (l : List (B → Prop)) :
    art3_28_belanghebbende w l ↔ ∃ r ∈ l, art1_2_belanghebbende w r := by
  constructor
  · rintro ⟨b, hb, r, hr, hrb⟩; exact ⟨r, hr, b, hb, hrb⟩
  · rintro ⟨r, hr, b, hb, hrb⟩; exact ⟨b, hb, r, hr, hrb⟩

/-- De gerechten die in bestuurszaken bevoegd kunnen zijn. `R` zijn de rechtsgebieden. -/
@[artikel "3:29"]
inductive Art3_29_Gerecht (R : Type) where
  | rechtbank (r : R)
  | gerechtshof (r : R)
  | afdelingBestuursrechtspraak
  | collegeVanBeroepBedrijfsleven
  | centraleRaadVanBeroep
  deriving DecidableEq, Repr

/-- Art. 3:29 lid 2 en 3: de volgorde: eerst de Afdeling bestuursrechtspraak, dan het College van Beroep voor het
bedrijfsleven, dan de Centrale Raad van Beroep. `none` als geen van de drie voor een van de besluiten bevoegd is. -/
@[artikel "3:29" 2, artikel "3:29" 3]
def art3_29_voorrang {R : Type} [DecidableEq R] (l : List (Art3_29_Gerecht R)) : Option (Art3_29_Gerecht R) :=
  [.afdelingBestuursrechtspraak, .collegeVanBeroepBedrijfsleven, .centraleRaadVanBeroep].find? (l.contains ·)

/-- Art. 3:29 lid 1 en 2: het gerecht waar beroep openstaat. `perBesluit` is het gerecht dat zonder coördinatie voor elk
besluit bevoegd zou zijn. Komt daar geen van de drie colleges in voor, dan is het de rechtbank van het rechtsgebied waar
het coördinerend bestuursorgaan zijn zetel heeft. -/
@[artikel "3:29" 1, artikel "3:29" 2]
def art3_29_beroep {R : Type} [DecidableEq R] (zetel : R) (perBesluit : List (Art3_29_Gerecht R)) :
    Art3_29_Gerecht R := (art3_29_voorrang perBesluit).getD (.rechtbank zetel)

/-- Art. 3:29 lid 3: het gerecht waar hoger beroep openstaat voor alle besluiten. `perBesluit` geeft voor elk besluit de
hogerberoepsrechter zonder coördinatie, als die er is. Bij `none` wijst lid 3 geen rechter aan. -/
@[artikel "3:29" 3]
def art3_29_lid3_hogerBeroep {R : Type} [DecidableEq R] (perBesluit : List (Option (Art3_29_Gerecht R))) :
    Option (Art3_29_Gerecht R) := art3_29_voorrang (perBesluit.filterMap id)

/-- Eén besluit waarvoor de Afdeling bevoegd is, trekt alle besluiten mee. -/
theorem art3_29_afdelingGaatVoor {R : Type} [DecidableEq R] (z : R) (l : List (Art3_29_Gerecht R))
    (h : .afdelingBestuursrechtspraak ∈ l) : art3_29_beroep z l = .afdelingBestuursrechtspraak := by
  simp [art3_29_beroep, art3_29_voorrang, h]

/-- Zijn alleen rechtbanken bevoegd, dan is het de rechtbank bij de zetel, ook als voor elk besluit een andere rechtbank
bevoegd zou zijn. -/
theorem art3_29_lid1_zetel {R : Type} [DecidableEq R] (z : R) (l : List R) :
    art3_29_beroep z (l.map .rechtbank) = .rechtbank z := by
  simp [art3_29_beroep, art3_29_voorrang]

/-- Art. 3:29 lid 4: verwijzing mag, naar het oordeel van het bevoegde gerecht, naar een gerecht dat meer geschikt is. Een
rechtbank verwijst naar een andere rechtbank, een ander gerecht naar een andere bestuursrechter. -/
@[artikel "3:29" 4]
def art3_29_lid4_magVerwijzen {R : Type} [DecidableEq R] (van naar : Art3_29_Gerecht R) (meerGeschikt : Bool) : Bool :=
  meerGeschikt && van != naar &&
    match van, naar with
    | .rechtbank _, .rechtbank _ => true
    | .rechtbank _, _ => false
    | _, _ => true

/-- Art. 3:29 lid 4, tweede zin: art. 8:13 lid 2 en 3 geldt overeenkomstig. Een partij kan om verwijzing vragen tot de
aanvang van het onderzoek ter zitting. De stukken gaan pas over als het andere gerecht instemt. -/
@[artikel "3:29" 4]
def art3_29_lid4_stukkenTerBeschikking {R : Type} [DecidableEq R] (van naar : Art3_29_Gerecht R)
    (meerGeschikt opVerzoek zittingAangevangen instemming : Bool) : Bool :=
  art8_13_lid3_stukkenTerBeschikking
    (art3_29_lid4_magVerwijzen van naar meerGeschikt && (!opVerzoek || art8_13_lid2_verzoekMogelijk zittingAangevangen))
    instemming

/-! ## Voorbeeld op de kalender -/

/-- Drie aanvragen: ontvangen op 1 februari, op 29 februari en, te laat, op 2 april 2024. -/
private def voorbeeldAanvragen : List Art3_23_Aanvraag :=
  [⟨Datum.nr ⟨2024, 2, 1⟩, Datum.nr ⟨2024, 2, 1⟩, false⟩, ⟨Datum.nr ⟨2024, 2, 28⟩, Datum.nr ⟨2024, 2, 29⟩, false⟩,
    ⟨Datum.nr ⟨2024, 4, 2⟩, Datum.nr ⟨2024, 4, 2⟩, false⟩]

set_option maxRecDepth 8000 in
/-- Aanvragen kan tot en met 14 maart. De derde aanvraag valt buiten de coördinatie, dus de beslistermijn van de andere
twee begint op 29 februari. -/
example : (art3_23_lid1_laatsteDag voorbeeldAanvragen).map datumVan = some (⟨2024, 3, 14⟩ : Datum) ∧
    (art3_24_eersteDag voorbeeldAanvragen).map datumVan = some (⟨2024, 2, 29⟩ : Datum) := by decide

set_option maxRecDepth 8000 in
/-- Bevinding: in art. 3:24 telt de dag van ontvangst mee, bij een termijn "na ontvangst" niet. Bij acht weken scheelt dat
hier een dag: 24 in plaats van 25 april 2024. -/
theorem art3_24_dagEerder :
    (art3_24_uitersteDag voorbeeldAanvragen (.weken 8)).map datumVan = some (⟨2024, 4, 24⟩ : Datum) ∧
      (einddag (Datum.nr ⟨2024, 2, 29⟩) (.weken 8)).map datumVan = some (⟨2024, 4, 25⟩ : Datum) := by decide

end Wetgeving.Awb
