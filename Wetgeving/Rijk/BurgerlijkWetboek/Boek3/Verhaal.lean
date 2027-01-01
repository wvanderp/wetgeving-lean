import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig

/-!
# Burgerlijk Wetboek Boek 3, titel 10: verhaal, voorrang en retentierecht (art. 3:276–3:295)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`verdeelOpbrengst` verdeelt een executieopbrengst over groepen schuldeisers: een groep komt pas aan de beurt als de vorige vol is betaald, en binnen een groep krijgt ieder naar evenredigheid (art. 3:277). Wie voorgaat, volgt per paar uit `Voorranggrond.gaatVoor` (art. 3:278–3:281) met de uitzonderingen
van art. 3:284–3:287 en 3:292, en uit een achterstelling bij allen (`Rangvordering.gaatVoor`). `Rangvordering.verdeling` rekent daarmee uit wat ieder krijgt, en laat daarna de achterstellingen bij bepaalde schuldeisers werken (`naAchterstelling`). De vergoeding van art. 3:282 heeft een eigen plaats en loopt apart (`art3_282_vergoeding`, en `metVergoedingen` bij de hypotheek).
Andere wetten kennen meer voorrechten en uitzonderingen, zoals het voorrecht van de fiscus; die staan hier niet. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Verhaal en gelijkheid (art. 3:276 en 3:277) -/

/-- Art. 3:276: is dit goed voor de schuldeiser bereikbaar? Alles van de schuldenaar, "tenzij de wet of een overeenkomst anders bepaalt": die kan een goed uitzonderen, en ook verhaal geven op een goed van een ander, zoals bij hypotheek voor andermans schuld (art. 3:231 lid 1). -/
@[artikel "3:276"]
def art3_276_verhaalbaar (vanSchuldenaar uitgezonderd : Bool) (ookOpGoedVanAnder : Bool := false) : Bool := if vanSchuldenaar then !uitgezonderd else ookOpGoedVanAnder

/-- **Het huis van een ouder is niet bereikbaar voor de schulden van het kind, tenzij de ouder er hypotheek voor gaf.** Van het kind zelf is alles bereikbaar wat niet is uitgezonderd. -/
theorem art3_276_ouder (u a : Bool) : art3_276_verhaalbaar false u = false ∧ art3_276_verhaalbaar false u true = true ∧ art3_276_verhaalbaar true false a = true ∧ art3_276_verhaalbaar true true a = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Wat een groep gelijke schuldeisers krijgt: alles als er genoeg is, anders naar evenredigheid (art. 3:277 lid 1). -/
@[artikel "3:277" 1]
def verdeelGroep (beschikbaar : Nat) (vorderingen : List Nat) : List Nat := if vorderingen.sum ≤ beschikbaar then vorderingen else evenredig beschikbaar vorderingen

theorem verdeelGroep_nietMeer (b : Nat) (vs : List Nat) : (verdeelGroep b vs).sum ≤ b := by
  unfold verdeelGroep; split
  · assumption
  · exact evenredig_nietMeer b vs

/-- De netto-opbrengst (na de kosten van executie) over de groepen, de hoogste rang eerst. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def verdeelOpbrengst (netto : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | g :: gs => verdeelGroep netto g :: verdeelOpbrengst (netto - g.sum) gs

private theorem verdeelGroep_vol (n : Nat) (g : List Nat) : (verdeelGroep n g).sum ≤ min n g.sum := by
  by_cases h : g.sum ≤ n
  · simp [verdeelGroep, h]
  · have := verdeelGroep_nietMeer n g; omega

/-- **Er wordt nooit meer uitgedeeld dan het goed opbracht**, hoeveel schuldeisers en rangen er ook zijn. -/
theorem art3_277_nietMeer (n : Nat) (gs : List (List Nat)) : ((verdeelOpbrengst n gs).map List.sum).sum ≤ n := by
  induction gs generalizing n with
  | nil => simp [verdeelOpbrengst]
  | cons g gs ih =>
    have h1 := verdeelGroep_vol n g
    have h2 := ih (n - g.sum)
    simp only [verdeelOpbrengst, List.map_cons, List.sum_cons]
    omega

/-- **Krijgt de hogere rang niet alles, dan krijgt de lagere niets.** -/
theorem art3_277_leeg (n : Nat) (g : List Nat) (gs : List (List Nat)) (h : n ≤ g.sum) : ((verdeelOpbrengst n (g :: gs)).tail.map List.sum).sum = 0 := by
  have := art3_277_nietMeer (n - g.sum) gs
  simp only [verdeelOpbrengst, List.tail_cons]; omega

/-- Twee gewone schuldeisers met 3000 en 1000 krijgen van 2000 ieder de helft van hun vordering. Wie het eerst vroeg, maakt niet uit. -/
theorem art3_277_evenredig : verdeelOpbrengst 2000 [[3000, 1000]] = [[1500, 500]] := by decide

/-- Een schuldeiser die alleen in zijn groep staat, krijgt wat er is, tot zijn hele vordering. -/
theorem verdeelGroep_een (b n : Nat) : verdeelGroep b [n] = [min b n] := by
  by_cases h : n ≤ b
  · simp [verdeelGroep, h]
  · have h0 : 0 < n := by omega
    simp [verdeelGroep, evenredig, h, Nat.mul_div_cancel _ h0]; omega

/-! ## Voorrechten op alle goederen (art. 3:288 en 3:289) -/

/-- De voorrechten op alle goederen, in de volgorde van art. 3:288. Of een vordering eraan voldoet, zegt `Boedelvordering.voorrecht`. -/
@[artikel "3:278" 2, artikel "3:288", artikel "3:289" 1, artikel "3:289" 2]
inductive AlgemeenVoorrecht where
  /-- a: aanvraag van het uitgesproken faillissement en vereffening buiten faillissement. -/
  | aanvraagFaillissement
  /-- b: lijkbezorging, voor zover passend bij de omstandigheden van de overledene (`art3_288_lijkbezorging`). -/
  | lijkbezorging
  /-- c: vervallen pensioentermijnen, niet ouder dan een jaar. -/
  | vervallenPensioen
  /-- d: toekomstige pensioentermijnen. -/
  | toekomstigPensioen
  /-- e: loon over dit en het vorige kalenderjaar en bedragen bij het einde van de arbeidsovereenkomst. -/
  | loon
  /-- f (sinds 1 juli 2025): uitkeringen voor verzorging en opvoeding van minderjarige kinderen en voor levensonderhoud en studie van kinderen tot 21 jaar. Anders dan bij c en e noemt de wet geen tijdvak. -/
  | kinderalimentatie
  /-- Art. 3:289: heffingen op grond van het (verlopen) EGKS-verdrag en verhogingen wegens te late betaling daarvan, met de rang van de omzetbelasting. Die rang staat in art. 21 van de Invorderingswet 1990, niet in Boek 3. -/
  | kolenEnStaal
  deriving DecidableEq, Repr

/-- De plaats in de volgorde (art. 3:281 lid 2). `none`: Boek 3 bepaalt de plaats niet. -/
@[artikel "3:281" 2, artikel "3:288", artikel "3:289" 2]
def AlgemeenVoorrecht.plaats : AlgemeenVoorrecht → Option Nat
  | .aanvraagFaillissement => some 0
  | .lijkbezorging => some 1
  | .vervallenPensioen => some 2
  | .toekomstigPensioen => some 3
  | .loon => some 4
  | .kinderalimentatie => some 5
  | .kolenEnStaal => none

vereist Invorderingswet1990 art "21" voor AlgemeenVoorrecht.plaats omdat "art. 3:289 lid 2: dezelfde rang als het voorrecht voor omzetbelasting"

/-- **De begrafenis gaat voor het pensioen en het loon, en alleen de kosten van het faillissement gaan voor de begrafenis**: de volgorde van art. 3:288 onder a tot en met f. -/
theorem art3_288_volgorde : [AlgemeenVoorrecht.aanvraagFaillissement, .lijkbezorging, .vervallenPensioen, .toekomstigPensioen, .loon, .kinderalimentatie, .kolenEnStaal].map (·.plaats) = [some 0, some 1, some 2, some 3, some 4, some 5, none] := rfl

/-- Art. 3:288 onder e: gaat het om loon over het lopende of het vorige kalenderjaar? `jaarLoon`: het jaar waarover het loon gaat, niet het jaar waarin het moest worden betaald. -/
@[artikel "3:288"]
def art3_288_loonBinnenTijdvak (jaarLoon jaarNu : Nat) : Bool := jaarLoon == jaarNu || jaarLoon + 1 == jaarNu

/-- Art. 3:288 onder c: is deze pensioentermijn "reeds vervallen" en niet ouder dan een jaar? -/
@[artikel "3:288"]
def art3_288_pensioenBinnenTijdvak (vervallenOp op : Dag) : Bool := decide (vervallenOp ≤ op) && decide (op ≤ jarenLater vervallenOp 1)

/-- **Loon van januari vorig jaar is bevoorrecht, pensioen van januari vorig jaar in februari niet meer.** Voor loon telt het kalenderjaar, voor pensioen een vol jaar. Loon van twee jaar terug of van volgend jaar valt erbuiten. -/
theorem art3_288_tijdvak : [2021, 2022, 2023, 2024, 2025].map (art3_288_loonBinnenTijdvak · 2024) = [false, false, true, true, false] ∧ art3_288_pensioenBinnenTijdvak (Datum.nr ⟨2023, 1, 25⟩) (Datum.nr ⟨2024, 2, 9⟩) = false ∧
    [Datum.nr ⟨2023, 12, 31⟩, Datum.nr ⟨2024, 1, 1⟩, Datum.nr ⟨2025, 1, 1⟩, Datum.nr ⟨2025, 1, 2⟩].map (art3_288_pensioenBinnenTijdvak (Datum.nr ⟨2024, 1, 1⟩)) = [false, true, true, false] := by decide +kernel

/-- Een vordering die onder art. 3:288 onder a, c, d of e kan vallen. Voor b: `art3_288_lijkbezorging`; voor f: `Gerechtigde.voorrecht`. -/
@[artikel "3:288"]
inductive Boedelvordering where
  /-- a: kosten van een aanvraag tot faillietverklaring; `daaropUitgesproken`: het faillissement is op deze aanvraag uitgesproken. -/
  | aanvraagFaillissement (daaropUitgesproken : Bool)
  /-- a: kosten "ter verkrijging van vereffening buiten faillissement"; `doorSchuldeiser`: een schuldeiser maakte ze. -/
  | vereffeningBuitenFaillissement (doorSchuldeiser : Bool)
  /-- c en d: een pensioentermijn die de werkgever moet betalen aan een werknemer, gewezen werknemer of nabestaande. `bestuurderInDienst`: hij is een werknemer die ook bestuurder is van de rechtspersoon bij wie hij in dienst is. -/
  | pensioen (vervaltOp : Dag) (bestuurderInDienst : Bool)
  /-- e: wat een werknemer over dit jaar in geld uit de arbeidsovereenkomst heeft te vorderen. -/
  | loon (jaar : Nat)
  /-- e: wat de werkgever verschuldigd is in verband met de beëindiging; `volgensArbeidsrecht`: op grond van de bepalingen van het BW over de arbeidsovereenkomst. -/
  | wegensBeeindiging (volgensArbeidsrecht : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:288 onder a, c, d en e: welk voorrecht heeft deze vordering op dag `op`? `none`: geen. Voor bedragen wegens beëindiging noemt de wet geen tijdvak. -/
@[artikel "3:288"]
def Boedelvordering.voorrecht (v : Boedelvordering) (op : Dag) : Option AlgemeenVoorrecht := match v with
  | .aanvraagFaillissement uitgesproken => if uitgesproken then some .aanvraagFaillissement else none
  | .vereffeningBuitenFaillissement doorSchuldeiser => if doorSchuldeiser then some .aanvraagFaillissement else none
  | .pensioen vervaltOp bestuurder =>
    if art3_288_pensioenBinnenTijdvak vervaltOp op then some .vervallenPensioen
    else if decide (op < vervaltOp) && !bestuurder then some .toekomstigPensioen else none
  | .loon jaar => if art3_288_loonBinnenTijdvak jaar (Kalender.jaarVan op) then some .loon else none
  | .wegensBeeindiging volgensArbeidsrecht => if volgensArbeidsrecht then some .loon else none

/-- **Een transitievergoeding van drie jaar geleden is nog bevoorrecht, het loon van toen niet meer.** Een afgewezen aanvraag geeft geen voorrecht. Een pensioentermijn die nog moet vervallen, valt onder d en niet onder c, maar niet voor een bestuurder; een termijn die al verviel, is ook voor hem een jaar bevoorrecht. -/
theorem art3_288_welke : let nu := Datum.nr ⟨2024, 1, 1⟩
    [Boedelvordering.wegensBeeindiging true, .wegensBeeindiging false, .loon 2021, .loon 2022, .loon 2023, .loon 2024].map (·.voorrecht nu) = [some .loon, none, none, none, some .loon, some .loon] ∧
    [Boedelvordering.aanvraagFaillissement true, .aanvraagFaillissement false, .vereffeningBuitenFaillissement true, .vereffeningBuitenFaillissement false].map (·.voorrecht nu) = [some .aanvraagFaillissement, none, some .aanvraagFaillissement, none] ∧
    [Boedelvordering.pensioen (Datum.nr ⟨2024, 6, 1⟩) false, .pensioen (nu + 1) false, .pensioen nu false, .pensioen (Datum.nr ⟨2023, 1, 1⟩) false, .pensioen (Datum.nr ⟨2022, 12, 31⟩) false].map (·.voorrecht nu) = [some .toekomstigPensioen, some .toekomstigPensioen, some .vervallenPensioen, some .vervallenPensioen, none] ∧
    [Boedelvordering.pensioen (nu + 1) true, .pensioen nu true].map (·.voorrecht nu) = [none, some .vervallenPensioen] := by decide +kernel

/-- Art. 3:288 onder b: het bevoorrechte en het gewone deel van de kosten van lijkbezorging. `passend`: wat in overeenstemming is met de omstandigheden van de overledene. -/
@[artikel "3:288"]
def art3_288_lijkbezorging (kosten passend : Nat) : Nat × Nat := (min kosten passend, kosten - passend)

/-- **Een uitvaart van 30.000 waar 8.000 past, is voor 8.000 bevoorrecht; de rest is een gewone schuld.** Samen is het altijd de hele rekening. -/
theorem art3_288_uitvaart (k p : Nat) : art3_288_lijkbezorging 30000 8000 = (8000, 22000) ∧ art3_288_lijkbezorging 5000 8000 = (5000, 0) ∧ (art3_288_lijkbezorging k p).1 + (art3_288_lijkbezorging k p).2 = k := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [art3_288_lijkbezorging]; omega

/-! ## Vergoeding voor een vervallen recht (art. 3:282) -/

/-- Wie het goed uitwint, of beslag legde (art. 3:282). -/
@[artikel "3:282" 1, artikel "3:282" 2]
inductive Uitwinner where
  | pandhouder
  | hypotheekhouder
  | beslaglegger
  deriving DecidableEq, Repr

/-- Wat iemand door een executie verliest (art. 3:282). -/
@[artikel "3:282" 1, artikel "3:282" 2]
inductive Executieverlies where
  /-- Lid 1: een beperkt recht; `waarde`: die het ten tijde van de executie zou hebben gehad als het in stand was gebleven. -/
  | beperktRecht (r : Recht) (waarde : Nat)
  /-- Lid 2: het recht van een huurkoper van een onroerende zaak, een bestanddeel daarvan of een recht daarop; `schade`: die hij door de executie lijdt. -/
  | huurkoopOnroerend (schade : Nat)
  deriving DecidableEq, Repr

/-- Art. 3:282: het bedrag van de vergoeding als er genoeg is. `nietTegen`: tegen wie hij zijn recht niet kan inroepen, zodat het vervalt; `none`: het blijft in stand, en dan is er geen vergoeding. Lid 1 geldt niet voor pand en hypotheek, lid 2 niet tegenover een pandhouder. -/
@[artikel "3:282" 1, artikel "3:282" 2]
def Executieverlies.bedrag (v : Executieverlies) (nietTegen : Option Uitwinner) : Nat := match v, nietTegen with
  | _, none => 0
  | .beperktRecht r waarde, some _ => if art3_8_beperkt r && r != .pand && r != .hypotheek then waarde else 0
  | .huurkoopOnroerend _, some .pandhouder => 0
  | .huurkoopOnroerend schade, some _ => schade

/-- Art. 3:282: wat hij krijgt, "met voorrang onmiddellijk na de vorderingen van degenen tegen wie hij zijn recht niet kan inroepen" (`voorgaand`). -/
@[artikel "3:282" 1, artikel "3:282" 2]
def art3_282_vergoeding (v : Executieverlies) (nietTegen : Option Uitwinner) (netto voorgaand : Nat) : Nat := min (netto - voorgaand) (v.bedrag nietTegen)

/-- **Een vruchtgebruik van voor de hypotheek blijft bestaan en geeft dus geen vergoeding.** Een later vruchtgebruik wel, ook tegenover een pandhouder of beslaglegger. Een tweede hypotheek, pand of huur valt niet onder lid 1. De huurkoper van een huis krijgt zijn schade bij een hypotheekhouder of beslaglegger, niet bij een pandhouder. -/
theorem art3_282_wanneer (w : Nat) : let alle : List (Option Uitwinner) := [none, some .pandhouder, some .hypotheekhouder, some .beslaglegger]
    alle.map (Executieverlies.beperktRecht .vruchtgebruik w).bedrag = [0, w, w, w] ∧ alle.map (Executieverlies.huurkoopOnroerend w).bedrag = [0, 0, w, w] ∧
    [Recht.pand, .hypotheek, .huur].map (fun r => (Executieverlies.beperktRecht r w).bedrag (some .hypotheekhouder)) = [0, 0, 0] ∧ (Executieverlies.beperktRecht .erfpacht w).bedrag (some .hypotheekhouder) = w := ⟨rfl, rfl, rfl, rfl⟩

/-- **De vruchtgebruiker met een recht van na de hypotheek krijgt alleen wat de bank overlaat, maar gaat daarin voor de gewone schuldeisers**: de verdeling met hem als eigen groep tussen bank `v` en de rest geeft hem precies de vergoeding. Van 100 krijgt de bank 60, hij 40 van zijn 50 en de rest niets. -/
theorem art3_282_naBank (n v w : Nat) (gewoon : List Nat) : let recht := Executieverlies.beperktRecht .vruchtgebruik w
    (verdeelOpbrengst n [[v], [w], gewoon]).getD 1 [] = [art3_282_vergoeding recht (some .hypotheekhouder) n v] ∧ (n ≤ v → art3_282_vergoeding recht (some .hypotheekhouder) n v = 0) ∧
    verdeelOpbrengst 100 [[60], [50], [30]] = [[60], [40], [0]] := by
  have h : (Executieverlies.beperktRecht .vruchtgebruik w).bedrag (some .hypotheekhouder) = w := rfl
  refine ⟨by simp [verdeelOpbrengst, verdeelGroep_een, art3_282_vergoeding, h], fun hn => ?_, by decide⟩
  simp only [art3_282_vergoeding]; omega

/-! ## Voorrechten op bepaalde goederen (art. 3:284–3:287) -/

/-- Een pand of hypotheek zoals een andere schuldeiser haar tegenkomt (art. 3:279, 3:284 lid 2, 3:285 lid 2, 3:287 lid 2 en 3:292). -/
@[artikel "3:279"]
structure Zekerheidsrecht where
  /-- De rang onder de pand- en hypotheekrechten op dit goed (0 is de eerste). -/
  rang : Nat
  gevestigdOp : Dag
  /-- Een pandrecht gevestigd volgens art. 3:237, zonder afgifte van de zaak of het toonderpapier. -/
  stil : Bool := false
  /-- De zaak of het toonderpapier is, al dan niet later, in de macht van de pandhouder of een derde gebracht. -/
  inMacht : Bool := false
  deriving DecidableEq, Repr

/-- Kosten die iemand voor een goed maakte (art. 3:284 lid 1). -/
@[artikel "3:284" 1]
structure Behoudskosten where
  gemaaktOp : Dag
  /-- "tot behoud" gemaakt, dus niet voor verbetering of onderhoud. -/
  totBehoud : Bool := true
  /-- Het goed is "aldus" behouden. -/
  behouden : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:284 lid 1: is de vordering bevoorrecht? -/
@[artikel "3:284" 1]
def Behoudskosten.bevoorrecht (k : Behoudskosten) : Bool := k.totBehoud && k.behouden

/-- Het recht van een derde op een goed waarvoor kosten tot behoud zijn gemaakt (art. 3:284 lid 2). -/
@[artikel "3:284" 2]
structure DerdenrechtBijBehoud where
  verkregenOp : Dag
  /-- Een pandrecht gevestigd volgens art. 3:237, zonder dat de zaak is afgegeven. -/
  stilPand : Bool := false
  /-- Bij stil pand: de zaak of het toonderpapier is in de macht van "de pandhouder of een derde" gebracht. -/
  inMachtPandhouderOfDerde : Bool := false
  /-- Verkregen volgens art. 3:90. -/
  overgedragenRoerend : Bool := false
  /-- Bij art. 3:90 lid 2: de zaak is in handen van de verkrijger gekomen; bij een derde is niet genoeg. -/
  inHandenVerkrijger : Bool := false
  /-- Art. 3:90 lid 2: de schuldeiser stemde met de vervreemding in. -/
  ingestemd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:284 lid 2: kan die derde zijn recht inroepen tegen wie op dag `kosten` het goed redde? -/
@[artikel "3:284" 2]
def DerdenrechtBijBehoud.tegenwerpbaar (d : DerdenrechtBijBehoud) (kosten : Dag) : Bool :=
  decide (kosten < d.verkregenOp) && (!d.stilPand || d.inMachtPandhouderOfDerde) && (!d.overgedragenRoerend || art3_90_lid2_werktTegenOudere d.inHandenVerkrijger d.ingestemd)

/-- Een pand of hypotheek als recht van een derde. -/
@[artikel "3:284" 2]
def Zekerheidsrecht.alsDerdenrecht (z : Zekerheidsrecht) : DerdenrechtBijBehoud := { verkregenOp := z.gevestigdOp, stilPand := z.stil, inMachtPandhouderOfDerde := z.inMacht }

/-- **Wie een zinkend schip redt, hoeft geen recht te dulden dat er al was**, ook niet van dezelfde dag. Een later recht wel. Maar een later stil pand telt alleen als de zaak uit handen is gegeven, en een koper bij wie de zaak nog bij de verkoper of een ander ligt, moet haar zelf in handen krijgen of instemming hebben. -/
theorem art3_284_redder (d : DerdenrechtBijBehoud) (k : Dag) : (d.verkregenOp ≤ k → d.tegenwerpbaar k = false) ∧ DerdenrechtBijBehoud.tegenwerpbaar { verkregenOp := k + 1 } k = true ∧
    (∀ m h i, DerdenrechtBijBehoud.tegenwerpbaar { verkregenOp := k + 1, stilPand := true, inMachtPandhouderOfDerde := m, inHandenVerkrijger := h, ingestemd := i } k = m) ∧
    (∀ m h i, DerdenrechtBijBehoud.tegenwerpbaar { verkregenOp := k + 1, overgedragenRoerend := true, inMachtPandhouderOfDerde := m, inHandenVerkrijger := h, ingestemd := i } k = (h || i)) := by
  refine ⟨fun h => ?_, by simp [DerdenrechtBijBehoud.tegenwerpbaar], fun m h i => by simp [DerdenrechtBijBehoud.tegenwerpbaar], fun m h i => by simp [DerdenrechtBijBehoud.tegenwerpbaar, art3_90_lid2_werktTegenOudere]⟩
  simp [DerdenrechtBijBehoud.tegenwerpbaar, Nat.not_lt.2 h]

/-- Art. 3:284 lid 3: gaan de kosten tot behoud boven een ander voorrecht? Ja, tenzij de vordering daarvan na het maken van de kosten ontstond. -/
@[artikel "3:284" 3]
def art3_284_bovenVoorrecht (kostenGemaakt andereVorderingOntstaan : Dag) : Bool := decide (andereVorderingOntstaan ≤ kostenGemaakt)

/-- De vordering van een aannemer of reparateur (art. 3:285). -/
@[artikel "3:285" 1]
structure Bearbeiding where
  ontstaan : Dag
  /-- Uit een overeenkomst tot aanneming van werk, wegens bearbeiding van een zaak. -/
  aannemingVanWerk : Bool := true
  /-- Het werk is "in de uitoefening van zijn bedrijf" aangenomen. -/
  inUitoefeningBedrijf : Bool := true
  /-- Hij "pleegt" persoonlijk aan de uitvoering van zulk werk deel te nemen, of een beherend vennoot of bestuurder van zijn vennootschap of rechtspersoon doet dat. Het gaat om wat hij gewoon is te doen, niet om deze ene klus. -/
  pleegtZelfMeeTeWerken : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:285 lid 1: bevoorrecht op dag `op`? Het voorrecht vervalt na twee jaar. -/
@[artikel "3:285" 1]
def Bearbeiding.bevoorrecht (b : Bearbeiding) (op : Dag) : Bool := b.aannemingVanWerk && b.inUitoefeningBedrijf && b.pleegtZelfMeeTeWerken && decide (op ≤ jarenLater b.ontstaan 2)

/-- Art. 3:285 lid 2: gaat het voorrecht, ontstaan met de vordering op dag `ontstaan`, voor dit pandrecht? Alleen voor een pand volgens art. 3:237, en niet als dat later is gevestigd én de zaak in de macht van de pandhouder of een derde is gebracht. -/
@[artikel "3:285" 2]
def art3_285_bovenPand (ontstaan : Dag) (z : Zekerheidsrecht) : Bool := z.stil && !(decide (ontstaan < z.gevestigdOp) && z.inMacht)

/-- Art. 3:286 lid 1: bijdragen van een appartementseigenaar of vruchtgebruiker van een appartementsrecht, opeisbaar geworden in dit of het vorige kalenderjaar. -/
@[artikel "3:286" 1]
def art3_286_bijdrageBevoorrecht (jaarOpeisbaar jaarNu : Nat) : Bool := jaarOpeisbaar == jaarNu || jaarOpeisbaar + 1 == jaarNu

/-- Art. 3:287 lid 1: het bevoorrechte en het gewone deel van de vordering van het slachtoffer. `polis`: wat de verzekeraar van de dader voor deze schade moet betalen; wat hij voor een ander slachtoffer betaalt, telt niet. -/
@[artikel "3:287" 1]
def art3_287_opPolis (schade polis : Nat) : Nat × Nat := (min schade polis, schade - polis)

/-- **Betaalt de verzekeraar 100 voor dit slachtoffer en 50 voor een ander, dan heeft het eerste op 100 een voorrecht**; de rest van zijn schade is een gewone vordering. -/
theorem art3_287_lid1_tweeSlachtoffers (s p : Nat) : art3_287_opPolis 130 100 = (100, 30) ∧ art3_287_opPolis 80 100 = (80, 0) ∧ (art3_287_opPolis s p).1 + (art3_287_opPolis s p).2 = s := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [art3_287_opPolis]; omega

/-- Een recht van een derde op de vordering van de dader op zijn aansprakelijkheidsverzekeraar (art. 3:287 lid 2). -/
@[artikel "3:287" 2]
inductive Polisrecht where
  /-- Het recht op afdracht van de tussenpersoon die de premie voorschoot (art. 7:936 lid 2). `toonderVoorAnder`: de verzekering is aan toonder of order gesteld en de verzekeringnemer is niet tot de uitkering gerechtigd (lid 4 onder a). -/
  | afdrachtTussenpersoon (verplichteVerzekering : Bool) (toonderVoorAnder : Bool := false)
  /-- Elk ander recht, zoals pand of beslag. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:287 lid 2: kan de derde dit recht aan het slachtoffer tegenwerpen? Alleen het recht op afdracht, en dat bestaat niet bij een verplichte aansprakelijkheidsverzekering (art. 7:936 lid 4 onder b) en niet bij een polis aan toonder of order als de verzekeringnemer niet gerechtigd is (onder a). Art. 7:936 staat in `Boek7/VerzekeringUitkering.lean`; `art7_936_en_3_287` bewijst dat de twee overeenkomen. -/
@[artikel "3:287" 2]
def Polisrecht.tegenwerpbaar : Polisrecht → Bool
  | .afdrachtTussenpersoon verplicht toonderVoorAnder => !verplicht && !toonderVoorAnder
  | .ander => false

/-- **Alleen de tussenpersoon die de premie voorschoot, gaat voor het slachtoffer**, en bij een verplichte verzekering, zoals die van een auto, ook hij niet. Ook niet bij een toonderpolis waarvan een ander dan de verzekeringnemer de uitkering krijgt. -/
theorem art3_287_tussenpersoon (v t : Bool) : (Polisrecht.afdrachtTussenpersoon v).tegenwerpbaar = !v ∧ (Polisrecht.afdrachtTussenpersoon v t).tegenwerpbaar = (!v && !t) ∧ Polisrecht.ander.tegenwerpbaar = false := by cases v <;> cases t <;> decide

/-! ## Retentierecht (art. 3:290–3:295) -/

/-- Waaruit de vordering van de retentor voortkomt (art. 3:291 lid 2). -/
@[artikel "3:291" 2]
inductive Retentiegrondslag where
  /-- Uit een overeenkomst met betrekking tot de zaak. `schuldenaarBevoegd`: de schuldenaar mocht haar sluiten; `geenRedenTotTwijfel`: de schuldeiser had geen reden om daaraan te twijfelen. -/
  | overeenkomst (schuldenaarBevoegd geenRedenTotTwijfel : Bool)
  /-- Uit iets anders, zoals zorg voor een gevonden zaak: dan geldt lid 2 niet. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:291 lid 2: werkt het retentierecht door deze grondslag ook tegen een ouder recht? -/
@[artikel "3:291" 2]
def Retentiegrondslag.tegenOuderRecht : Retentiegrondslag → Bool
  | .overeenkomst bevoegd geenTwijfel => bevoegd || geenTwijfel
  | .anders => false

/-- Een schuldeiser die een zaak onder zich houdt (art. 3:290). -/
@[artikel "3:290", artikel "3:291" 1, artikel "3:293"]
structure Retentie where
  /-- De wet geeft in dit geval het retentierecht. -/
  wettelijkGeval : Bool := true
  /-- De zaak is in zijn macht. -/
  inMacht : Bool := true
  /-- Nog onbetaald. -/
  openstaand : Nat
  /-- Art. 3:293: noodzakelijke kosten van de wettelijke zorg voor de zaak. -/
  zorgkosten : Nat := 0
  vorderingOntstaan : Dag
  inMachtSinds : Dag
  /-- Zonder opgave geldt art. 3:291 lid 2 niet. -/
  grondslag : Retentiegrondslag := .anders
  deriving DecidableEq, Repr

/-- Art. 3:290 en 3:293: mag hij de afgifte opschorten? -/
@[artikel "3:290", artikel "3:293"]
def Retentie.magOpschorten (r : Retentie) : Bool := r.wettelijkGeval && r.inMacht && decide (0 < r.openstaand + r.zorgkosten)

/-- Wie de zaak van de retentor opeist (art. 3:290 en 3:291). -/
@[artikel "3:290", artikel "3:291" 1, artikel "3:291" 2, artikel "3:291" 3]
inductive Afgifteiser where
  /-- De schuldenaar van de vordering zelf (art. 3:290), ook als hij eigenaar is. -/
  | schuldenaar
  /-- Een derde met een recht op de zaak, verkregen op deze dag. -/
  | rechthebbende (verkregen : Dag)
  /-- Lid 3: de minister met een vordering op grond van art. 6.15 Erfgoedwet. -/
  | minister
  deriving DecidableEq, Repr

/-- Art. 3:290 en 3:291: werkt het retentierecht tegen deze eiser? Tegen de schuldenaar en een later recht altijd, tegen een ouder recht alleen bij een vordering uit een overeenkomst die de schuldenaar mocht sluiten of waarbij de schuldeiser daaraan niet hoefde te twijfelen. -/
@[artikel "3:290", artikel "3:291" 1, artikel "3:291" 2, artikel "3:291" 3]
def Retentie.werktTegen (r : Retentie) : Afgifteiser → Bool
  | .schuldenaar => r.magOpschorten
  | .minister => false
  | .rechthebbende d => r.magOpschorten && ((decide (r.vorderingOntstaan < d) && decide (r.inMachtSinds < d)) || r.grondslag.tegenOuderRecht)

/-- **De garage mag de leaseauto houden tot de rekening is betaald, ook tegenover de leasemaatschappij**, als de klant de reparatie mocht laten doen of de garage daar niet aan hoefde te twijfelen. -/
theorem art3_291_leaseauto (r : Retentie) (d : Dag) (b : Bool) (h : r.magOpschorten = true) (hg : r.grondslag = .overeenkomst true b ∨ r.grondslag = .overeenkomst b true) : r.werktTegen (.rechthebbende d) = true := by
  rcases hg with hg | hg <;> simp [Retentie.werktTegen, h, hg, Retentiegrondslag.tegenOuderRecht]

/-- **Zonder overeenkomst werkt het retentierecht alleen tegen de schuldenaar en tegen rechten van daarna**: later dan de vordering én later dan het moment waarop hij de zaak kreeg. Hetzelfde geldt als de klant onbevoegd was en de garage dat kon vermoeden. Tegen de minister werkt het nooit. Vordering van dag 5, zaak sinds dag 8. -/
theorem art3_291_ouderRecht (w : Bool) : let r (g : Retentiegrondslag) : Retentie := { openstaand := 100, vorderingOntstaan := 5, inMachtSinds := 8, grondslag := g }; let omgekeerd : Retentie := { openstaand := 100, vorderingOntstaan := 8, inMachtSinds := 5 }
    [Retentiegrondslag.anders, .overeenkomst false false].all (fun g => [Afgifteiser.schuldenaar, .rechthebbende 4, .rechthebbende 8, .rechthebbende 9, .minister].map (r g).werktTegen == [true, false, false, true, false]) = true ∧
    [Afgifteiser.rechthebbende 5, .rechthebbende 8, .rechthebbende 9].map omgekeerd.werktTegen = [false, false, true] ∧ (r (.overeenkomst true w)).werktTegen (.rechthebbende 4) = true ∧ (r (.overeenkomst w true)).werktTegen (.rechthebbende 4) = true ∧ (r (.overeenkomst true w)).werktTegen .minister = false ∧
    [{ r .anders with openstaand := 0 }, { r .anders with inMacht := false }, { r .anders with wettelijkGeval := false }].all (fun x : Retentie => !x.werktTegen .schuldenaar && !x.werktTegen (.rechthebbende 9)) = true ∧ { r .anders with openstaand := 0, zorgkosten := 1 }.werktTegen .schuldenaar = true := by cases w <;> decide

vereist Erfgoedwet art "6.15" voor Afgifteiser omdat "art. 3:291 lid 3: de vordering van de minister"

/-- Art. 3:292: wat hij uit de opbrengst krijgt; zonder retentierecht niets met voorrang. `hogere`: vorderingen van wie het niet hoeft te dulden (`Voorranggrond.gaatVoor`). -/
@[artikel "3:292"]
def Retentie.uitOpbrengst (r : Retentie) (netto hogere : Nat) : Nat := if r.magOpschorten then min (netto - hogere) (r.openstaand + r.zorgkosten) else 0

/-- **Wie geen retentierecht heeft, krijgt ook geen voorrang.** Met retentierecht dekt de opbrengst, na wie hoger staat, zowel de rekening als de noodzakelijke zorgkosten. -/
theorem art3_292_opbrengst (r : Retentie) (netto hogere : Nat) :
    (r.magOpschorten = false → r.uitOpbrengst netto hogere = 0) ∧ r.uitOpbrengst hogere hogere = 0 ∧
    (r.magOpschorten = true → r.uitOpbrengst (hogere + r.openstaand + r.zorgkosten) hogere = r.openstaand + r.zorgkosten) := by
  refine ⟨fun h => by simp [Retentie.uitOpbrengst, h], by simp [Retentie.uitOpbrengst], fun h => ?_⟩
  simp only [Retentie.uitOpbrengst, h, ite_true]; omega

/-- Hoe de zaak uit zijn macht raakt (art. 3:294 en 3:295). -/
@[artikel "3:294", artikel "3:295"]
inductive Machtsverlies where
  /-- Zij komt in de macht van de schuldenaar of de rechthebbende; `terugOp`: de dag waarop hij haar uit dezelfde rechtsverhouding weer onder zich kreeg. -/
  | bijSchuldenaarOfRechthebbende (terugOp : Option Dag)
  /-- Zij komt bij een ander, zoals een dief; `terug`: hij heeft haar weer. -/
  | bijDerde (terug : Bool)
  deriving DecidableEq, Repr

/-- Blijft het retentierecht bestaan? Bij een derde wel; hij kan de zaak dan opeisen als een eigenaar (art. 3:295, `Retentie.kanOpeisen`). -/
@[artikel "3:294", artikel "3:295"]
def Machtsverlies.rechtBlijft : Machtsverlies → Bool
  | .bijSchuldenaarOfRechthebbende terugOp => terugOp.isSome
  | .bijDerde _ => true

/-- Art. 3:294: het retentierecht na het verlies. Zolang de zaak weg is, valt er geen afgifte op te schorten. Leeskeuze: na terugkeer van de schuldenaar is de zaak pas sinds die dag in zijn macht, zodat een recht dat een derde intussen kreeg, ouder is (art. 3:291 lid 2); andere lezing: het oude recht loopt door. -/
@[artikel "3:294"]
def Retentie.na (r : Retentie) : Machtsverlies → Retentie
  | .bijSchuldenaarOfRechthebbende none => { r with wettelijkGeval := false, inMacht := false }
  | .bijSchuldenaarOfRechthebbende (some dag) => { r with inMachtSinds := dag }
  | .bijDerde terug => { r with inMacht := r.inMacht && terug }

/-- **Wie de auto één keer meegeeft, is zijn pressiemiddel kwijt; wie bestolen wordt niet.** Komt de auto voor dezelfde klus terug, dan herleeft het, maar niet tegenover wie haar intussen kocht. Haalt hij haar terug bij de dief, dan werkt het ook tegen een koper van voor die dag. -/
theorem art3_294_meegegeven : let r : Retentie := { openstaand := 100, vorderingOntstaan := 5, inMachtSinds := 5 }; let na (m : Machtsverlies) := (m.rechtBlijft, (r.na m).magOpschorten, (r.na m).werktTegen (.rechthebbende 15), (r.na m).werktTegen (.rechthebbende 21))
    na (.bijSchuldenaarOfRechthebbende none) = (false, false, false, false) ∧ na (.bijSchuldenaarOfRechthebbende (some 20)) = (true, true, false, true) ∧ na (.bijDerde false) = (true, false, false, false) ∧ na (.bijDerde true) = (true, true, true, true) ∧ (r.na (.bijSchuldenaarOfRechthebbende none)).wettelijkGeval = false ∧ (r.na (.bijSchuldenaarOfRechthebbende none)).inMacht = false := by decide

/-! ## Voorrang (art. 3:277 lid 2, 3:278–3:281 en 3:283) -/

/-- Waarom een vordering voorgaat (art. 3:278 lid 1). De dag is die waarop de vordering ontstond, of waarop de kosten zijn gemaakt. Een vordering heeft hier één grond. Heeft een schuldeiser er meer, zoals een garage met een retentierecht (art. 3:292) en een voorrecht wegens bearbeiding (art. 3:285), dan mag hij per tegenstander de beste gebruiken; reken dan met elke grond (`art3_292_ookBearbeiding`). Of het voorrecht bestaat, toetsen `Behoudskosten.grond`, `Bearbeiding.grond`, `bijdragegrond` en `Boedelvordering.grond`. -/
@[artikel "3:278" 1, artikel "3:278" 2]
inductive Voorranggrond where
  /-- Art. 3:284: kosten tot behoud van het goed. -/
  | kostenBehoud (gemaaktOp : Dag)
  /-- Art. 3:292: retentierecht. -/
  | retentie (r : Retentie)
  /-- Art. 3:285: bearbeiding van een zaak. -/
  | bearbeiding (ontstaan : Dag)
  /-- Art. 3:286: bijdragen op het appartementsrecht. -/
  | bijdragen (ontstaan : Dag)
  /-- Art. 3:287: schade, op de vordering van de dader op zijn aansprakelijkheidsverzekeraar. -/
  | opVerzekering (ontstaan : Dag)
  /-- Een ander voorrecht op een bepaald goed, uit een andere bepaling (zoals art. 7:53 lid 3). -/
  | bijzonderVoorrecht (ontstaan : Dag)
  | pandOfHypotheek (z : Zekerheidsrecht)
  /-- Een voorrecht op alle goederen, met zijn plaats. -/
  | algemeenVoorrecht (plaats : Nat)
  | geen
  deriving DecidableEq, Repr

/-- Waarop een voorrecht rust (art. 3:278 lid 2). -/
@[artikel "3:278" 2]
inductive Voorrechtsbereik where
  | bepaaldGoed
  | alleGoederen
  deriving DecidableEq, Repr

/-- `none`: geen voorrecht. Pand, hypotheek en retentierecht geven wel voorrang, maar zijn geen voorrecht (art. 3:278 lid 1). -/
@[artikel "3:278" 1, artikel "3:278" 2]
def Voorranggrond.voorrechtOp : Voorranggrond → Option Voorrechtsbereik
  | .kostenBehoud _ | .bearbeiding _ | .bijdragen _ | .opVerzekering _ | .bijzonderVoorrecht _ => some .bepaaldGoed
  | .algemeenVoorrecht _ => some .alleGoederen
  | .pandOfHypotheek _ | .retentie _ | .geen => none

/-- Art. 3:278 lid 2: kan deze voorrang uit een afspraak met de schuldenaar komen? Pand en hypotheek wel (mits gevestigd), een voorrecht "alleen uit de wet", en een retentierecht alleen in de gevallen die de wet aangeeft (art. 3:290). -/
@[artikel "3:278" 2, artikel "3:290"]
def Voorranggrond.kanDoorAfspraak : Voorranggrond → Bool
  | .pandOfHypotheek _ => true
  | _ => false

/-- **Een leverancier kan geen voorrecht bedingen, wel een pandrecht.** Omlaag kan bij afspraak ook (art. 3:277 lid 2, `Rangvordering.gaatVoor`). -/
theorem art3_278_nietDoorAfspraak (g : Voorranggrond) (r : Retentie) (z : Zekerheidsrecht) : (g.voorrechtOp.isSome = true → g.kanDoorAfspraak = false) ∧ (Voorranggrond.retentie r).kanDoorAfspraak = false ∧ (Voorranggrond.pandOfHypotheek z).kanDoorAfspraak = true := by
  refine ⟨fun h => ?_, rfl, rfl⟩
  cases g <;> simp_all [Voorranggrond.voorrechtOp, Voorranggrond.kanDoorAfspraak]

/-- Een vordering tot vergoeding die met een goed samenhangt (art. 3:283). -/
@[artikel "3:283"]
inductive Goedvergoeding where
  /-- In de plaats van het goed getreden, zoals de uitkering van de brandverzekeraar. -/
  | inPlaatsVanGoed
  /-- "ter zake van waardevermindering van het goed". -/
  | waardevermindering
  /-- Iets anders, zoals smartengeld van de eigenaar. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:283: strekt dit voorrecht zich mede uit over de vergoeding? Alleen een voorrecht op een bepaald goed. -/
@[artikel "3:283"]
def Voorranggrond.ookOpVergoeding (g : Voorranggrond) (v : Goedvergoeding) : Bool := g.voorrechtOp == some .bepaaldGoed && v != .anders

/-- **Brandt de gerepareerde auto uit, dan heeft de garage een voorrecht op het verzekeringsgeld**, en na een aanrijding op de vergoeding voor de waardevermindering. Voor loon zegt art. 3:283 dat niet, maar dat voorrecht rust al op alle goederen; ook over pand en retentierecht gaat dit artikel niet. -/
theorem art3_283_uitgebrand (d : Dag) (p : Nat) (z : Zekerheidsrecht) (r : Retentie) : let alle : List Goedvergoeding := [.inPlaatsVanGoed, .waardevermindering, .anders]
    [Voorranggrond.bearbeiding d, .kostenBehoud d, .bijdragen d, .opVerzekering d, .bijzonderVoorrecht d].map (fun g => alle.map g.ookOpVergoeding) = List.replicate 5 [true, true, false] ∧
    [Voorranggrond.algemeenVoorrecht p, .pandOfHypotheek z, .retentie r, .geen].map (fun g => alle.map g.ookOpVergoeding) = List.replicate 4 [false, false, false] := ⟨rfl, rfl⟩

/-- De plaats volgens art. 3:279 tot en met 3:281, zonder de uitzonderingen; laag gaat voor. Pand en hypotheek gaan voor voorrecht, een voorrecht op een bepaald goed voor een voorrecht op alles, en die laatste gaan in de volgorde van de wet. Voorrechten op hetzelfde goed staan gelijk.
Een retentierecht staat hier naast de voorrechten op een bepaald goed: wie het niet hoeft te dulden, gaat voor. -/
@[artikel "3:279", artikel "3:280", artikel "3:281" 1, artikel "3:281" 2]
def Voorranggrond.trap : Voorranggrond → Nat × Nat
  | .pandOfHypotheek z => (0, z.rang)
  | .kostenBehoud _ | .bearbeiding _ | .bijdragen _ | .opVerzekering _ | .bijzonderVoorrecht _ => (1, 0)
  | .retentie r => if r.magOpschorten then (1, 0) else (3, 0)
  | .algemeenVoorrecht p => (2, p)
  | .geen => (3, 0)

/-- Zet een bijzondere bepaling `a` boven `b` ("tenzij de wet anders bepaalt")? Kosten tot behoud boven een pand of hypotheek dat hun niet kan worden tegengeworpen (art. 3:284 lid 2) en boven andere voorrechten op het goed, tenzij die later ontstonden (lid 3); bearbeiding boven stil pand (art. 3:285 lid 2) en
bijdragen (art. 3:286 lid 3); het slachtoffer boven pand op de polis (art. 3:287 lid 2); en het retentierecht boven allen tegen wie het werkt (art. 3:292).
Leeskeuze: tussen retentierecht en kosten tot behoud geldt geen van beide regels, zodat zij gelijk staan; de tekst regelt die samenloop niet.
Leeskeuze: de "rechten van derden" die het slachtoffer niet kunnen worden tegengeworpen (art. 3:287 lid 2), zijn rechten zoals pand, geen voorrechten. Kosten tot behoud van de vordering op de verzekeraar gaan dus volgens art. 3:284 lid 3 voor het slachtoffer, tenzij de schade later ontstond, en een ander voorrecht op die vordering staat met hem gelijk.
Andere lezing: ook een voorrecht is zo'n recht, en dan gaat het slachtoffer voor. -/
@[artikel "3:284" 2, artikel "3:284" 3, artikel "3:285" 2, artikel "3:286" 3, artikel "3:287" 2, artikel "3:292"]
def Voorranggrond.bijzonderBoven : Voorranggrond → Voorranggrond → Bool
  | .kostenBehoud k, .pandOfHypotheek z => !z.alsDerdenrecht.tegenwerpbaar k
  | .kostenBehoud k, .kostenBehoud ouder => art3_284_bovenVoorrecht k ouder && k != ouder
  | .kostenBehoud k, .bearbeiding o | .kostenBehoud k, .bijdragen o | .kostenBehoud k, .opVerzekering o | .kostenBehoud k, .bijzonderVoorrecht o => art3_284_bovenVoorrecht k o
  | .bearbeiding o, .pandOfHypotheek z => art3_285_bovenPand o z
  | .bearbeiding _, .bijdragen _ => true
  | .opVerzekering _, .pandOfHypotheek _ => true
  | .retentie _, .kostenBehoud _ | .retentie _, .retentie _ => false
  | .retentie r, .pandOfHypotheek z => r.werktTegen (.rechthebbende z.gevestigdOp)
  | .retentie r, _ => r.magOpschorten
  | _, _ => false

/-- Gaat vordering `a` voor op `b`? Eerst de bijzondere bepalingen, anders de plaats volgens art. 3:279 tot en met 3:281. Gaat geen van beide voor, dan staan zij gelijk.
De rang geldt per paar. Met drie of meer schuldeisers kan zo een kring ontstaan (`art3_281_kring`); de wet zegt niet hoe dan bij een tekort wordt verdeeld. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def Voorranggrond.gaatVoor (a b : Voorranggrond) : Bool :=
  a.bijzonderBoven b || (!b.bijzonderBoven a && (decide (a.trap.1 < b.trap.1) || (a.trap.1 == b.trap.1 && decide (a.trap.2 < b.trap.2))))

/-- Art. 3:284 lid 1: de grond van wie deze kosten maakte. -/
@[artikel "3:284" 1]
def Behoudskosten.grond (k : Behoudskosten) : Voorranggrond := if k.bevoorrecht then .kostenBehoud k.gemaaktOp else .geen

/-- Art. 3:285 lid 1: de grond van de aannemer op dag `op`. -/
@[artikel "3:285" 1]
def Bearbeiding.grond (b : Bearbeiding) (op : Dag) : Voorranggrond := if b.bevoorrecht op then .bearbeiding b.ontstaan else .geen

/-- Art. 3:286 lid 1: de grond voor een bijdrage die op dag `opeisbaar` opeisbaar werd, op dag `op`. -/
@[artikel "3:286" 1]
def bijdragegrond (ontstaan opeisbaar op : Dag) : Voorranggrond := if art3_286_bijdrageBevoorrecht (Kalender.jaarVan opeisbaar) (Kalender.jaarVan op) then .bijdragen ontstaan else .geen

/-- Art. 3:288: de grond van een vordering op dag `op`. -/
@[artikel "3:288"]
def Boedelvordering.grond (v : Boedelvordering) (op : Dag) : Voorranggrond := ((v.voorrecht op).bind (·.plaats)).elim .geen .algemeenVoorrecht

/-- **De bank met hypotheek gaat voor de werknemers, en de werknemers voor de leveranciers** (art. 3:279 en 3:280). Een voorrecht op een bepaald goed staat daartussen. Onder banken telt de rang, onder algemene voorrechten de volgorde van de wet. -/
theorem art3_279_bank (z y : Zekerheidsrecht) (p q : Nat) (d : Dag) : (Voorranggrond.pandOfHypotheek z).gaatVoor (.algemeenVoorrecht p) = true ∧ (Voorranggrond.algemeenVoorrecht p).gaatVoor .geen = true ∧ (Voorranggrond.pandOfHypotheek z).gaatVoor (.bijzonderVoorrecht d) = true ∧ (Voorranggrond.bijzonderVoorrecht d).gaatVoor (.algemeenVoorrecht p) = true ∧
    (Voorranggrond.pandOfHypotheek z).gaatVoor (.pandOfHypotheek y) = decide (z.rang < y.rang) ∧ (Voorranggrond.algemeenVoorrecht p).gaatVoor (.algemeenVoorrecht q) = decide (p < q) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [Bool.eq_iff_iff] <;> simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap] <;> exact decide_eq_true_iff

/-- Voorrang werkt nooit twee kanten op. -/
theorem Voorranggrond.gaatVoor_asymmetrisch (a b : Voorranggrond) (h : a.gaatVoor b = true) : b.gaatVoor a = false := by
  have kern : a.bijzonderBoven b = true → b.bijzonderBoven a = false := by
    cases a <;> cases b <;> simp [bijzonderBoven, art3_284_bovenVoorrecht]
    exact fun h hn h' => absurd (Nat.le_antisymm h' h) hn
  simp only [gaatVoor, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_iff_eq] at h
  simp only [gaatVoor, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not, beq_eq_false_iff_ne]
  rcases h with h | ⟨h1, h2⟩
  · exact ⟨kern h, .inl h⟩
  · exact ⟨h1, .inr (by omega)⟩

/-- **Wie het schip redde, gaat voor de bank die er al een hypotheek op had, maar niet voor een bank van daarna** (art. 3:284 lid 1 en 2). Een later stil pand wijkt, tot de zaak uit handen is gegeven. Is het schip toch vergaan, of was het geen redding, dan is er geen voorrecht. Kosten van dag 10. -/
theorem art3_284_tegenBank (r : Nat) : let kosten : Behoudskosten := { gemaaktOp := 10 }; let bank (d : Dag) (stil inMacht : Bool) : Voorranggrond := .pandOfHypotheek { rang := r, gevestigdOp := d, stil, inMacht }
    [bank 9 false true, bank 10 false true, bank 11 false false, bank 11 true false, bank 11 true true, bank 10 true true].map (fun b => (kosten.grond.gaatVoor b, b.gaatVoor kosten.grond)) = [(true, false), (true, false), (false, true), (true, false), (false, true), (true, false)] ∧
    { kosten with behouden := false }.grond = .geen ∧ { kosten with totBehoud := false }.grond = .geen := by
  simp [Behoudskosten.grond, Behoudskosten.bevoorrecht, Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, Zekerheidsrecht.alsDerdenrecht, DerdenrechtBijBehoud.tegenwerpbaar]

/-- **Kosten tot behoud gaan voor elk ander voorrecht op het goed, behalve als dat pas daarna ontstond; dan staan zij gelijk** (art. 3:284 lid 3 en 3:281 lid 1). Van twee redders gaat de laatste voor. Voor een voorrecht op alle goederen gaan zij altijd, want dat doet elk voorrecht op een bepaald goed (art. 3:280). -/
theorem art3_284_lid3_volgorde (k o : Dag) (p : Nat) : let kosten := Voorranggrond.kostenBehoud k
    [Voorranggrond.bearbeiding o, .bijdragen o, .opVerzekering o, .bijzonderVoorrecht o].map (fun g => (kosten.gaatVoor g, g.gaatVoor kosten)) = List.replicate 4 (decide (o ≤ k), false) ∧
    kosten.gaatVoor (.kostenBehoud o) = decide (o < k) ∧ kosten.gaatVoor (.algemeenVoorrecht p) = true ∧ kosten.gaatVoor .geen = true := by
  refine ⟨by simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, art3_284_bovenVoorrecht], ?_, by simp [Voorranggrond.gaatVoor, Voorranggrond.trap, Voorranggrond.bijzonderBoven], by simp [Voorranggrond.gaatVoor, Voorranggrond.trap, Voorranggrond.bijzonderBoven]⟩
  rcases Nat.lt_trichotomy o k with h | h | h
  · simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, art3_284_bovenVoorrecht, h, Nat.le_of_lt h, Nat.ne_of_gt h]
  · simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, h]
  · simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, art3_284_bovenVoorrecht, Nat.not_le.2 h, Nat.not_lt.2 (Nat.le_of_lt h)]

/-- **De garagehouder die zelf sleutelt gaat voor de bank met een stil pandrecht; het concern met een kantoor vol managers niet, en een hobbyist ook niet** (art. 3:285). Na twee jaar is het voorrecht weg. -/
theorem art3_285_garage (o op : Dag) (z : Zekerheidsrecht) (h : op ≤ jarenLater o 2) (hs : z.stil = true) (hm : z.inMacht = false) : let b : Bearbeiding := { ontstaan := o }; let bank := Voorranggrond.pandOfHypotheek z
    (b.grond op).gaatVoor bank = true ∧ b.grond (jarenLater o 2 + 1) = .geen ∧ [{ b with pleegtZelfMeeTeWerken := false }, { b with inUitoefeningBedrijf := false }, { b with aannemingVanWerk := false }].map (·.grond op) = [.geen, .geen, .geen] ∧ Voorranggrond.geen.gaatVoor bank = false := by
  simp [Bearbeiding.grond, Bearbeiding.bevoorrecht, Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, art3_285_bovenPand, h, hs, hm]

/-- **Voor een hypotheek of vuistpand gaat de garage nooit, en voor een stil pand van na de reparatie niet meer als de bank de auto heeft opgehaald** (art. 3:285 lid 2). Was het pand er al, ook van dezelfde dag, dan helpt ophalen de bank niet. Vordering van dag 10. -/
theorem art3_285_lid2_opgehaald (r : Nat) (m : Bool) : let garage := Voorranggrond.bearbeiding 10; let bank (d : Dag) (stil inMacht : Bool) : Voorranggrond := .pandOfHypotheek { rang := r, gevestigdOp := d, stil, inMacht }
    [bank 9 true true, bank 10 true true, bank 11 true false, bank 11 true true, bank 9 false m, bank 11 false m].map (fun b => (garage.gaatVoor b, b.gaatVoor garage)) = [(true, false), (true, false), (true, false), (false, true), (false, true), (false, true)] := by
  simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, art3_285_bovenPand]

/-- Art. 3:286 lid 2 en 3: bij werk aan het hele gebouw rust het voorrecht van de aannemer op elk appartement voor het bedrag waarvoor die eigenaar aansprakelijk is, en het gaat voor de bijdragen. -/
@[artikel "3:286" 2, artikel "3:286" 3]
def art3_286_verdeling (netto aansprakelijkBearbeiding bijdragen : Nat) : List (List Nat) := verdeelOpbrengst netto [[aansprakelijkBearbeiding], [bijdragen]]

/-- **De aannemer eerst, dan de vereniging van eigenaars**, wie er ook het eerst was (art. 3:286 lid 3). Dit wijkt af van de gelijke rang van art. 3:281 lid 1, die tussen de vereniging en een ander voorrecht op het appartement wel geldt. Bijdragen van twee jaar terug zijn niet bevoorrecht. -/
theorem art3_286_aannemerEerst (o p : Dag) : (Voorranggrond.bearbeiding o).gaatVoor (.bijdragen p) = true ∧ art3_286_verdeling 1000 800 500 = [[800], [200]] ∧ (Voorranggrond.bijdragen p).gaatVoor (.bijzonderVoorrecht o) = false ∧ (Voorranggrond.bijzonderVoorrecht o).gaatVoor (.bijdragen p) = false ∧
    [2021, 2022, 2023, 2024].map (fun j => bijdragegrond p (Datum.nr ⟨j, 12, 31⟩) (Datum.nr ⟨2024, 1, 1⟩)) = [.geen, .geen, .bijdragen p, .bijdragen p] := by
  have h : [2021, 2022, 2023, 2024].map (fun j => art3_286_bijdrageBevoorrecht (Kalender.jaarVan (Datum.nr ⟨j, 12, 31⟩)) (Kalender.jaarVan (Datum.nr ⟨2024, 1, 1⟩))) = [false, false, true, true] := by decide +kernel
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at h
  exact ⟨rfl, by decide, rfl, rfl, by simp [bijdragegrond, h]⟩

/-- **Gaat de dader failliet, dan gaat de verzekeringsuitkering toch naar het slachtoffer, ook als de dader de polis had verpand** (art. 3:287 lid 2). Het gaat voor elke pandhouder, voor de kosten van het faillissement en het loon, en voor de gewone schuldeisers. -/
theorem art3_287_slachtoffer (d : Dag) (z : Zekerheidsrecht) (p : Nat) : let slachtoffer := Voorranggrond.opVerzekering d
    slachtoffer.gaatVoor (.pandOfHypotheek z) = true ∧ slachtoffer.gaatVoor (.algemeenVoorrecht p) = true ∧ slachtoffer.gaatVoor .geen = true := by simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap]

/-- **De garage die de auto vasthoudt, gaat op grond van haar retentierecht voor de bank tegen wie zij dat mag, en komt na de bank tegen wie zij dat niet mag** (art. 3:292). Heeft zij ook een voorrecht van art. 3:285, dan kan zij daarmee nog voorgaan (`art3_292_ookBearbeiding`). Voor de andere schuldeisers gaat zij altijd, zolang zij het retentierecht heeft; zonder dat recht is zij een gewone schuldeiser. -/
theorem art3_292_perPand (r : Retentie) (z : Zekerheidsrecht) (d : Dag) (p : Nat) : let garage := Voorranggrond.retentie r; let bank := Voorranggrond.pandOfHypotheek z
    garage.gaatVoor bank = r.werktTegen (.rechthebbende z.gevestigdOp) ∧ bank.gaatVoor garage = !r.werktTegen (.rechthebbende z.gevestigdOp) ∧
    [Voorranggrond.bearbeiding d, .bijdragen d, .opVerzekering d, .bijzonderVoorrecht d, .algemeenVoorrecht p, .geen].map garage.gaatVoor = List.replicate 6 r.magOpschorten ∧ Voorranggrond.geen.gaatVoor garage = false ∧ (Voorranggrond.algemeenVoorrecht p).gaatVoor garage = !r.magOpschorten := by
  have hw : r.werktTegen (.rechthebbende z.gevestigdOp) = true → r.magOpschorten = true := by simp only [Retentie.werktTegen, Bool.and_eq_true]; exact fun h => h.1
  cases hm : r.magOpschorten <;> cases hb : r.werktTegen (.rechthebbende z.gevestigdOp) <;> simp_all [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap]

/-- **Helpt het retentierecht de garage niet tegen de bank, dan kan haar voorrecht wegens bearbeiding dat nog wel doen**: tegen een stil pand gaat zij daarmee voor (art. 3:285 lid 2), tegen een vuistpand niet. De klant was onbevoegd en de garage kon dat vermoeden; pand van dag 5, reparatie van dag 10. -/
theorem art3_292_ookBearbeiding (n : Nat) (b : Bool) : let r : Retentie := { openstaand := n + 1, vorderingOntstaan := 10, inMachtSinds := 10, grondslag := .overeenkomst false false }; let bank : Voorranggrond := .pandOfHypotheek { rang := 0, gevestigdOp := 5, stil := b }
    (Voorranggrond.retentie r).gaatVoor bank = false ∧ (Voorranggrond.bearbeiding 10).gaatVoor bank = b ∧ bank.gaatVoor (.bearbeiding 10) = !b := by
  cases b <;> simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, art3_285_bovenPand, Retentie.werktTegen, Retentie.magOpschorten, Retentiegrondslag.tegenOuderRecht]

/-- **Een retentierecht en kosten tot behoud staan gelijk** (leeskeuze), wat er ook eerder was. -/
theorem art3_292_naastBehoud (r : Retentie) (k : Dag) (h : r.magOpschorten = true) : (Voorranggrond.retentie r).gaatVoor (.kostenBehoud k) = false ∧ (Voorranggrond.kostenBehoud k).gaatVoor (.retentie r) = false := by
  simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, h]

/-- **Kinderalimentatie gaat voor gewone schulden, maar sluit achteraan bij de voorrechten op alle goederen.** Elk ander voorrecht van art. 3:288 gaat voor, ook het loon. -/
theorem art3_288_f_laatste (v : AlgemeenVoorrecht) (p k : Nat) (h : v.plaats = some p) (hk : AlgemeenVoorrecht.kinderalimentatie.plaats = some k) (hv : v ≠ .kinderalimentatie) :
    (Voorranggrond.algemeenVoorrecht p).gaatVoor (.algemeenVoorrecht k) = true ∧ (Voorranggrond.algemeenVoorrecht k).gaatVoor .geen = true := by
  cases v <;> simp [AlgemeenVoorrecht.plaats] at h hk hv <;> subst h hk <;> decide

/-! ## Verdelen naar rang (art. 3:277 en 3:278) -/

/-- Wie niet achter een van `l` staat: voor hen of gelijk met hen, en zo `n` stappen door. -/
def nietAchter {α : Type} (voor : α → α → Bool) (alle : List α) : Nat → List α → List α
  | 0, l => l
  | n + 1, l => nietAchter voor alle n (alle.filter fun x => l.any fun y => !voor y x)

/-- De plaats van `s` in de rij: hoeveel schuldeisers voorgaan, gelijk staan of via een ander met hem verbonden zijn, hijzelf meegeteld. Wie dezelfde plaats heeft, vormt met hem één groep: gelijke schuldeisers of een kring. Een groep met een lagere plaats gaat in haar geheel voor. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def plaatsInRij {α : Type} (voor : α → α → Bool) (alle : List α) (s : α) : Nat := (nietAchter voor alle alle.length [s]).length

/-- Wat `s` krijgt van wat er voor zijn groep beschikbaar is: alles als er genoeg is, niets als er niets is, en anders zijn evenredige deel. `none`: er is een tekort en binnen de groep gaat iemand voor, zodat de groep een kring is. -/
@[artikel "3:277" 1]
def deelInRij {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (beschikbaar : Nat) (groep : List α) (s : α) : Option Nat :=
  let som := (groep.map bedrag).sum
  if som ≤ beschikbaar then some (bedrag s)
  else if beschikbaar = 0 then some 0
  else if groep.any fun x => groep.any (voor x) then none
  else some (beschikbaar * bedrag s / som)

/-- Art. 3:277 lid 1: wat schuldeiser `s` uit `alle` krijgt: eerst wie voorgaat, daarna deelt hij naar evenredigheid met wie gelijk staat. Een vordering van nul telt niet mee. `none`: hij zit in een kring en voor die kring is er te weinig; de wet geeft dan geen verdeling. Wie buiten de kring staat, houdt gewoon zijn bedrag. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def krijgtNaRang {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (s : α) : Option Nat :=
  let echt := alle.filter (0 < bedrag ·)
  let plaats := plaatsInRij voor echt
  if bedrag s = 0 then some 0
  else deelInRij voor bedrag (netto - ((echt.filter (plaats · < plaats s)).map bedrag).sum) (echt.filter (plaats · == plaats s)) s

private theorem som_nul {α : Type} (l : List α) : (l.map fun _ => 0).sum = 0 := by induction l <;> simp_all

private theorem deelInRij_nietMeer {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (n : Nat) (g : List α) : (g.map fun s => (deelInRij voor bedrag n g s).getD 0).sum ≤ min n (g.map bedrag).sum := by
  by_cases h : (g.map bedrag).sum ≤ n
  · simp [deelInRij, h]
  · by_cases h0 : n = 0
    · subst h0; simp only [deelInRij, h, ite_false, ite_true, Option.getD_some, som_nul]; omega
    · cases hk : g.any fun x => g.any (voor x)
      · have := evenredig_nietMeer n (g.map bedrag)
        simp only [evenredig, List.map_map, Function.comp_def] at this
        simp only [deelInRij, h, h0, hk, ite_false, Bool.false_eq_true, Option.getD_some]; omega
      · simp only [deelInRij, h, h0, hk, ite_true, ite_false, Option.getD_none, som_nul]; omega

private theorem som_splits {α : Type} (p : α → Nat) (f : α → Nat) (k : Nat) (l : List α) :
    ((l.filter (p · < k + 1)).map f).sum = ((l.filter (p · < k)).map f).sum + ((l.filter (p · == k)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rcases Nat.lt_trichotomy (p a) k with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, Nat.ne_of_lt h] at ih ⊢; omega
    · simp [h] at ih ⊢; omega
    · simp [Nat.not_lt.2 (Nat.le_of_lt h), Nat.not_lt.2 (Nat.succ_le_of_lt h), Nat.ne_of_gt h] at ih ⊢; omega

private theorem som_naarPlaats {α : Type} (p : α → Nat) (bedrag deel : α → Nat) (netto : Nat) (l : List α)
    (h : ∀ k, ((l.filter (p · == k)).map deel).sum ≤ min (netto - ((l.filter (p · < k)).map bedrag).sum) ((l.filter (p · == k)).map bedrag).sum) (k : Nat) :
    ((l.filter (p · < k)).map deel).sum ≤ min netto ((l.filter (p · < k)).map bedrag).sum := by
  induction k with
  | zero => rw [List.filter_eq_nil_iff.2 (by simp)]; simp
  | succ k ih => rw [som_splits, som_splits]; have := h k; omega

private theorem begrensd {α : Type} (p : α → Nat) (l : List α) : ∃ k, ∀ x ∈ l, p x < k := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons a l ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨max (p a + 1) k, fun x hx => ?_⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := hk x hx; omega

private theorem som_echt {α : Type} (bedrag f : α → Nat) (h : ∀ x, bedrag x = 0 → f x = 0) (l : List α) : (l.map f).sum = ((l.filter (0 < bedrag ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases ha : 0 < bedrag a
    · simp [ha] at ih ⊢; omega
    · simp [ha, h a (by omega)] at ih ⊢; omega

/-- **Alle schuldeisers samen krijgen nooit meer dan de netto-opbrengst**, welke rang zij ook hebben en ook als er een kring is (art. 3:277 lid 1). -/
theorem krijgtNaRang_nietMeer {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) :
    (alle.map fun s => (krijgtNaRang voor bedrag netto alle s).getD 0).sum ≤ netto := by
  rw [som_echt bedrag _ (fun x hx => by simp [krijgtNaRang, hx])]
  generalize he : alle.filter (0 < bedrag ·) = echt
  obtain ⟨k, hk⟩ := begrensd (plaatsInRij voor echt) echt
  have key := som_naarPlaats (plaatsInRij voor echt) bedrag (fun s => (krijgtNaRang voor bedrag netto alle s).getD 0) netto echt (fun k => ?_) k
  · rw [List.filter_eq_self.2 (by simpa using hk)] at key; omega
  · refine Nat.le_trans (Nat.le_of_eq ?_) (deelInRij_nietMeer voor bedrag _ _)
    congr 1
    refine List.map_congr_left fun x hx => ?_
    have hx' := List.mem_filter.1 hx
    have hp : plaatsInRij voor echt x = k := by simpa using hx'.2
    have h0 : bedrag x ≠ 0 := by
      have := hx'.1; rw [← he] at this; have := (List.mem_filter.1 this).2; simp at this; omega
    simp only [krijgtNaRang, he, h0, ite_false, hp]

private theorem som_filter_le {α : Type} (f : α → Nat) (q : α → Bool) (l : List α) : ((l.filter q).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih => cases h : q a <;> simp [h] <;> omega

/-- **Is er genoeg voor allen, dan krijgt ieder zijn hele vordering**, ook als de voorrang een kring vormt. -/
theorem krijgtNaRang_genoeg {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (s : α) (h : (alle.map bedrag).sum ≤ netto) :
    krijgtNaRang voor bedrag netto alle s = some (bedrag s) := by
  by_cases h0 : bedrag s = 0
  · simp [krijgtNaRang, h0]
  · have h1 := som_filter_le bedrag (0 < bedrag ·) alle
    have h2 := som_splits (plaatsInRij voor (alle.filter (0 < bedrag ·))) bedrag (plaatsInRij voor (alle.filter (0 < bedrag ·)) s) (alle.filter (0 < bedrag ·))
    have h3 := som_filter_le bedrag (fun x => plaatsInRij voor (alle.filter (0 < bedrag ·)) x < plaatsInRij voor (alle.filter (0 < bedrag ·)) s + 1) (alle.filter (0 < bedrag ·))
    simp only [krijgtNaRang, h0, ite_false, deelInRij]
    rw [ite_eq_left (by omega)]

private theorem nietAchter_kop {α : Type} (voor : α → α → Bool) (a : α) (rest : List α) (h1 : voor a a = false) (h2 : ∀ x ∈ rest, voor a x = true) (n : Nat) :
    nietAchter voor (a :: rest) n [a] = [a] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have : (a :: rest).filter (fun x => [a].any fun y => !voor y x) = [a] := by
      simp [h1]; exact h2
    rw [nietAchter, this, ih]

private theorem nietAchter_houdt {α : Type} (voor : α → α → Bool) (hv : ∀ x, voor x x = false) (alle : List α) (a x : α) (ha : a ∈ alle) (hx : x ∈ alle) (n : Nat) (q : α → Bool) (qa : q a = true) (qx : q x = true) :
    ∃ q' : α → Bool, nietAchter voor alle n (alle.filter q) = alle.filter q' ∧ q' a = true ∧ q' x = true := by
  induction n generalizing q with
  | zero => exact ⟨q, rfl, qa, qx⟩
  | succ n ih =>
    exact ih _ (List.any_eq_true.2 ⟨a, List.mem_filter.2 ⟨ha, qa⟩, by simp [hv]⟩) (List.any_eq_true.2 ⟨x, List.mem_filter.2 ⟨hx, qx⟩, by simp [hv]⟩)

/-- **Wie voor alle anderen gaat, krijgt zijn vordering of alles wat er is**, ook als de anderen onder hem een kring vormen. -/
theorem krijgtNaRang_eerste {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (a : α) (rest : List α)
    (hv : ∀ x, voor x x = false) (h2 : ∀ x ∈ rest, voor a x = true) (h3 : ∀ x ∈ rest, voor x a = false) :
    krijgtNaRang voor bedrag netto (a :: rest) a = some (min netto (bedrag a)) := by
  by_cases h0 : bedrag a = 0
  · simp [krijgtNaRang, h0]
  have hp : 0 < bedrag a := by omega
  have he : (a :: rest).filter (0 < bedrag ·) = a :: rest.filter (0 < bedrag ·) := by simp [hp]
  simp only [krijgtNaRang, he, h0, ite_false]
  generalize hr : rest.filter (0 < bedrag ·) = r
  have r2 : ∀ x ∈ r, voor a x = true := fun x hx => h2 x (List.mem_filter.1 (hr ▸ hx)).1
  have r3 : ∀ x ∈ r, voor x a = false := fun x hx => h3 x (List.mem_filter.1 (hr ▸ hx)).1
  have pa : plaatsInRij voor (a :: r) a = 1 := by simp only [plaatsInRij, nietAchter_kop voor a r (hv a) r2]; rfl
  have px : ∀ x ∈ r, 1 < plaatsInRij voor (a :: r) x := by
    intro x hx
    obtain ⟨q, e, qa, qx⟩ := nietAchter_houdt voor hv (a :: r) a x List.mem_cons_self (List.mem_cons_of_mem a hx) r.length (fun z => [x].any fun y => !voor y z) (by simp [r3 x hx]) (by simp [hv])
    have : 0 < (r.filter q).length := List.length_pos_of_mem (List.mem_filter.2 ⟨hx, qx⟩)
    show 1 < (nietAchter voor (a :: r) r.length ((a :: r).filter fun z => [x].any fun y => !voor y z)).length
    rw [e, List.filter_cons, qa]; simp only [ite_true, List.length_cons]; omega
  have l1 : (a :: r).filter (plaatsInRij voor (a :: r) · < plaatsInRij voor (a :: r) a) = [] := by
    rw [List.filter_eq_nil_iff, pa]; intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [pa]
    · have := px x hx; simp; omega
  have l2 : (a :: r).filter (plaatsInRij voor (a :: r) · == plaatsInRij voor (a :: r) a) = [a] := by
    rw [List.filter_cons, pa]
    simp only [beq_self_eq_true, ite_true, List.cons.injEq, true_and, List.filter_eq_nil_iff]
    intro x hx; have := px x hx; simp; omega
  rw [l1, l2]
  by_cases hn : bedrag a ≤ netto
  · simp [deelInRij, hn, Nat.min_eq_right hn]
  · by_cases hz : netto = 0
    · simp [deelInRij, hz, h0]
    · simp [deelInRij, hn, hz, hv, Nat.mul_div_cancel _ hp]; omega

/-- Is `x` betrokken bij een achterstelling bij bepaalde schuldeisers: stelde hij zich achter bij een ander uit `alle`, of noemde een ander hem? Een vordering van nul telt niet mee. -/
@[artikel "3:277" 2]
def bijAchterstelling {α : Type} (achterBij : α → α → Bool) (bedrag : α → Nat) (alle : List α) (x : α) : Bool :=
  decide (0 < bedrag x) && alle.any fun y => decide (0 < bedrag y) && (achterBij x y || achterBij y x)

/-- Art. 3:277 lid 2: wat `x` uit de groep betrokkenen krijgt, als eerst naar de rang van de wet is verdeeld (`deel`). Hun delen vormen samen een pot. De genoemden krijgen daaruit eerst, naar hun eigen rang; wat overblijft, gaat naar de achtergestelden, ook naar hun eigen rang.
Dat kan als alle achtergestelden dezelfde schuldeisers noemen en geen genoemde zelf is achtergesteld, ook niet bij allen (`laatst`). `none`: dat is niet zo, of een van hen zit in een kring met een tekort. Bij een kring (`art3_281_kring`) en bij twee schuldeisers die zich bij elkaar achterstelden, zegt de wet niet hoe het moet; bij andere combinaties, zoals een keten van
afspraken, is `none` een grens van dit model. Is de pot leeg of genoeg voor hen allen, dan staat ieders deel toch vast. -/
@[artikel "3:277" 2]
def naAchterstelling {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (deel : α → Option Nat) (groep : List α) (x : α) : Option Nat :=
  let genoemd := fun y => groep.any (achterBij · y)
  let hoger := groep.filter genoemd
  let lager := groep.filter (!genoemd ·)
  let pot := (groep.map fun y => (deel y).getD 0).sum
  if groep.any fun y => (deel y).isNone then none
  else if pot = 0 ∨ (groep.map bedrag).sum ≤ pot then deel x
  else if hoger.all fun y => !laatst y && !groep.any (achterBij y) && lager.all (achterBij · y) then
    if genoemd x then krijgtNaRang voor bedrag pot hoger x else krijgtNaRang voor bedrag (pot - (hoger.map bedrag).sum) lager x
  else none

/-- Art. 3:277: wat ieder krijgt, in de volgorde van de lijst. Eerst wordt verdeeld naar de rang `voor` (`krijgtNaRang`), daarna werken de achterstellingen bij bepaalde schuldeisers, allemaal tegelijk (`naAchterstelling`).
Leeskeuze: een achterstelling "jegens bepaalde andere schuldeisers" werkt alleen tussen die schuldeisers en de achtergestelde; een ander houdt wat hij zonder de afspraak had. Delen worden op hele centen naar beneden afgerond, bij zo'n achterstelling twee keer: eerst elk deel, dan het deel uit de pot. Een genoemde kan daardoor een paar cent minder krijgen dan het exacte bedrag. -/
@[artikel "3:277" 1, artikel "3:277" 2]
def verdeelMetAfspraken {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) : List (Option Nat) :=
  let betrokken := bijAchterstelling achterBij bedrag alle
  let deel := krijgtNaRang voor bedrag netto alle
  alle.map fun x => if betrokken x then naAchterstelling voor achterBij laatst bedrag deel (alle.filter betrokken) x else deel x

private theorem som_gesplitst {α : Type} (q : α → Bool) (f : α → Nat) (l : List α) : (l.map f).sum = ((l.filter q).map f).sum + ((l.filter (!q ·)).map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : q a <;> simp [h] at ih ⊢ <;> omega

private theorem som_le {α : Type} (f g : α → Nat) (l : List α) (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun x hx => h x (List.mem_cons_of_mem a hx)
    have := h a List.mem_cons_self
    simp only [List.map_cons, List.sum_cons]; omega

private theorem som_een {α : Type} (l : List α) : (l.map fun _ => 1).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

private theorem delen_bijna (b t : Nat) (ht : 0 < t) (ds : List Nat) : b * ds.sum ≤ t * ((ds.map fun d => b * d / t).sum + ds.length) := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have := Nat.div_add_mod (b * d) t
    have := Nat.mod_lt (b * d) ht
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one] at ih ⊢; omega

private theorem deelInRij_bijna {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (n : Nat) (g : List α) (hs : ∀ x ∈ g, (deelInRij voor bedrag n g x).isSome) :
    min n (g.map bedrag).sum ≤ (g.map fun s => (deelInRij voor bedrag n g s).getD 0).sum + g.length := by
  by_cases h : (g.map bedrag).sum ≤ n
  · simp only [deelInRij, h, ite_true, Option.getD_some]; show _ ≤ (g.map bedrag).sum + _; omega
  by_cases h0 : n = 0
  · omega
  cases hk : g.any fun x => g.any (voor x)
  · have ht : 0 < (g.map bedrag).sum := by omega
    have := delen_bijna n _ ht (g.map bedrag)
    rw [Nat.mul_comm] at this
    have := Nat.le_of_mul_le_mul_left this ht
    simp only [List.map_map, Function.comp_def, List.length_map] at this
    simp only [deelInRij, h, h0, hk, ite_false, Bool.false_eq_true, Option.getD_some]; omega
  · obtain ⟨x, hx, _⟩ := List.any_eq_true.1 hk
    have := hs x hx
    simp [deelInRij, h, h0, hk] at this

/-- Niemand krijgt meer dan zijn vordering. -/
theorem krijgtNaRang_hoogstens {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (s : α) : (krijgtNaRang voor bedrag netto alle s).getD 0 ≤ bedrag s := by
  simp only [krijgtNaRang, deelInRij]
  repeat' split
  all_goals simp only [Option.getD_some, Option.getD_none]
  all_goals first | omega | exact Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ (by omega))

/-- **Er blijft hooguit een cent per schuldeiser liggen**: samen krijgen zij de hele opbrengst of al hun vorderingen, op de afronding na, als ieders deel vaststaat. -/
theorem krijgtNaRang_bijnaAlles {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (hb : ∀ x ∈ alle, 0 < bedrag x) (hs : ∀ x ∈ alle, (krijgtNaRang voor bedrag netto alle x).isSome) :
    min netto (alle.map bedrag).sum ≤ (alle.map fun s => (krijgtNaRang voor bedrag netto alle s).getD 0).sum + alle.length := by
  have he : alle.filter (0 < bedrag ·) = alle := List.filter_eq_self.2 (by simpa using hb)
  obtain ⟨k, hk⟩ := begrensd (plaatsInRij voor alle) alle
  have key : ∀ k, min netto ((alle.filter (plaatsInRij voor alle · < k)).map bedrag).sum ≤
      ((alle.filter (plaatsInRij voor alle · < k)).map fun s => (krijgtNaRang voor bedrag netto alle s).getD 0).sum + ((alle.filter (plaatsInRij voor alle · < k)).map fun _ => 1).sum := by
    intro k
    induction k with
    | zero => rw [List.filter_eq_nil_iff.2 (by simp)]; simp
    | succ k ih =>
      have e : ∀ x ∈ alle.filter (plaatsInRij voor alle · == k), krijgtNaRang voor bedrag netto alle x =
          deelInRij voor bedrag (netto - ((alle.filter (plaatsInRij voor alle · < k)).map bedrag).sum) (alle.filter (plaatsInRij voor alle · == k)) x := by
        intro x hx
        have hx := List.mem_filter.1 hx
        have hp : plaatsInRij voor alle x = k := by simpa using hx.2
        simp only [krijgtNaRang, he, Nat.ne_of_gt (hb x hx.1), ite_false, hp]
      have h := deelInRij_bijna voor bedrag (netto - ((alle.filter (plaatsInRij voor alle · < k)).map bedrag).sum) (alle.filter (plaatsInRij voor alle · == k))
        fun x hx => by rw [← e x hx]; exact hs x (List.mem_filter.1 hx).1
      rw [← List.map_congr_left fun x hx => congrArg (·.getD 0) (e x hx)] at h
      rw [← som_een] at h
      rw [som_splits, som_splits, som_splits]; omega
  have := key k
  rwa [List.filter_eq_self.2 (by simpa using hk), som_een] at this

/-- De betrokkenen krijgen samen nooit meer dan hun pot, en staat ieders deel vast, dan blijft er hooguit een cent per betrokkene liggen. -/
private theorem naAchterstelling_som {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (deel : α → Option Nat) (groep : List α) (hb : ∀ x ∈ groep, 0 < bedrag x) (hd : ∀ x, (deel x).getD 0 ≤ bedrag x) :
    let na := naAchterstelling voor achterBij laatst bedrag deel groep
    (groep.map fun x => (na x).getD 0).sum ≤ (groep.map fun x => (deel x).getD 0).sum ∧
    ((∀ x ∈ groep, (na x).isSome) → (groep.map fun x => (deel x).getD 0).sum ≤ (groep.map fun x => (na x).getD 0).sum + groep.length) := by
  intro na
  by_cases h1 : (groep.any fun y => (deel y).isNone) = true
  · have e : ∀ x, na x = none := fun x => by simp only [na, naAchterstelling, h1, ite_true]
    obtain ⟨y, hy, _⟩ := List.any_eq_true.1 h1
    exact ⟨by simp [e, som_nul], fun h => by have := h y hy; simp [e] at this⟩
  by_cases h2 : (groep.map fun y => (deel y).getD 0).sum = 0 ∨ (groep.map bedrag).sum ≤ (groep.map fun y => (deel y).getD 0).sum
  · have e : ∀ x, na x = deel x := fun x => by simp only [na, naAchterstelling, h1, h2, ite_true]; rfl
    simp only [e]; exact ⟨Nat.le_refl _, fun _ => Nat.le_add_right _ _⟩
  obtain ⟨genoemd, hg⟩ : ∃ q : α → Bool, ∀ y, groep.any (achterBij · y) = q y := ⟨_, fun _ => rfl⟩
  by_cases h3 : ((groep.filter genoemd).all fun y => !laatst y && !groep.any (achterBij y) && (groep.filter (!genoemd ·)).all (achterBij · y)) = true
  · generalize hp : (groep.map fun y => (deel y).getD 0).sum = pot at h2
    have eh : ∀ x ∈ groep.filter genoemd, na x = krijgtNaRang voor bedrag pot (groep.filter genoemd) x := fun x hx => by
      simp only [na, naAchterstelling, hg, hp, h1, h2, h3, ite_true, (List.mem_filter.1 hx).2]; rfl
    have el : ∀ x ∈ groep.filter (!genoemd ·), na x = krijgtNaRang voor bedrag (pot - ((groep.filter genoemd).map bedrag).sum) (groep.filter (!genoemd ·)) x := fun x hx => by
      have : genoemd x = false := by simpa using (List.mem_filter.1 hx).2
      simp only [na, naAchterstelling, hg, hp, h1, h2, h3, ite_true, this]; rfl
    have hle : pot ≤ (groep.map bedrag).sum := by rw [← hp]; exact som_le _ _ _ fun x _ => hd x
    have a1 := krijgtNaRang_nietMeer voor bedrag pot (groep.filter genoemd)
    have a2 := krijgtNaRang_nietMeer voor bedrag (pot - ((groep.filter genoemd).map bedrag).sum) (groep.filter (!genoemd ·))
    have a3 := som_le _ _ (groep.filter genoemd) fun x _ => krijgtNaRang_hoogstens voor bedrag pot (groep.filter genoemd) x
    have s1 := som_gesplitst genoemd bedrag groep
    have s2 := som_gesplitst genoemd (fun x => (na x).getD 0) groep
    have s3 := som_gesplitst genoemd (fun _ => 1) groep
    simp only [som_een] at s3
    rw [List.map_congr_left fun x hx => congrArg (·.getD 0) (eh x hx), List.map_congr_left fun x hx => congrArg (·.getD 0) (el x hx)] at s2
    refine ⟨by omega, fun h => ?_⟩
    have b1 := krijgtNaRang_bijnaAlles voor bedrag pot (groep.filter genoemd) (fun x hx => hb x (List.mem_filter.1 hx).1) fun x hx => by rw [← eh x hx]; exact h x (List.mem_filter.1 hx).1
    have b2 := krijgtNaRang_bijnaAlles voor bedrag (pot - ((groep.filter genoemd).map bedrag).sum) (groep.filter (!genoemd ·)) (fun x hx => hb x (List.mem_filter.1 hx).1) fun x hx => by rw [← el x hx]; exact h x (List.mem_filter.1 hx).1
    omega
  · have e : ∀ x, na x = none := fun x => by simp only [na, naAchterstelling, hg, h1, h2, h3, ite_false]; rfl
    refine ⟨by simp [e, som_nul], fun h => ?_⟩
    cases groep with
    | nil => simp
    | cons y _ => have := h y List.mem_cons_self; simp [e] at this

/-- **Een achterstelling bij bepaalde schuldeisers verschuift alleen geld: het totaal blijft gelijk** aan dat van de verdeling zonder die afspraken, op hooguit een cent per betrokkene na (afronding), zolang ieders deel vaststaat. En samen krijgen zij nooit meer dan zonder die afspraken, en dus nooit meer dan de netto-opbrengst, ook als een deel niet vaststaat. -/
theorem verdeelMetAfspraken_totaal {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) :
    let uit := verdeelMetAfspraken voor achterBij laatst bedrag netto alle
    let zonder := (alle.map fun x => (krijgtNaRang voor bedrag netto alle x).getD 0).sum
    (uit.map (·.getD 0)).sum ≤ zonder ∧ zonder ≤ netto ∧ ((∀ d ∈ uit, d.isSome) → zonder ≤ (uit.map (·.getD 0)).sum + (alle.filter (bijAchterstelling achterBij bedrag alle)).length) := by
  intro uit zonder
  generalize hq : bijAchterstelling achterBij bedrag alle = betrokken
  have h := naAchterstelling_som voor achterBij laatst bedrag (krijgtNaRang voor bedrag netto alle) (alle.filter betrokken)
    (fun x hx => by have := (List.mem_filter.1 hx).2; simp only [← hq, bijAchterstelling, Bool.and_eq_true, decide_eq_true_eq] at this; exact this.1) (krijgtNaRang_hoogstens voor bedrag netto alle)
  have s1 := som_gesplitst betrokken (fun x => (krijgtNaRang voor bedrag netto alle x).getD 0) alle
  have s2 := som_gesplitst betrokken (fun x => (if betrokken x then naAchterstelling voor achterBij laatst bedrag (krijgtNaRang voor bedrag netto alle) (alle.filter betrokken) x else krijgtNaRang voor bedrag netto alle x).getD 0) alle
  rw [List.map_congr_left (l := alle.filter betrokken) fun x hx => by rw [(List.mem_filter.1 hx).2, ite_eq_left rfl],
    List.map_congr_left (l := alle.filter (!betrokken ·)) fun x hx => by rw [show betrokken x = false by simpa using (List.mem_filter.1 hx).2, ite_eq_right Bool.false_ne_true]] at s2
  simp only [uit, zonder, verdeelMetAfspraken, hq, List.map_map, Function.comp_def, List.forall_mem_map]
  refine ⟨by have := h.1; omega, krijgtNaRang_nietMeer voor bedrag netto alle, fun hs => ?_⟩
  have := h.2 fun x hx => by have := hs x (List.mem_filter.1 hx).1; rwa [(List.mem_filter.1 hx).2, ite_eq_left rfl] at this
  omega

/-- Ook met zulke afspraken gaat er nooit meer uit dan de netto-opbrengst. -/
theorem verdeelMetAfspraken_nietMeer {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) : ((verdeelMetAfspraken voor achterBij laatst bedrag netto alle).map (·.getD 0)).sum ≤ netto :=
  have h := verdeelMetAfspraken_totaal voor achterBij laatst bedrag netto alle
  Nat.le_trans h.1 h.2.1

/-- **Een derde merkt niets van een achterstelling waar hij buiten staat**: wie zich bij niemand achterstelde en door niemand is genoemd, krijgt precies wat de rang hem geeft. -/
theorem verdeelMetAfspraken_derde {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (i : Nat) (v : α) (hi : alle[i]? = some v)
    (h : ∀ y ∈ alle, achterBij v y = false ∧ achterBij y v = false) : (verdeelMetAfspraken voor achterBij laatst bedrag netto alle)[i]? = some (krijgtNaRang voor bedrag netto alle v) := by
  have : bijAchterstelling achterBij bedrag alle v = false := by
    simp only [bijAchterstelling, Bool.and_eq_false_iff, List.any_eq_false]; exact .inr fun y hy => by simp [h y hy]
  simp [verdeelMetAfspraken, hi, this]

/-- **Is er genoeg voor allen, dan krijgt ieder zijn hele vordering**, wat er ook is afgesproken. -/
theorem verdeelMetAfspraken_genoeg {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (h : (alle.map bedrag).sum ≤ netto) :
    verdeelMetAfspraken voor achterBij laatst bedrag netto alle = alle.map fun x => some (bedrag x) := by
  have e : krijgtNaRang voor bedrag netto alle = fun x => some (bedrag x) := funext fun x => krijgtNaRang_genoeg voor bedrag netto alle x h
  simp [verdeelMetAfspraken, naAchterstelling, e]

/-- `krijgtNaRang` hangt niet af van de volgorde van de lijst. -/
private theorem krijgtNaRang_volgorde {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) {l m : List α} (h : l.Perm m) : krijgtNaRang voor bedrag netto l = krijgtNaRang voor bedrag netto m := by
  have hn : ∀ {l m : List α}, l.Perm m → ∀ (n : Nat) {a b : List α}, a.Perm b → (nietAchter voor l n a).Perm (nietAchter voor m n b) := by
    intro l m h n
    induction n with
    | zero => exact fun h => h
    | succ n ih => intro a b hab; simp only [nietAchter, hab.any_eq]; exact ih (h.filter _)
  have hp : ∀ {l m : List α}, l.Perm m → plaatsInRij voor l = plaatsInRij voor m := fun {l m} h => funext fun s => by
    simp only [plaatsInRij, h.length_eq]; exact (hn h _ (.refl _)).length_eq
  have he := h.filter (0 < bedrag ·)
  funext s
  simp only [krijgtNaRang, deelInRij, hp he, ((he.filter _).map bedrag).sum_nat, (he.filter _).any_eq]

/-- **De volgorde waarin de schuldeisers op de lijst staan, maakt niet uit**: ieder krijgt in elke volgorde hetzelfde. -/
theorem verdeelMetAfspraken_volgorde {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (netto : Nat) {l m : List α} (h : l.Perm m) :
    ∃ krijgt : α → Option Nat, verdeelMetAfspraken voor achterBij laatst bedrag netto l = l.map krijgt ∧ verdeelMetAfspraken voor achterBij laatst bedrag netto m = m.map krijgt := by
  refine ⟨_, rfl, ?_⟩
  have hq : bijAchterstelling achterBij bedrag l = bijAchterstelling achterBij bedrag m := funext fun x => by simp only [bijAchterstelling, h.any_eq]
  have hg := h.filter (bijAchterstelling achterBij bedrag m)
  simp only [verdeelMetAfspraken, naAchterstelling, hq, krijgtNaRang_volgorde voor bedrag _ h, hg.any_eq, (hg.map _).sum_nat, (hg.filter _).all_eq, krijgtNaRang_volgorde voor bedrag _ (hg.filter _), ((hg.filter _).map _).sum_nat]

/-- Hangen rang en bedrag niet af van wat `f` verandert, dan verdeelt `krijgtNaRang` hetzelfde. -/
theorem krijgtNaRang_map {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (f : α → α) (hv : ∀ x y, voor (f x) (f y) = voor x y) (hb : ∀ x, bedrag (f x) = bedrag x) (netto : Nat) (alle : List α) (s : α) :
    krijgtNaRang voor bedrag netto (alle.map f) (f s) = krijgtNaRang voor bedrag netto alle s := by
  have hn : ∀ (l : List α) (n : Nat) (m : List α), nietAchter voor (l.map f) n (m.map f) = (nietAchter voor l n m).map f := by
    intro l n
    induction n with
    | zero => intro m; rfl
    | succ n ih => intro m; simp only [nietAchter, List.filter_map, List.any_map, Function.comp_def, hv, ih]
  have hp : ∀ (l : List α) (x : α), plaatsInRij voor (l.map f) (f x) = plaatsInRij voor l x := by
    intro l x
    have := hn l l.length [x]
    simp only [List.map_cons, List.map_nil] at this
    simp only [plaatsInRij, List.length_map, this]
  simp only [krijgtNaRang, deelInRij, List.filter_map, Function.comp_def, hb, hp, List.map_map, List.any_map, hv]

/-- Neemt `f` alleen de achterstellingen bij bepaalde schuldeisers weg, dan geeft de verdeling precies de rang. -/
theorem verdeelMetAfspraken_weggedacht {α : Type} (voor achterBij : α → α → Bool) (laatst : α → Bool) (bedrag : α → Nat) (f : α → α) (hv : ∀ x y, voor (f x) (f y) = voor x y) (hb : ∀ x, bedrag (f x) = bedrag x) (hf : ∀ x y, achterBij (f x) y = false) (netto : Nat) (alle : List α) :
    verdeelMetAfspraken voor achterBij laatst bedrag netto (alle.map f) = alle.map (krijgtNaRang voor bedrag netto alle) := by
  simp [verdeelMetAfspraken, bijAchterstelling, hf, krijgtNaRang_map voor bedrag f hv hb]

/-- **Een kring kan langer zijn dan drie**: van vier schuldeisers gaat ieder alleen voor wie twee of meer plaatsen lager staat. Bij een tekort zit iedereen erin; is er precies genoeg, of niets, dan staat het antwoord toch vast. Van twee vorderingen van een cent krijgt bij een opbrengst van een cent niemand een hele. -/
theorem art3_277_langeKring : let voor (a b : Nat) : Bool := decide (a + 2 ≤ b); let uit (netto : Nat) := [0, 1, 2, 3].map (krijgtNaRang voor (fun _ => 10) netto [0, 1, 2, 3])
    uit 40 = List.replicate 4 (some 10) ∧ uit 39 = List.replicate 4 none ∧ uit 1 = List.replicate 4 none ∧ uit 0 = List.replicate 4 (some 0) ∧ [5, 6].map (krijgtNaRang voor (fun _ => 1) 1 [5, 6]) = [some 0, some 0] := by decide +kernel

/-- Bij wie een schuldeiser zich bij overeenkomst met de schuldenaar achterstelt (art. 3:277 lid 2). -/
@[artikel "3:277" 2]
inductive Achterstelling where
  | geen
  | bijAllen
  /-- Bij "bepaalde andere schuldeisers", met hun nummer. -/
  | bij (nummers : List Nat)
  deriving DecidableEq, Repr

@[artikel "3:277" 2]
def Achterstelling.geldtVoor : Achterstelling → Nat → Bool
  | .geen, _ => false
  | .bijAllen, _ => true
  | .bij nummers, n => nummers.contains n

/-- Een vordering in de verdeling, met de rang die de wet haar geeft en een afgesproken achterstelling. -/
@[artikel "3:277" 1, artikel "3:277" 2]
structure Rangvordering where
  nummer : Nat
  bedrag : Nat
  grond : Voorranggrond := .geen
  achterstelling : Achterstelling := .geen
  deriving DecidableEq, Repr

/-- Gaat `a` voor op `b`, als `wettelijk` zegt of de wet `a` voor laat gaan? Dat geldt, tenzij precies een van de twee zich bij allen heeft achtergesteld: die komt na de ander (art. 3:277 lid 2). Een achterstelling bij bepaalde schuldeisers telt hier niet mee, want zij verandert de rang tegenover anderen niet (`Rangvordering.achterBij`). -/
@[artikel "3:277" 2]
def Rangvordering.metAchterstelling (a b : Rangvordering) (wettelijk : Bool) : Bool :=
  if (a.achterstelling == .bijAllen) == (b.achterstelling == .bijAllen) then wettelijk else b.achterstelling == .bijAllen

/-- Een achterstelling laat de voorrang nooit twee kanten op werken. -/
theorem Rangvordering.metAchterstelling_asymmetrisch (a b : Rangvordering) (p q : Bool) (h : p = true → q = false) (hab : a.metAchterstelling b p = true) : b.metAchterstelling a q = false := by
  unfold metAchterstelling at *
  cases ha : a.achterstelling == .bijAllen <;> cases hb : b.achterstelling == .bijAllen <;> simp_all

/-- Gaat vordering `a` voor op `b`? De rang van Boek 3, met een achterstelling bij allen. -/
@[artikel "3:277" 2, artikel "3:278" 1]
def Rangvordering.gaatVoor (a b : Rangvordering) : Bool := a.metAchterstelling b (a.grond.gaatVoor b.grond)

/-- Ook met een achterstelling werkt voorrang nooit twee kanten op. -/
theorem Rangvordering.gaatVoor_asymmetrisch (a b : Rangvordering) (h : a.gaatVoor b = true) : b.gaatVoor a = false :=
  metAchterstelling_asymmetrisch a b _ _ (Voorranggrond.gaatVoor_asymmetrisch a.grond b.grond) h

/-- Art. 3:277 lid 2: heeft `a` zich "jegens (…) bepaalde andere schuldeisers", onder wie `b`, achtergesteld? -/
@[artikel "3:277" 2]
def Rangvordering.achterBij (a b : Rangvordering) : Bool := a.achterstelling != .bijAllen && a.achterstelling.geldtVoor b.nummer && a.nummer != b.nummer

/-- Niemand stelt zich bij zichzelf achter. -/
theorem Rangvordering.achterBij_zelf (a : Rangvordering) : a.achterBij a = false := by simp [achterBij]

/-- Dezelfde vordering als er geen achterstelling bij bepaalde schuldeisers was afgesproken. -/
def Rangvordering.zonderAfspraak (v : Rangvordering) : Rangvordering := { v with achterstelling := if v.achterstelling = .bijAllen then .bijAllen else .geen }

/-- Wat ieder uit de netto-opbrengst krijgt, in de volgorde van `alle`: eerst naar de rang, dan gaan bij een achterstelling bij bepaalde schuldeisers de genoemden voor (`verdeelMetAfspraken`, met de leeskeuze). `none`: zijn deel staat niet vast, omdat er te weinig is voor een kring in de wettelijke rang (`art3_281_kring`), of omdat dit model de achterstellingen samen niet aankan (`naAchterstelling`). -/
@[artikel "3:277" 1, artikel "3:277" 2, artikel "3:278" 1]
def Rangvordering.verdeling (netto : Nat) (alle : List Rangvordering) : List (Option Nat) := verdeelMetAfspraken Rangvordering.gaatVoor Rangvordering.achterBij (·.achterstelling == .bijAllen) (·.bedrag) netto alle

private theorem Rangvordering.verdeling_zonderAfspraak (netto : Nat) (alle : List Rangvordering) : verdeling netto (alle.map zonderAfspraak) = alle.map (krijgtNaRang gaatVoor (·.bedrag) netto alle) := by
  refine verdeelMetAfspraken_weggedacht _ _ _ _ zonderAfspraak (fun x y => ?_) (fun _ => rfl) (fun x y => ?_) netto alle
  · have ne : ∀ a : Achterstelling, a ≠ .bijAllen → (a == .bijAllen) = false := fun _ h => beq_eq_false_iff_ne.2 h
    by_cases hx : x.achterstelling = .bijAllen <;> by_cases hy : y.achterstelling = .bijAllen <;> simp [ne, gaatVoor, metAchterstelling, zonderAfspraak, hx, hy]
  · by_cases hx : x.achterstelling = .bijAllen <;> simp [achterBij, zonderAfspraak, Achterstelling.geldtVoor, hx]

/-- **Welke voorrang en achterstelling de schuldeisers ook hebben, samen krijgen zij nooit meer dan de netto-opbrengst, en is er genoeg voor allen, dan krijgt ieder alles** (art. 3:277). Wie voor alle anderen gaat en buiten elke achterstelling staat, zoals een eerste hypotheekhouder, krijgt zijn vordering of alles wat er is, ook als onder hem een kring zit. -/
theorem art3_277_naarRang (netto : Nat) (alle : List Rangvordering) (v : Rangvordering) : ((Rangvordering.verdeling netto alle).map (·.getD 0)).sum ≤ netto ∧
    ((alle.map (·.bedrag)).sum ≤ netto → Rangvordering.verdeling netto alle = alle.map fun x => some x.bedrag) ∧
    ((∀ x ∈ alle, v.gaatVoor x = true ∧ v.achterBij x = false ∧ x.achterBij v = false) → (Rangvordering.verdeling netto (v :: alle))[0]? = some (some (min netto v.bedrag))) := by
  refine ⟨verdeelMetAfspraken_nietMeer _ _ _ _ netto alle, verdeelMetAfspraken_genoeg _ _ _ _ netto alle, fun h => ?_⟩
  rw [Rangvordering.verdeling, verdeelMetAfspraken_derde _ _ _ _ netto (v :: alle) 0 v rfl fun y hy => ?_, krijgtNaRang_eerste _ _ netto v alle (fun x => ?_) (fun x hx => (h x hx).1) fun x hx => v.gaatVoor_asymmetrisch x (h x hx).1]
  · exact Bool.eq_false_iff.2 fun hx => by simp [x.gaatVoor_asymmetrisch x hx] at hx
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨y.achterBij_zelf, y.achterBij_zelf⟩
    · exact (h y hy).2

/-- **Een derde merkt niets van een achterstelling bij een ander** (art. 3:277 lid 2: "jegens (…) bepaalde andere schuldeisers"): wie zich niet achterstelde en niet is genoemd, krijgt precies wat hij zonder die afspraken had gekregen, waar hij ook in de rang staat. -/
theorem art3_277_lid2_derde (netto : Nat) (alle : List Rangvordering) (i : Nat) (v : Rangvordering) (hi : alle[i]? = some v) (h : ∀ y ∈ alle, v.achterBij y = false ∧ y.achterBij v = false) :
    (Rangvordering.verdeling netto alle)[i]? = (Rangvordering.verdeling netto (alle.map Rangvordering.zonderAfspraak))[i]? := by
  rw [Rangvordering.verdeling_zonderAfspraak, Rangvordering.verdeling, verdeelMetAfspraken_derde _ _ _ _ netto alle i v hi h]; simp [hi]

/-- **Een achterstelling bij bepaalde schuldeisers verschuift alleen geld**: samen krijgen zij nooit meer dan zonder die afspraken, en staat ieders deel vast, dan evenveel, op hooguit een cent per betrokkene na (afronding). -/
theorem art3_277_lid2_totaal (netto : Nat) (alle : List Rangvordering) : let som (l : List Rangvordering) := ((Rangvordering.verdeling netto l).map (·.getD 0)).sum
    som alle ≤ som (alle.map Rangvordering.zonderAfspraak) ∧ ((∀ d ∈ Rangvordering.verdeling netto alle, d.isSome) →
      som (alle.map Rangvordering.zonderAfspraak) ≤ som alle + (alle.filter (bijAchterstelling Rangvordering.achterBij (·.bedrag) alle)).length) := by
  simp only [Rangvordering.verdeling_zonderAfspraak, List.map_map]
  exact ⟨(verdeelMetAfspraken_totaal _ _ _ _ netto alle).1, (verdeelMetAfspraken_totaal _ _ _ _ netto alle).2.2⟩

/-- **In welke volgorde de schuldeisers ook staan, ieder krijgt hetzelfde** (art. 3:277). -/
theorem art3_277_volgorde (netto : Nat) (l m : List Rangvordering) (h : l.Perm m) : ∃ krijgt : Rangvordering → Option Nat, Rangvordering.verdeling netto l = l.map krijgt ∧ Rangvordering.verdeling netto m = m.map krijgt :=
  verdeelMetAfspraken_volgorde _ _ _ _ netto h

/-- **Stelt de familie zich alleen bij de bank achter, dan gaat haar deel naar de bank en houdt de winkel het zijne** (art. 3:277 lid 2). Elk heeft 10 te vorderen: bij 15 krijgen zij 10, niets en 5, bij 20 blijft er voor de familie 2 over. Noemt zij ook de winkel, dan delen bank en winkel haar deel.
Stelt een eerste hypotheekhouder zich achter bij een gewone schuldeiser, dan houdt de tweede hypotheekhouder zijn 100; noemt hij hen allebei, dan gaat de tweede hypotheekhouder voor. -/
theorem art3_277_lid2_jegens : let bank : Rangvordering := { nummer := 1, bedrag := 10 }; let familie (l : List Nat) : Rangvordering := { nummer := 2, bedrag := 10, achterstelling := .bij l }; let winkel : Rangvordering := { nummer := 3, bedrag := 10 }
    let eerste (l : List Nat) : Rangvordering := { nummer := 4, bedrag := 100, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 1 }, achterstelling := .bij l }; let tweede : Rangvordering := { nummer := 5, bedrag := 100, grond := .pandOfHypotheek { rang := 1, gevestigdOp := 2 } }; let gewoon : Rangvordering := { nummer := 6, bedrag := 100 }; let uit := Rangvordering.verdeling
    uit 15 [bank, familie [1], winkel] = [some 10, some 0, some 5] ∧ uit 20 [bank, familie [1], winkel] = [some 10, some 2, some 6] ∧ uit 18 [bank, familie [1, 3], winkel] = [some 9, some 0, some 9] ∧ uit 30 [bank, familie [1], winkel] = [some 10, some 10, some 10] ∧
    uit 200 [eerste [6], tweede, gewoon] = [some 0, some 100, some 100] ∧ uit 299 [eerste [6], tweede, gewoon] = [some 99, some 100, some 100] ∧ uit 100 [eerste [5, 6], gewoon, tweede] = [some 0, some 0, some 100] := by decide +kernel

/-- **Staan familie en vriend allebei achter bij de bank, dan delen zij gelijk in wat de bank overlaat** (art. 3:277 lid 1 en 2). Elk heeft 10 te vorderen: is de pot niet meer dan 10, dan is alles voor de bank, bij 12 krijgen familie en vriend elk 1, bij 15 elk 2. Bij 10 krijgt de bank 9, omdat de drie delen van de wet eerst op hele centen worden afgerond. Een winkel die er buiten staat, houdt zijn deel. Heeft de familie pand, dan gaat zij voor de vriend, maar niet voor de bank. Een vordering van nul doet niet mee. -/
theorem art3_277_lid2_zelfdeGenoemden : let bank : Rangvordering := { nummer := 1, bedrag := 10 }; let familie : Rangvordering := { nummer := 2, bedrag := 10, achterstelling := .bij [1] }; let vriend : Rangvordering := { nummer := 3, bedrag := 10, achterstelling := .bij [1] }; let winkel : Rangvordering := { nummer := 4, bedrag := 10 }; let uit := Rangvordering.verdeling
    [9, 10, 12, 15, 27, 30].map (uit · [bank, familie, vriend]) = [[some 9, some 0, some 0], [some 9, some 0, some 0], [some 10, some 1, some 1], [some 10, some 2, some 2], [some 10, some 8, some 8], [some 10, some 10, some 10]] ∧
    uit 20 [bank, familie, vriend, winkel] = [some 10, some 2, some 2, some 5] ∧ uit 16 [{ familie with grond := .pandOfHypotheek { rang := 0, gevestigdOp := 1 } }, vriend, bank] = [some 6, some 0, some 10] ∧
    uit 15 [bank, familie, vriend, { winkel with bedrag := 0, achterstelling := .bij [2] }] = [some 10, some 2, some 2, some 0] := by decide +kernel

/-- **Noemen de achtergestelden niet dezelfde schuldeisers, of is een genoemde zelf achtergesteld, dan geeft dit model bij een tekort geen bedrag** (`naAchterstelling`); een winkel die er buiten staat, houdt zijn deel. Nummer 1 staat achter bij 2 en 3, en 2 bij 3; of 2 staat achter bij 1 en 3, terwijl 3 bij allen achterstaat; of twee staan achter bij elkaar.
Is er genoeg, of niets, dan staat ieders deel vast. Ook in een kring met een tekort blijft het deel open, al nam de afspraak de kring weg. -/
theorem art3_277_lid2_grens : let v (n : Nat) (a : Achterstelling) : Rangvordering := { nummer := n, bedrag := 100, achterstelling := a }; let uit := Rangvordering.verdeling; let keten := [v 1 (.bij [2, 3]), v 2 (.bij [3]), v 3 .geen]
    let garage (a : Achterstelling) : Rangvordering := { nummer := 1, bedrag := 10, grond := .bearbeiding 10, achterstelling := a }; let pand : Rangvordering := { nummer := 2, bedrag := 10, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 5, stil := true } }; let ander : Rangvordering := { nummer := 3, bedrag := 10, grond := .bijzonderVoorrecht 5 }
    [0, 100, 299, 300].map (uit · keten) = [List.replicate 3 (some 0), List.replicate 3 none, List.replicate 3 none, List.replicate 3 (some 100)] ∧ uit 100 keten.reverse = List.replicate 3 none ∧ uit 200 (v 4 .geen :: keten) = [some 50, none, none, none] ∧
    uit 200 [v 1 (.bij [3]), v 2 (.bij [4]), v 3 .geen, v 4 .geen] = List.replicate 4 none ∧
    uit 150 [v 1 .geen, v 2 (.bij [1, 3]), v 3 .bijAllen] = List.replicate 3 none ∧ uit 100 [v 1 (.bij [2]), v 2 (.bij [1])] = [none, none] ∧
    [15, 29, 30].map (uit · [garage (.bij [2, 3]), pand, ander]) = [List.replicate 3 none, List.replicate 3 none, List.replicate 3 (some 10)] ∧ uit 15 [garage .bijAllen, pand, ander] = [some 0, some 10, some 5] := by decide +kernel

/-- **Wie zich achterstelde bij iemand die niets meer te vorderen heeft, houdt gewoon zijn deel**, en staat de afspraak van een ander niet in de weg: bij 20 krijgt de bank 10, de familie die achter haar staat 2 en de winkel 6. Heeft die ander nog een cent te vorderen, dan telt de afspraak wel en geeft dit model bij een tekort
geen bedrag (`naAchterstelling`). -/
theorem art3_277_lid2_nietsTeVorderen : let v (n bedrag : Nat) (a : Achterstelling) : Rangvordering := { nummer := n, bedrag, achterstelling := a }; let uit (rest : Nat) := Rangvordering.verdeling 20 [v 1 10 (.bij [2]), v 2 10 .geen, v 3 10 (.bij [4]), v 4 rest .geen]
    uit 0 = [some 2, some 10, some 6, some 0] ∧ uit 1 = List.replicate 4 none := by decide +kernel

/-- **Een kring raakt alleen wie erin zit, en alleen bij een tekort.** Garage, stil pand en een ander voorrecht vormen een kring (`art3_281_kring`); ieder heeft 10 te vorderen. Bij 30 krijgt ieder 10, bij 29 staat hun verdeling niet vast. Wie de auto daarna van de sloop redde, krijgt zijn 100 altijd: bij een opbrengst van 100 krijgen de anderen niets, bij 101 of 129 staat hun deel niet vast.
Wie bij allen is achtergesteld, krijgt pas na de kring. Is het pand al afgelost, dan is er geen kring meer en delen de andere twee gelijk. Stelde de garage zich achter bij een winkel, dan staat ook het deel van de winkel niet vast. -/
theorem art3_277_buitenKring : let garage : Rangvordering := { nummer := 1, bedrag := 10, grond := .bearbeiding 10 }; let pand : Rangvordering := { nummer := 2, bedrag := 10, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 5, stil := true } }; let ander : Rangvordering := { nummer := 3, bedrag := 10, grond := .bijzonderVoorrecht 5 }
    let redder : Rangvordering := { nummer := 4, bedrag := 100, grond := .kostenBehoud 20 }; let laatst : Rangvordering := { nummer := 5, bedrag := 10, achterstelling := .bijAllen }; let winkel : Rangvordering := { nummer := 6, bedrag := 10 }; let uit := Rangvordering.verdeling
    uit 30 [garage, pand, ander] = [some 10, some 10, some 10] ∧ uit 29 [garage, pand, ander] = [none, none, none] ∧ uit 100 [garage, redder, pand, ander] = [some 0, some 100, some 0, some 0] ∧ [101, 129].map (uit · [garage, redder, pand, ander]) = List.replicate 2 [none, some 100, none, none] ∧
    uit 35 [laatst, garage, pand, ander] = [some 5, some 10, some 10, some 10] ∧ uit 25 [laatst, garage, pand, ander] = [some 0, none, none, none] ∧ uit 10 [garage, { pand with bedrag := 0 }, ander] = [some 5, some 0, some 5] ∧
    uit 15 [garage, pand, ander, winkel] = [none, none, none, some 0] ∧ uit 15 [{ garage with achterstelling := .bij [6] }, pand, ander, winkel] = [none, none, none, none] := by decide +kernel

/-- Een faillissementsboedel in het klein: 100 opbrengst, bank 70 met pand, werknemers 20, twee leveranciers met 30 en 10. De leveranciers krijgen een kwart. De groepen volgen uit de rang, en geven hetzelfde als `verdeelOpbrengst`. -/
theorem art3_278_voorbeeld : let loon := (Boedelvordering.loon 2024).grond (Datum.nr ⟨2024, 2, 9⟩)
    Rangvordering.verdeling 100 [⟨1, 30, .geen, .geen⟩, ⟨2, 70, .pandOfHypotheek { rang := 0, gevestigdOp := 1 }, .geen⟩, ⟨3, 10, .geen, .geen⟩, ⟨4, 20, loon, .geen⟩] = [some 7, some 70, some 2, some 20] ∧ verdeelOpbrengst 100 [[70], [20], [30, 10]] = [[70], [20], [7, 2]] := by decide +kernel

/-- **Wie zich bij allen achterstelt, komt na iedereen, ook al had hij een pandrecht** (art. 3:277 lid 2). Stellen twee zich bij allen achter, dan geldt tussen hen de rang van de wet. Wie zich alleen bij de bank achterstelt, houdt tegenover de andere schuldeisers zijn rang. -/
theorem art3_277_lid2_bijAllen (g : Voorranggrond) (z : Zekerheidsrecht) (a b : Rangvordering) (ha : a.achterstelling = .bijAllen) (hb : b.achterstelling ≠ .bijAllen) (l : List Nat) : b.gaatVoor a = true ∧ a.gaatVoor b = false ∧
    ({ nummer := 5, bedrag := 100, grond := .pandOfHypotheek z, achterstelling := .bijAllen } : Rangvordering).gaatVoor { nummer := 4, bedrag := 100, achterstelling := .bijAllen } = true ∧
    ({ nummer := 2, bedrag := 100, grond := g, achterstelling := .bij l } : Rangvordering).gaatVoor { nummer := 3, bedrag := 100 } = g.gaatVoor .geen ∧
    Rangvordering.verdeling 250 [{ nummer := 1, bedrag := 100 }, { nummer := 3, bedrag := 100 }, { nummer := 4, bedrag := 100, achterstelling := .bijAllen }] = [some 100, some 100, some 50] := by
  refine ⟨?_, ?_, ?_, rfl, by decide +kernel⟩ <;> simp [Rangvordering.gaatVoor, Rangvordering.metAchterstelling, ha, hb, Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap]

/-- **De aannemer en de vereniging krijgen volgens hun rang 800 en 200 van 1000**, net als in `art3_286_verdeling`. De bank met hypotheek op het appartement gaat voor allebei. -/
theorem art3_286_naarRang : let aannemer : Rangvordering := { nummer := 1, bedrag := 800, grond := .bearbeiding 6 }; let vereniging : Rangvordering := { nummer := 2, bedrag := 500, grond := .bijdragen 5 }; let bank : Rangvordering := { nummer := 3, bedrag := 600, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 1 } }
    Rangvordering.verdeling 1000 [aannemer, vereniging] = [some 800, some 200] ∧ Rangvordering.verdeling 1000 [aannemer, vereniging, bank] = [some 400, some 0, some 600] := by decide +kernel

/-- **De rang per paar kan een kring geven, en is er dan te weinig, dan zegt de wet niet hoe er wordt verdeeld.** De garage gaat voor het stille pand (art. 3:285 lid 2), het stille pand voor een ander voorrecht op de auto (art. 3:279), en dat andere voorrecht staat gelijk met de garage (art. 3:281 lid 1). -/
theorem art3_281_kring : let garage : Rangvordering := { nummer := 1, bedrag := 10, grond := .bearbeiding 10 }; let pand : Rangvordering := { nummer := 2, bedrag := 10, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 5, stil := true } }; let ander : Rangvordering := { nummer := 3, bedrag := 10, grond := .bijzonderVoorrecht 5 }
    garage.gaatVoor pand = true ∧ pand.gaatVoor ander = true ∧ garage.gaatVoor ander = false ∧ ander.gaatVoor garage = false ∧ Rangvordering.verdeling 15 [garage, pand, ander] = [none, none, none] ∧ Rangvordering.verdeling 15 [garage, pand] = [some 10, some 5] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
