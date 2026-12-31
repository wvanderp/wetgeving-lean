import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig

/-!
# Burgerlijk Wetboek Boek 3, titel 10: verhaal, voorrang en retentierecht (art. 3:276–3:295)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`verdeelOpbrengst` verdeelt een executieopbrengst over groepen schuldeisers: een groep komt pas aan de beurt als de vorige vol is betaald, en binnen een groep krijgt ieder naar evenredigheid (art. 3:277). Wie voorgaat, volgt per paar uit `Voorranggrond.gaatVoor` (art. 3:278–3:281) met de uitzonderingen
van art. 3:284–3:287 en 3:292, en uit een afgesproken achterstelling (`Rangvordering.gaatVoor`). `Rangvordering.krijgt` rekent daarmee uit wat ieder krijgt. De vergoeding van art. 3:282 heeft een eigen plaats en loopt apart (`art3_282_vergoeding`, en `metVergoedingen` bij de hypotheek).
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
  /-- Het recht op afdracht van de tussenpersoon die de premie voorschoot (art. 7:936 lid 2). -/
  | afdrachtTussenpersoon (verplichteVerzekering : Bool)
  /-- Elk ander recht, zoals pand of beslag. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:287 lid 2: kan de derde dit recht aan het slachtoffer tegenwerpen? Alleen het recht op afdracht, en dat bestaat niet bij een verplichte aansprakelijkheidsverzekering (art. 7:936 lid 4 onder b). Art. 7:936 staat nog niet in Lean; ook bij een polis aan toonder of order kan dat recht ontbreken (lid 4 onder a), en dat is hier niet uitgewerkt. -/
@[artikel "3:287" 2]
def Polisrecht.tegenwerpbaar : Polisrecht → Bool
  | .afdrachtTussenpersoon verplicht => !verplicht
  | .ander => false

/-- **Alleen de tussenpersoon die de premie voorschoot, gaat voor het slachtoffer**, en bij een verplichte verzekering, zoals die van een auto, ook hij niet. -/
theorem art3_287_tussenpersoon (v : Bool) : (Polisrecht.afdrachtTussenpersoon v).tegenwerpbaar = !v ∧ Polisrecht.ander.tegenwerpbaar = false := ⟨rfl, rfl⟩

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

/-- Waarom een vordering voorgaat (art. 3:278 lid 1). De dag is die waarop de vordering ontstond, of waarop de kosten zijn gemaakt. Of het voorrecht bestaat, toetsen `Behoudskosten.grond`, `Bearbeiding.grond`, `bijdragegrond` en `Boedelvordering.grond`. -/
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
Leeskeuze: tussen retentierecht en kosten tot behoud geldt geen van beide regels, zodat zij gelijk staan; de tekst regelt die samenloop niet. -/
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
De rang geldt per paar. Met drie of meer schuldeisers kan zo een kring ontstaan (`art3_281_kring`); de wet zegt niet hoe dan wordt verdeeld. -/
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

/-- **De garage die de auto vasthoudt, gaat voor de bank tegen wie zij dat mag, en komt na de bank tegen wie zij dat niet mag** (art. 3:292). Voor de andere schuldeisers gaat zij altijd, zolang zij het retentierecht heeft; zonder dat recht is zij een gewone schuldeiser. -/
theorem art3_292_perPand (r : Retentie) (z : Zekerheidsrecht) (d : Dag) (p : Nat) : let garage := Voorranggrond.retentie r; let bank := Voorranggrond.pandOfHypotheek z
    garage.gaatVoor bank = r.werktTegen (.rechthebbende z.gevestigdOp) ∧ bank.gaatVoor garage = !r.werktTegen (.rechthebbende z.gevestigdOp) ∧
    [Voorranggrond.bearbeiding d, .bijdragen d, .opVerzekering d, .bijzonderVoorrecht d, .algemeenVoorrecht p, .geen].map garage.gaatVoor = List.replicate 6 r.magOpschorten ∧ Voorranggrond.geen.gaatVoor garage = false ∧ (Voorranggrond.algemeenVoorrecht p).gaatVoor garage = !r.magOpschorten := by
  have hw : r.werktTegen (.rechthebbende z.gevestigdOp) = true → r.magOpschorten = true := by simp only [Retentie.werktTegen, Bool.and_eq_true]; exact fun h => h.1
  cases hm : r.magOpschorten <;> cases hb : r.werktTegen (.rechthebbende z.gevestigdOp) <;> simp_all [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap]

/-- **Een retentierecht en kosten tot behoud staan gelijk** (leeskeuze), wat er ook eerder was. -/
theorem art3_292_naastBehoud (r : Retentie) (k : Dag) (h : r.magOpschorten = true) : (Voorranggrond.retentie r).gaatVoor (.kostenBehoud k) = false ∧ (Voorranggrond.kostenBehoud k).gaatVoor (.retentie r) = false := by
  simp [Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap, h]

/-- **Kinderalimentatie gaat voor gewone schulden, maar sluit achteraan bij de voorrechten op alle goederen.** Elk ander voorrecht van art. 3:288 gaat voor, ook het loon. -/
theorem art3_288_f_laatste (v : AlgemeenVoorrecht) (p k : Nat) (h : v.plaats = some p) (hk : AlgemeenVoorrecht.kinderalimentatie.plaats = some k) (hv : v ≠ .kinderalimentatie) :
    (Voorranggrond.algemeenVoorrecht p).gaatVoor (.algemeenVoorrecht k) = true ∧ (Voorranggrond.algemeenVoorrecht k).gaatVoor .geen = true := by
  cases v <;> simp [AlgemeenVoorrecht.plaats] at h hk hv <;> subst h hk <;> decide

/-! ## Verdelen naar rang (art. 3:277 en 3:278) -/

/-- Zijn de schuldeisers met deze voorrang op één rij te zetten? Gaat `a` voor `c`, dan moet elke ander achter `a` of voor `c` staan. Anders is er een kring. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def rangSluit {α : Type} (voor : α → α → Bool) (alle : List α) : Bool := alle.all fun a => alle.all fun b => alle.all fun c => !voor a c || voor a b || voor b c

/-- Art. 3:277 lid 1: wat schuldeiser `s` krijgt: eerst wie voorgaat, daarna deelt hij naar evenredigheid met wie gelijk staat. `none`: de voorrang vormt een kring en de wet geeft geen verdeling. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def krijgtNaRang {α : Type} (voor : α → α → Bool) (bedrag : α → Nat) (netto : Nat) (alle : List α) (s : α) : Option Nat :=
  let som (l : List α) := (l.map bedrag).sum
  if rangSluit voor alle then some (min (bedrag s) ((netto - som (alle.filter (voor · s))) * bedrag s / som (alle.filter fun x => !voor x s && !voor s x))) else none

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

/-- Gaat vordering `a` voor op `b`? De wettelijke rang, tenzij precies een van de twee zich bij de ander heeft achtergesteld (art. 3:277 lid 2). Leeskeuze: stelden zij zich allebei bij elkaar achter, dan geldt tussen hen de wettelijke rang. -/
@[artikel "3:277" 2, artikel "3:278" 1]
def Rangvordering.gaatVoor (a b : Rangvordering) : Bool :=
  if a.achterstelling.geldtVoor b.nummer == b.achterstelling.geldtVoor a.nummer then a.grond.gaatVoor b.grond else b.achterstelling.geldtVoor a.nummer

/-- Wat vordering `v` uit de netto-opbrengst krijgt (`krijgtNaRang`). -/
@[artikel "3:277" 1, artikel "3:277" 2, artikel "3:278" 1]
def Rangvordering.krijgt (netto : Nat) (alle : List Rangvordering) (v : Rangvordering) : Option Nat := krijgtNaRang Rangvordering.gaatVoor (·.bedrag) netto alle v

/-- Een faillissementsboedel in het klein: 100 opbrengst, bank 70 met pand, werknemers 20, twee leveranciers met 30 en 10. De leveranciers krijgen een kwart. De groepen volgen uit de rang, en geven hetzelfde als `verdeelOpbrengst`. -/
theorem art3_278_voorbeeld : let loon := (Boedelvordering.loon 2024).grond (Datum.nr ⟨2024, 2, 9⟩); let alle : List Rangvordering := [⟨1, 30, .geen, .geen⟩, ⟨2, 70, .pandOfHypotheek { rang := 0, gevestigdOp := 1 }, .geen⟩, ⟨3, 10, .geen, .geen⟩, ⟨4, 20, loon, .geen⟩]
    alle.map (·.krijgt 100 alle) = [some 7, some 70, some 2, some 20] ∧ verdeelOpbrengst 100 [[70], [20], [30, 10]] = [[70], [20], [7, 2]] := by decide +kernel

/-- **Wie zich alleen bij de bank achterstelt, staat nog gelijk met de andere schuldeisers** (art. 3:277 lid 2). Wie dat bij allen doet, komt na iedereen, ook al had hij een pandrecht. Stellen twee zich bij allen achter, dan geldt tussen hen de rang van de wet. -/
theorem art3_277_lid2_alleenBank (g : Voorranggrond) (z : Zekerheidsrecht) : let bank : Rangvordering := { nummer := 1, bedrag := 100 }; let familie : Rangvordering := { nummer := 2, bedrag := 100, achterstelling := .bij [1] }; let winkel : Rangvordering := { nummer := 3, bedrag := 100 }; let laatst : Rangvordering := { nummer := 4, bedrag := 100, grond := g, achterstelling := .bijAllen }
    bank.gaatVoor familie = true ∧ familie.gaatVoor bank = false ∧ winkel.gaatVoor familie = false ∧ familie.gaatVoor winkel = false ∧ [bank, winkel].map (·.gaatVoor laatst) = [true, true] ∧ [bank, winkel].map laatst.gaatVoor = [false, false] ∧
    ({ laatst with nummer := 5, grond := .pandOfHypotheek z } : Rangvordering).gaatVoor { laatst with grond := .geen } = true ∧
    (let alle : List Rangvordering := [bank, winkel, ⟨4, 100, .geen, .bijAllen⟩]; alle.map (·.krijgt 250 alle) = [some 100, some 100, some 50]) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [Rangvordering.gaatVoor, Achterstelling.geldtVoor, Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap], by decide⟩

/-- **De aannemer en de vereniging krijgen volgens hun rang 800 en 200 van 1000**, net als in `art3_286_verdeling`. De bank met hypotheek op het appartement gaat voor allebei. -/
theorem art3_286_naarRang : let aannemer : Rangvordering := { nummer := 1, bedrag := 800, grond := .bearbeiding 6 }; let vereniging : Rangvordering := { nummer := 2, bedrag := 500, grond := .bijdragen 5 }; let bank : Rangvordering := { nummer := 3, bedrag := 600, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 1 } }
    [aannemer, vereniging].map (·.krijgt 1000 [aannemer, vereniging]) = [some 800, some 200] ∧ [aannemer, vereniging, bank].map (·.krijgt 1000 [aannemer, vereniging, bank]) = [some 400, some 0, some 600] := by decide

/-- **De rang per paar kan een kring geven, en dan zegt de wet niet hoe er wordt verdeeld.** De garage gaat voor het stille pand (art. 3:285 lid 2), het stille pand voor een ander voorrecht op de auto (art. 3:279), en dat andere voorrecht staat gelijk met de garage (art. 3:281 lid 1). Ook wie zich alleen bij de bank
achterstelt, terwijl een derde met allebei gelijk staat, geeft een kring (art. 3:277 lid 2). -/
theorem art3_281_kring : let garage : Rangvordering := { nummer := 1, bedrag := 10, grond := .bearbeiding 10 }; let pand : Rangvordering := { nummer := 2, bedrag := 10, grond := .pandOfHypotheek { rang := 0, gevestigdOp := 5, stil := true } }; let ander : Rangvordering := { nummer := 3, bedrag := 10, grond := .bijzonderVoorrecht 5 }
    let bank : Rangvordering := { nummer := 4, bedrag := 10 }; let familie : Rangvordering := { nummer := 5, bedrag := 10, achterstelling := .bij [4] }; let winkel : Rangvordering := { nummer := 6, bedrag := 10 }
    garage.gaatVoor pand = true ∧ pand.gaatVoor ander = true ∧ garage.gaatVoor ander = false ∧ ander.gaatVoor garage = false ∧ garage.krijgt 15 [garage, pand, ander] = none ∧ garage.krijgt 15 [garage, pand] = some 10 ∧ pand.krijgt 15 [garage, pand] = some 5 ∧
    familie.krijgt 15 [bank, familie, winkel] = none ∧ familie.krijgt 15 [bank, familie] = some 5 := by decide

end Wetgeving.BurgerlijkWetboek
