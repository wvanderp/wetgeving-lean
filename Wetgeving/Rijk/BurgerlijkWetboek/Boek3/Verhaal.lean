import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Bezit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig

/-!
# Burgerlijk Wetboek Boek 3, titel 10: verhaal, voorrang en retentierecht (art. 3:276–3:295)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`verdeelOpbrengst` verdeelt een executieopbrengst over groepen schuldeisers: een groep komt pas aan de beurt als de vorige vol is betaald, en binnen een groep krijgt ieder naar evenredigheid (art. 3:277). `Voorranggrond.trap` zet een vordering in een groep (art. 3:278–3:281 en 3:284–3:289). Andere wetten kennen meer
voorrechten en uitzonderingen, zoals het voorrecht van de fiscus; die staan hier niet. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Verhaal en gelijkheid (art. 3:276 en 3:277) -/

/-- Art. 3:276: is dit goed voor de schuldeiser bereikbaar? Alles van de schuldenaar, tenzij wet of overeenkomst anders bepaalt; niets van een ander. -/
@[artikel "3:276"]
def art3_276_verhaalbaar (vanSchuldenaar uitgezonderdDoorWetOfOvereenkomst : Bool) : Bool := vanSchuldenaar && !uitgezonderdDoorWetOfOvereenkomst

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

/-! ## Voorrang (art. 3:278–3:281 en 3:288–3:289) -/

/-- De voorrechten op alle goederen, in de volgorde van art. 3:288. -/
@[artikel "3:278" 2, artikel "3:288", artikel "3:289" 1, artikel "3:289" 2]
inductive AlgemeenVoorrecht where
  /-- a: aanvraag van het uitgesproken faillissement en vereffening buiten faillissement. -/
  | aanvraagFaillissement
  /-- b: lijkbezorging, voor zover passend bij de omstandigheden van de overledene. -/
  | lijkbezorging
  /-- c: vervallen pensioentermijnen, niet ouder dan een jaar. -/
  | vervallenPensioen
  /-- d: toekomstige pensioentermijnen; niet voor een bestuurder van de rechtspersoon. -/
  | toekomstigPensioen
  /-- e: loon over dit en het vorige kalenderjaar en vergoedingen bij het einde van het dienstverband. -/
  | loon
  /-- f (sinds 1 juli 2025): uitkeringen voor verzorging en opvoeding van minderjarige kinderen en voor levensonderhoud en studie van kinderen tot 21 jaar. Anders dan bij c en e noemt de wet geen tijdvak. -/
  | kinderalimentatie
  /-- Art. 3:289: heffingen op grond van het (verlopen) EGKS-verdrag, met de rang van de omzetbelasting. Die rang staat in de belastingwetten, niet in Boek 3. -/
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

/-- **De begrafenis gaat voor het loon.** -/
theorem art3_288_volgorde : AlgemeenVoorrecht.lijkbezorging.plaats = some 1 ∧ AlgemeenVoorrecht.loon.plaats = some 4 := ⟨rfl, rfl⟩

/-- **Kinderalimentatie gaat voor gewone schulden, maar sluit achteraan bij de voorrechten op alle goederen.** Elk ander voorrecht van art. 3:288 gaat voor, ook het loon. -/
theorem art3_288_f_laatste (v : AlgemeenVoorrecht) (p : Nat) (h : v.plaats = some p) (hv : v ≠ .kinderalimentatie) : p < 5 ∧ AlgemeenVoorrecht.kinderalimentatie.plaats = some 5 := by
  cases v <;> simp_all [AlgemeenVoorrecht.plaats] <;> omega

/-- Art. 3:288 onder c en e: valt de vordering binnen het tijdvak? Pensioen: niet ouder dan een jaar. Loon: het lopende en het vorige kalenderjaar (`jaarVordering` en `jaarNu`). -/
@[artikel "3:288"]
def art3_288_loonBinnenTijdvak (jaarVordering jaarNu : Nat) : Bool := jaarVordering == jaarNu || jaarVordering + 1 == jaarNu

@[artikel "3:288"]
def art3_288_pensioenBinnenTijdvak (vervallenOp op : Dag) : Bool := decide (op ≤ jarenLater vervallenOp 1)

/-- **Loon van januari vorig jaar is bevoorrecht, pensioen van januari vorig jaar in februari niet meer.** Voor loon telt het kalenderjaar, voor pensioen een vol jaar. -/
theorem art3_288_tijdvak : art3_288_loonBinnenTijdvak 2023 2024 = true ∧ art3_288_pensioenBinnenTijdvak (Datum.nr ⟨2023, 1, 25⟩) (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- Waarom een vordering voorgaat (art. 3:278 lid 1). -/
@[artikel "3:278" 1, artikel "3:278" 2]
inductive Voorranggrond where
  /-- Art. 3:284: kosten tot behoud van het goed. -/
  | kostenBehoud
  /-- Art. 3:292: retentierecht, tegen wie het is in te roepen. -/
  | retentie
  /-- Art. 3:285: bearbeiding van een zaak; `bovenPand`: gaat voor het stille pandrecht (`art3_285_bovenPand`). -/
  | bearbeiding (bovenPand : Bool)
  /-- Pand of hypotheek, met de rang op dit goed (0 is de eerste). -/
  | pandOfHypotheek (rang : Nat)
  /-- Een ander voorrecht op dit goed, zoals art. 3:286 en 3:287. -/
  | bijzonderVoorrecht
  /-- Een voorrecht op alle goederen, met zijn plaats. -/
  | algemeenVoorrecht (plaats : Nat)
  | geen
  /-- Art. 3:277 lid 2: achtergesteld bij alle andere schuldeisers. -/
  | achtergesteld
  deriving DecidableEq, Repr

/-- De groep en de plaats daarin; laag gaat voor. Pand en hypotheek gaan voor voorrecht (art. 3:279), een voorrecht op een bepaald goed voor een voorrecht op alles (art. 3:280), en kosten tot behoud voor alles wat er al was (art. 3:284 lid 2 en 3). Leeskeuze: het retentierecht staat naast de kosten tot behoud;
de tekst regelt die samenloop niet. -/
@[artikel "3:277" 2, artikel "3:279", artikel "3:280", artikel "3:281" 1, artikel "3:281" 2, artikel "3:284" 3, artikel "3:292"]
def Voorranggrond.trap : Voorranggrond → Nat × Nat
  | .kostenBehoud | .retentie => (0, 0)
  | .bearbeiding true => (1, 0)
  | .pandOfHypotheek r => (2, r)
  | .bearbeiding false | .bijzonderVoorrecht => (3, 0)
  | .algemeenVoorrecht p => (4, p)
  | .geen => (5, 0)
  | .achtergesteld => (6, 0)

/-- Gaat vordering `a` voor op `b`? Bij gelijke trap delen zij naar evenredigheid. -/
@[artikel "3:277" 1, artikel "3:278" 1]
def Voorranggrond.gaatVoor (a b : Voorranggrond) : Bool := decide (a.trap.1 < b.trap.1) || (a.trap.1 == b.trap.1 && decide (a.trap.2 < b.trap.2))

/-- **De bank met hypotheek gaat voor de werknemers, en de werknemers voor de leveranciers.** -/
theorem art3_279_bank (r p : Nat) : (Voorranggrond.pandOfHypotheek r).gaatVoor (.algemeenVoorrecht p) = true ∧ (Voorranggrond.algemeenVoorrecht p).gaatVoor .geen = true := by simp [Voorranggrond.gaatVoor, Voorranggrond.trap]

/-- Voorrang werkt nooit twee kanten op. -/
theorem Voorranggrond.gaatVoor_asymmetrisch (a b : Voorranggrond) (h : a.gaatVoor b = true) : b.gaatVoor a = false := by
  simp only [gaatVoor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp only [gaatVoor, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  omega

/-- Een faillissementsboedel in het klein: 100 opbrengst, bank 70 met pand, werknemers 20, twee leveranciers met 30 en 10. De leveranciers krijgen een kwart. -/
theorem art3_278_voorbeeld : verdeelOpbrengst 100 [[70], [20], [30, 10]] = [[70], [20], [7, 2]] := by decide

/-- Art. 3:278 lid 2: een voorrecht kan alleen uit de wet komen; een afspraak met de schuldenaar geeft er geen. Omlaag kan bij afspraak wel (art. 3:277 lid 2). -/
@[artikel "3:277" 2, artikel "3:278" 2]
def art3_278_rangDoorAfspraak (omhoog : Bool) : Bool := !omhoog

/-- Art. 3:282: een beperkt recht dat door de executie vervalt (of het recht van een huurkoper): vergoeding meteen na wie voorging. `waarde`: van het vervallen recht ten tijde van de executie, of de schade van de huurkoper. -/
@[artikel "3:282" 1, artikel "3:282" 2]
def art3_282_vergoeding (netto voorgaand waarde : Nat) : Nat := min (netto - voorgaand) waarde

/-- **De vruchtgebruiker met een recht van na de hypotheek krijgt alleen wat de bank overlaat**, maar gaat daarin wel voor de gewone schuldeisers. -/
theorem art3_282_naBank (n v w : Nat) (h : n ≤ v) : art3_282_vergoeding n v w = 0 := by simp [art3_282_vergoeding]; omega

/-! ## Voorrechten op bepaalde goederen (art. 3:283–3:287) -/

/-- Art. 3:283: het voorrecht gaat over op de vergoeding die in de plaats van het goed komt, zoals van de verzekeraar. -/
@[artikel "3:283"]
def art3_283_opVergoeding (treedtInPlaatsVanGoed : Bool) : Bool := treedtInPlaatsVanGoed

/-- Het recht van een derde op een goed waarvoor kosten tot behoud zijn gemaakt (art. 3:284 lid 2). -/
@[artikel "3:284" 2]
structure DerdenrechtBijBehoud where
  /-- Verkregen na het maken van de kosten. -/
  naDeKosten : Bool
  /-- Een pandrecht volgens art. 3:237, dus zonder dat de zaak is afgegeven. -/
  stilPand : Bool := false
  /-- Verkregen volgens art. 3:90. -/
  overgedragenRoerend : Bool := false
  /-- De zaak of het papier is in handen van de verkrijger, de pandhouder of een derde. -/
  inMacht : Bool := false
  /-- Art. 3:90 lid 2: de schuldeiser stemde met de vervreemding in. -/
  ingestemd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:284 lid 1 en 2: kan die derde zijn recht inroepen tegen wie het goed redde? -/
@[artikel "3:284" 1, artikel "3:284" 2]
def DerdenrechtBijBehoud.tegenwerpbaar (d : DerdenrechtBijBehoud) : Bool :=
  d.naDeKosten && (!d.stilPand || d.inMacht) && (!d.overgedragenRoerend || art3_90_lid2_werktTegenOudere d.inMacht d.ingestemd)

/-- **Wie een zinkend schip redt, gaat voor de bank die er al een hypotheek op had.** Alleen wie daarna een recht krijgt en de zaak ook echt in handen heeft, kan hem dat tegenwerpen. -/
theorem art3_284_redder (d : DerdenrechtBijBehoud) (h : d.naDeKosten = false) : d.tegenwerpbaar = false := by simp [DerdenrechtBijBehoud.tegenwerpbaar, h]

/-- Art. 3:284 lid 3: boven elk ander voorrecht, tenzij de vordering daarvan na de kosten ontstond. -/
@[artikel "3:284" 3]
def art3_284_bovenVoorrecht (kostenGemaakt andereVorderingOntstaan : Dag) : Bool := decide (andereVorderingOntstaan ≤ kostenGemaakt)

/-- De vordering van een aannemer of reparateur (art. 3:285). -/
@[artikel "3:285" 1]
structure Bearbeiding where
  ontstaan : Dag
  /-- Uit een overeenkomst tot aanneming van werk, wegens bearbeiding van een zaak. -/
  aannemingVanWerk : Bool := true
  /-- Hij werkt zelf mee, of een beherend vennoot of bestuurder van zijn vennootschap of rechtspersoon doet dat. -/
  werktPersoonlijkMee : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:285 lid 1: bevoorrecht op dag `op`? Het voorrecht vervalt na twee jaar. -/
@[artikel "3:285" 1]
def Bearbeiding.bevoorrecht (b : Bearbeiding) (op : Dag) : Bool := b.aannemingVanWerk && b.werktPersoonlijkMee && decide (op ≤ jarenLater b.ontstaan 2)

/-- Art. 3:285 lid 2: gaat het voor een stil pandrecht (art. 3:237)? Alleen niet als dat later is gevestigd én de zaak uit handen van de eigenaar is gegeven. -/
@[artikel "3:285" 2]
def art3_285_bovenPand (b : Bearbeiding) (pandGevestigd : Dag) (inMachtPandhouderOfDerde : Bool) : Bool := !(decide (b.ontstaan < pandGevestigd) && inMachtPandhouderOfDerde)

/-- **De garagehouder die zelf sleutelt gaat voor de bank met een stil pandrecht; het concern met een kantoor vol managers niet.** De directeur-monteur telt mee, een bestuurder die nooit aan een auto komt niet. -/
theorem art3_285_garage (o p op : Dag) (h : op ≤ jarenLater o 2) : let b : Bearbeiding := { ontstaan := o }
    b.bevoorrecht op = true ∧ art3_285_bovenPand b p false = true ∧ Bearbeiding.bevoorrecht { ontstaan := o, werktPersoonlijkMee := false } op = false := by simp [Bearbeiding.bevoorrecht, art3_285_bovenPand, h]

/-- Art. 3:286 lid 1: achterstallige servicekosten van een appartement, opeisbaar in dit of het vorige kalenderjaar. -/
@[artikel "3:286" 1]
def art3_286_bijdrageBevoorrecht (jaarOpeisbaar jaarNu : Nat) : Bool := jaarOpeisbaar == jaarNu || jaarOpeisbaar + 1 == jaarNu

/-- Art. 3:286 lid 2 en 3: bij werk aan het hele gebouw rust het voorrecht van de aannemer op elk appartement voor het bedrag waarvoor die eigenaar aansprakelijk is, en het gaat voor de servicekosten. -/
@[artikel "3:286" 2, artikel "3:286" 3]
def art3_286_verdeling (netto aansprakelijkBearbeiding servicekosten : Nat) : List (List Nat) := verdeelOpbrengst netto [[aansprakelijkBearbeiding], [servicekosten]]

/-- **De aannemer eerst, dan de vereniging van eigenaars.** Dit wijkt af van de gelijke rang van art. 3:281 lid 1. -/
theorem art3_286_aannemerEerst : art3_286_verdeling 1000 800 500 = [[800], [200]] := by decide

/-- Art. 3:287: het slachtoffer heeft voorrang op de vordering van de dader op zijn aansprakelijkheidsverzekeraar, en rechten van derden daarop kan men het niet tegenwerpen, behalve dat van de tussenpersoon (art. 7:936 lid 2). `false`: het recht van die derde wijkt. -/
@[artikel "3:287" 1, artikel "3:287" 2]
def art3_287_derdeTegenwerpbaar (tussenpersoonArt7_936 : Bool) : Bool := tussenpersoonArt7_936

/-- **Gaat de dader failliet, dan gaat de verzekeringsuitkering toch naar het slachtoffer**, ook als hij de polis had verpand. -/
theorem art3_287_slachtoffer : art3_287_derdeTegenwerpbaar false = false := rfl

/-! ## Retentierecht (art. 3:290–3:295) -/

/-- Een schuldeiser die een zaak onder zich houdt (art. 3:290). -/
@[artikel "3:290", artikel "3:291" 1, artikel "3:291" 2, artikel "3:293"]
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
  /-- Art. 3:291 lid 2: de schuldenaar was bevoegd de overeenkomst over de zaak te sluiten. -/
  schuldenaarBevoegd : Bool := true
  /-- Art. 3:291 lid 2: de schuldeiser had geen reden om daaraan te twijfelen. -/
  geenRedenTotTwijfel : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:290 en 3:293: mag hij de afgifte opschorten? -/
@[artikel "3:290", artikel "3:293"]
def Retentie.magOpschorten (r : Retentie) : Bool := r.wettelijkGeval && r.inMacht && decide (0 < r.openstaand + r.zorgkosten)

/-- Een derde die de zaak opeist (art. 3:291). -/
@[artikel "3:291" 1, artikel "3:291" 2, artikel "3:291" 3]
inductive OpeisendeDerde where
  /-- Met een recht op de zaak, verkregen op deze dag. -/
  | rechthebbende (verkregen : Dag)
  /-- Lid 3: de minister met een vordering op grond van art. 6.15 Erfgoedwet. -/
  | minister
  deriving DecidableEq, Repr

/-- Art. 3:291: werkt het retentierecht tegen deze derde? Tegen een later recht altijd, tegen een ouder recht als de schuldenaar de overeenkomst mocht sluiten of de schuldeiser dat mocht denken. -/
@[artikel "3:291" 1, artikel "3:291" 2, artikel "3:291" 3]
def Retentie.werktTegen (r : Retentie) : OpeisendeDerde → Bool
  | .minister => false
  | .rechthebbende d => r.magOpschorten && ((decide (r.vorderingOntstaan < d) && decide (r.inMachtSinds < d)) || r.schuldenaarBevoegd || r.geenRedenTotTwijfel)

/-- **De garage mag de leaseauto houden tot de rekening is betaald, ook tegenover de leasemaatschappij**, zolang zij niet hoefde te twijfelen of de klant de reparatie mocht laten doen. -/
theorem art3_291_leaseauto (r : Retentie) (d : Dag) (h : r.magOpschorten = true) (ht : r.geenRedenTotTwijfel = true) : r.werktTegen (.rechthebbende d) = true := by simp [Retentie.werktTegen, h, ht]

vereist Erfgoedwet art "6.15" voor OpeisendeDerde omdat "art. 3:291 lid 3: de vordering van de minister"

/-- Art. 3:292: wat hij uit de opbrengst krijgt, voor allen tegen wie het retentierecht werkt. `hogere`: vorderingen van wie het niet hoeft te dulden. -/
@[artikel "3:292"]
def Retentie.uitOpbrengst (r : Retentie) (netto hogere : Nat) : Nat := min (netto - hogere) (r.openstaand + r.zorgkosten)

/-- Art. 3:292: nadat de hoger gerangschikten zijn betaald, dekt de opbrengst zowel de
openstaande rekening als de noodzakelijke zorgkosten, voor zover de opbrengst toereikend is. -/
theorem art3_292_opbrengst (r : Retentie) (hogere : Nat) :
    r.uitOpbrengst hogere hogere = 0 ∧
    r.uitOpbrengst (hogere + r.openstaand + r.zorgkosten) hogere = r.openstaand + r.zorgkosten := by
  constructor
  · simp [Retentie.uitOpbrengst]
  · have h : hogere + r.openstaand + r.zorgkosten - hogere = r.openstaand + r.zorgkosten := by omega
    simp [Retentie.uitOpbrengst, h]

/-- Hoe de zaak uit zijn macht raakt (art. 3:294 en 3:295). -/
@[artikel "3:294", artikel "3:295"]
inductive Machtsverlies where
  /-- Aan de schuldenaar of de rechthebbende; `weerTerug`: hij kreeg haar uit dezelfde rechtsverhouding terug. -/
  | bijSchuldenaarOfRechthebbende (weerTerug : Bool)
  /-- Bij een ander, zoals een dief. -/
  | bijDerde
  deriving DecidableEq, Repr

/-- Blijft het retentierecht bestaan? Bij een derde wel; hij kan de zaak dan opeisen als een eigenaar (art. 3:295). -/
@[artikel "3:294", artikel "3:295"]
def Machtsverlies.rechtBlijft : Machtsverlies → Bool
  | .bijSchuldenaarOfRechthebbende b => b
  | .bijDerde => true

/-- **Wie de auto één keer meegeeft, is zijn pressiemiddel kwijt; wie bestolen wordt niet.** Komt de auto voor dezelfde klus terug, dan herleeft het. -/
theorem art3_294_meegegeven : (Machtsverlies.bijSchuldenaarOfRechthebbende false).rechtBlijft = false ∧ Machtsverlies.bijDerde.rechtBlijft = true ∧ (Machtsverlies.bijSchuldenaarOfRechthebbende true).rechtBlijft = true := by decide

end Wetgeving.BurgerlijkWetboek
