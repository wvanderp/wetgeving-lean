import Basis.Verwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring

/-!
# Burgerlijk Wetboek Boek 6: opschorting en verzuim van de schuldeiser (art. 6:52–6:63 en 6:262–6:264)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Wie zelf niets krijgt, mag vaak wachten met presteren. Doet hij dat terecht, dan raakt niet hij maar de ander in verzuim.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Opschorten (art. 6:52, 6:54, 6:55 en 6:262–6:264) -/

/-- Wat aan opschorting in de weg kan staan. -/
@[artikel "6:54", artikel "6:55"]
structure Opschortingsbeletsel where
  /-- Art. 6:54 onder a: schuldeisersverzuim verhindert de nakoming door de wederpartij. -/
  schuldeisersverzuim : Bool := false
  /-- Onder b: de wederpartij kan blijvend niet meer nakomen. -/
  blijvendOnmogelijk : Bool := false
  /-- Onder c: op de vordering van de wederpartij is geen beslag toegelaten. -/
  geenBeslagToegelaten : Bool := false
  /-- Art. 6:55: er is zekerheid gesteld voor de voldoening van de verbintenis van de wederpartij. -/
  zekerheidGesteld : Bool := false
  /-- Art. 6:55: de voldoening zou door die zekerheid onredelijk worden vertraagd. -/
  onredelijkVertraagd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:54 en 6:55, en art. 6:264: staat iets aan opschorting in de weg? Bij tegenover elkaar staande verplichtingen uit een wederkerige overeenkomst gelden art. 6:54 onder b en c en 6:55 niet. -/
@[artikel "6:54", artikel "6:55", artikel "6:264"]
def Opschortingsbeletsel.belet (b : Opschortingsbeletsel) (wederkerig : Bool) : Bool :=
  b.schuldeisersverzuim || (!wederkerig && (b.blijvendOnmogelijk || b.geenBeslagToegelaten || (b.zekerheidGesteld && !b.onredelijkVertraagd)))

/-- Op welke grond iemand zijn eigen prestatie opschort. -/
@[artikel "6:52" 1, artikel "6:262" 1, artikel "6:262" 2, artikel "6:263" 1, artikel "6:263" 2]
inductive Opschortingsgrond where
  /-- Art. 6:52 lid 1: een opeisbare vordering op de schuldeiser, met voldoende samenhang. -/
  | algemeen (opeisbareVordering voldoendeSamenhang : Bool)
  /-- Art. 6:262: de wederpartij komt haar daartegenover staande verbintenis niet na. -/
  | nietNagekomen (nietNagekomen gedeeltelijkOfNietBehoorlijk gerechtvaardigd : Bool)
  /-- Art. 6:263: wie als eerste moet presteren, hoort na het sluiten iets dat goede grond geeft voor vrees dat de ander niet zal nakomen. -/
  | vrees (naSluitenBekend goedeGrond gedeeltelijkOfNietBehoorlijk gerechtvaardigd : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:262 en 6:263 gaan over wederkerige overeenkomsten. -/
def Opschortingsgrond.wederkerig : Opschortingsgrond → Bool
  | .algemeen .. => false
  | .nietNagekomen .. | .vrees .. => true

/-- Art. 6:52 lid 1, 6:262 en 6:263: de bevoegdheid om op te schorten. Is de tekortkoming maar gedeeltelijk, dan alleen voor zover zij de opschorting rechtvaardigt. -/
@[artikel "6:52" 1, artikel "6:262" 1, artikel "6:262" 2, artikel "6:263" 1, artikel "6:263" 2]
def Opschortingsgrond.magOpschorten (g : Opschortingsgrond) (b : Opschortingsbeletsel) : Bool := !b.belet g.wederkerig && match g with
  | .algemeen opeisbaar samenhang => opeisbaar && samenhang
  | .nietNagekomen niet deel recht => niet && (!deel || recht)
  | .vrees na grond deel recht => na && grond && (!deel || recht)

/-- Art. 6:52 lid 2: dezelfde rechtsverhouding of regelmatige zaken over en weer
kunnen voldoende samenhang opleveren. Het oordeel of de aanwezige aanwijzing
die samenhang in dit geval rechtvaardigt, blijft invoer. -/
@[artikel "6:52" 2]
def art6_52_lid2_aanwijzing (zelfdeRechtsverhouding regelmatigZakenGedaan : Bool) : Bool :=
  zelfdeRechtsverhouding || regelmatigZakenGedaan

/-- Regelmatige wederzijdse zaken kunnen samenhang dragen. Een aanwijzing alleen
geeft bij afwijzing van voldoende samenhang of zonder opeisbare vordering nog
geen recht op opschorting. -/
theorem art6_52_lid2_geenAutomatischeOpschorting :
    art6_52_lid2_aanwijzing false false = false ∧
    art6_52_lid2_aanwijzing false true = true ∧
    art6_52_lid2_aanwijzing true false = true ∧
    (Opschortingsgrond.algemeen false (art6_52_lid2_aanwijzing true false)).magOpschorten {} = false ∧
    (Opschortingsgrond.algemeen true false).magOpschorten {} = false := by decide

/-- **Zekerheid stellen dwingt een ander niet tot presteren bij een koop, wel bij losse schulden over en weer.** -/
theorem art6_264_zekerheid : let borg : Opschortingsbeletsel := { zekerheidGesteld := true }
    (Opschortingsgrond.nietNagekomen true false false).magOpschorten borg = true ∧ (Opschortingsgrond.algemeen true true).magOpschorten borg = false ∧
    (Opschortingsgrond.algemeen true true).magOpschorten { borg with onredelijkVertraagd := true } = true := by decide

/-- **Wie de nakoming zelf verhindert, kan nooit opschorten**, op geen enkele grond. -/
theorem art6_54_a_altijd (g : Opschortingsgrond) (b : Opschortingsbeletsel) (h : b.schuldeisersverzuim = true) : g.magOpschorten b = false := by
  simp [Opschortingsgrond.magOpschorten, Opschortingsbeletsel.belet, h]

/-- **Een klein gebrek rechtvaardigt niet dat de hele betaling uitblijft**, en vrees die al bij het tekenen bestond, telt niet. -/
theorem art6_262_kleinGebrek (b : Opschortingsbeletsel) (n g d r : Bool) : (Opschortingsgrond.nietNagekomen n true false).magOpschorten b = false ∧
    (Opschortingsgrond.vrees false g d r).magOpschorten b = false := by simp [Opschortingsgrond.magOpschorten]

/-- Art. 6:53 en 6:57: tegenover een schuldeiser van de wederpartij werkt een opschortingsrecht
door. Roept de derde een eigen recht op de vastgehouden zaak in, dan beslist art. 3:291. -/
@[artikel "6:53", artikel "6:57"]
def Opschortingsgrond.werktTegenDerde (g : Opschortingsgrond) (b : Opschortingsbeletsel)
    (derde : Option (Retentie × OpeisendeDerde)) : Bool :=
  match derde with
  | none => g.magOpschorten b
  | some (r, opeiser) => r.werktTegen opeiser

/-- Een eigen ouder recht kan de afgifte van de zaak afdwingen waar een gewone schuldeiser
dat niet kan. De uitzondering op art. 6:53 volgt uit het model van art. 3:291. -/
theorem art6_57_ouderRecht :
    let grond := Opschortingsgrond.algemeen true true
    let r : Retentie :=
      { openstaand := 1, vorderingOntstaan := 2, inMachtSinds := 2,
        schuldenaarBevoegd := false, geenRedenTotTwijfel := false }
    grond.werktTegenDerde {} none = true ∧
    grond.werktTegenDerde {} (some (r, .rechthebbende 1)) = r.werktTegen (.rechthebbende 1) ∧
    r.werktTegen (.rechthebbende 1) = false ∧
    grond.werktTegenDerde {} (some (r, .rechthebbende 3)) = true := by decide

/-- Art. 6:56 en art. 3:307 lid 1: op de dag na het einde van de termijn kan het beroep op
verjaring de rechtsvordering afweren, terwijl de schuldenaar zijn tegenprestatie mag blijven opschorten. -/
@[artikel "6:56"]
theorem art6_56_naVerjaring (opeisbaar : Dag) (b : Opschortingsbeletsel) (hb : b.belet false = false)
    (laatste : Dag) (h : (Vordering.nakomingOvereenkomst opeisbaar).laatsteDag = some laatste) :
    art3_322_afgewezen (isVerjaard (Vordering.nakomingOvereenkomst opeisbaar).laatsteDag (laatste + 1))
      true none (laatste + 1) = true ∧
      (Opschortingsgrond.algemeen true true).magOpschorten b = true := by
  simp [h, art3_322_afgewezen, isVerjaard, Opschortingsgrond.magOpschorten, Opschortingsgrond.wederkerig, hb]

/-! ## Wanneer de schuldeiser in verzuim is (art. 6:58 en 6:59) -/

/-- Waardoor een schuldeiser in verzuim komt. -/
@[artikel "6:58", artikel "6:59"]
inductive Schuldeisersgrond where
  /-- Art. 6:58: hij verleent de noodzakelijke medewerking niet, of er is een ander beletsel van zijn zijde. -/
  | verhindering (nakomingVerhinderd toerekenbaar : Bool)
  /-- Art. 6:59: hij komt zelf een verplichting niet na, en de schuldenaar schort daarom bevoegd op. -/
  | opschorting (eigenPlichtNietNagekomen toerekenbaar : Bool) (grond : Opschortingsgrond) (beletsel : Opschortingsbeletsel)
  deriving DecidableEq, Repr

/-- Art. 6:58 en 6:59: brengt deze grond de schuldeiser in verzuim? -/
@[artikel "6:58", artikel "6:59"]
def Schuldeisersgrond.geldt : Schuldeisersgrond → Bool
  | .verhindering verhinderd toerekenbaar => verhinderd && toerekenbaar
  | .opschorting eigen toerekenbaar g b => eigen && toerekenbaar && g.magOpschorten b

/-- **Zonder toerekening komt een schuldeiser niet in verzuim**: wie door een ongeval niet thuis was voor de monteur, blijft vrij, wie de afspraak vergat niet. -/
theorem art6_58_toerekening (v e : Bool) (g : Opschortingsgrond) (b : Opschortingsbeletsel) : (Schuldeisersgrond.verhindering v false).geldt = false ∧
    (Schuldeisersgrond.opschorting e false g b).geldt = false ∧ (Schuldeisersgrond.verhindering true true).geldt = true ∧ (Schuldeisersgrond.verhindering false true).geldt = false := by
  simp [Schuldeisersgrond.geldt]

/-- Het tijdvak waarin de schuldeiser in verzuim is. -/
@[artikel "6:58", artikel "6:59"]
structure Schuldeisersverzuim where
  grond : Schuldeisersgrond
  van : Dag
  /-- De laatste dag; `none` zolang het duurt. -/
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Is de schuldeiser op dag `d` in verzuim? -/
@[artikel "6:58", artikel "6:59"]
def Schuldeisersverzuim.op (s : Schuldeisersverzuim) (d : Dag) : Bool := s.grond.geldt && decide (s.van ≤ d) && s.totEnMet.all (d ≤ ·)

/-- Art. 6:61: kan de schuldenaar op dag `d` in verzuim zijn door iets dat op dag `begin_` gebeurde? Verzuim van de schuldeiser "maakt een einde" aan dat van de schuldenaar (lid 1) en zolang het duurt, begint er geen nieuw (lid 2).
Leeskeuze: wat vóór of tijdens het schuldeisersverzuim gebeurde, is daarna uitgewerkt; de schuldenaar moet opnieuw in gebreke worden gesteld. Andere lezing: zijn verzuim herleeft. -/
@[artikel "6:61" 1, artikel "6:61" 2]
def Schuldeisersverzuim.laatVerzuimToe (s : Schuldeisersverzuim) (begin_ d : Dag) : Bool := !s.grond.geldt || decide (d < s.van) || s.totEnMet.any (· < begin_)

/-- **Twee partijen zijn nooit tegelijk in verzuim over dezelfde verbintenis.** -/
theorem art6_61_nooitBeide (s : Schuldeisersverzuim) (b d : Dag) (h : s.op d = true) (hb : b ≤ d) : s.laatVerzuimToe b d = false := by
  obtain ⟨g, v, t⟩ := s
  cases t with
  | none => simp_all [Schuldeisersverzuim.op, Schuldeisersverzuim.laatVerzuimToe]
  | some e =>
    simp only [Schuldeisersverzuim.op, Option.all_some, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [Schuldeisersverzuim.laatVerzuimToe, h.1.1, Option.any_some, Bool.not_true, Bool.false_or, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨Nat.not_lt.mpr h.1.2, Nat.not_lt.mpr (Nat.le_trans hb h.2)⟩

/-- Art. 6:60: de rechter kan de schuldenaar op diens vordering bevrijden als de schuldeiser
in verzuim is. Bevrijding onder voorwaarden werkt pas zodra die voorwaarden zijn vervuld. -/
@[artikel "6:60"]
def Schuldeisersverzuim.bevrijd (s : Schuldeisersverzuim) (uitspraak : Dag)
    (gevorderd toegewezen voorwaardenVervuld : Bool) : Bool :=
  s.op uitspraak && gevorderd && toegewezen && voorwaardenVervuld

/-- Art. 6:62: de schuldeiser mag geen executiemaatregelen treffen zolang hij zelf in verzuim is. -/
@[artikel "6:62"]
def Schuldeisersverzuim.laatExecutieToe (s : Schuldeisersverzuim) (d : Dag) (overigensBevoegd : Bool) : Bool :=
  overigensBevoegd && !s.op d

/-- Art. 6:63: redelijke kosten van het aanbod, van de wettelijke inbewaringstelling en van
andere handelingen als gevolg van het verzuim, in centen. Ook kosten van het geweigerde
aanbod waarmee het verzuim begon, tellen mee. -/
@[artikel "6:63"]
def Schuldeisersverzuim.kostenvergoeding (s : Schuldeisersverzuim)
    (aanbod wettelijkeBewaring overigeDoorVerzuim redelijk : Nat) : Nat :=
  if s.grond.geldt then min (aanbod + wettelijkeBewaring + overigeDoorVerzuim) redelijk else 0

/-- Tijdens het verzuim kan de rechter op vordering bevrijden, maar kan de schuldeiser niet
executeren. Een onvervulde voorwaarde houdt de bevrijding tegen. -/
theorem art6_60_en_62_tijdensVerzuim (s : Schuldeisersverzuim) (d : Dag) (h : s.op d = true) :
    s.bevrijd d true true true = true ∧ s.bevrijd d false true true = false ∧
    s.bevrijd d true false true = false ∧ s.bevrijd d true true false = false ∧
    s.laatExecutieToe d true = false := by
  simp [Schuldeisersverzuim.bevrijd, Schuldeisersverzuim.laatExecutieToe, h]

/-- Art. 6:63: de geweigerde aflevering en de bewaring tellen mee, maar nooit boven het
redelijke bedrag. Bij een beletsel dat de schuldeiser niet valt toe te rekenen, krijgt de
schuldenaar krachtens dit artikel niets. -/
theorem art6_63_redelijkeKosten :
    let verzuim (toerekenbaar : Bool) : Schuldeisersverzuim :=
      { grond := .verhindering true toerekenbaar, van := 1 }
    (verzuim true).kostenvergoeding 200 300 50 525 = 525 ∧
    (verzuim true).kostenvergoeding 200 300 50 600 = 550 ∧
    (verzuim false).kostenvergoeding 200 300 50 600 = 0 := by decide

end Wetgeving.BurgerlijkWetboek
