import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.FinancieleDienstOpAfstand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangVorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Deeltijdgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KredietVerloop

/-!
# Burgerlijk Wetboek Boek 7, titel 2A, afdeling 1: bedenktijd, gelieerde koop, vervroegd aflossen en overdracht (art. 7:66–7:69)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen, percentages in honderdsten van een procent. De termijnen van veertien en dertig kalenderdagen volgen de Algemene termijnenwet; de titel zegt niets anders.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Veertien dagen bedenktijd (art. 7:66) -/

/-- Wat voor de bedenktijd telt (art. 7:66 lid 1 en 7). -/
@[artikel "7:66" 1, artikel "7:66" 7]
structure Kredietbedenktijd where
  krediet : Krediet
  contract : Kredietcontract
  deriving DecidableEq, Repr

namespace Kredietbedenktijd

/-- Art. 7:66 lid 1 en 7, met art. 7:58: heeft de consument dit recht? Niet bij effectenkrediet of kort rood staan. -/
@[artikel "7:66" 1, artikel "7:66" 7]
def heeftRecht (b : Kredietbedenktijd) : Bool := b.krediet.regime.geldt "66" && b.krediet.vorm != .effectenkrediet

/-- Art. 7:66 lid 1: de laatste dag: veertien dagen na het sluiten, of na de latere dag waarop hij de voorwaarden en informatie van art. 7:61 had. `none`: de termijn loopt nog niet. -/
@[artikel "7:66" 1]
def laatsteDag (b : Kredietbedenktijd) : Option Dag := b.contract.volledigOp.bind fun d => AlgemeneTermijnenwet.einddag (max b.krediet.gesloten d) (.dagen 14)

end Kredietbedenktijd

/-- De kennisgeving waarmee de consument ontbindt (art. 7:66 lid 2). -/
@[artikel "7:66" 2]
structure Kredietkennisgeving where
  verzonden : Dag
  /-- Op een wijze die voor bewijs vatbaar is. -/
  bewijsbaar : Bool := true
  /-- Op papier, of op een duurzame drager waarover de kredietgever beschikt en waartoe hij toegang heeft; dan telt het verzenden. -/
  duurzameDrager : Bool := true
  /-- De dag waarop zij de kredietgever bereikte; die telt als zij niet op een duurzame drager staat (art. 3:37 lid 3). -/
  bereikt : Dag := verzonden
  deriving DecidableEq, Repr

/-- Art. 7:66 lid 1 en 2: heeft de consument de overeenkomst hiermee ontbonden? Een reden hoeft hij niet te geven. -/
@[artikel "7:66" 1, artikel "7:66" 2]
def Kredietbedenktijd.ontbonden (b : Kredietbedenktijd) (k : Kredietkennisgeving) : Bool :=
  b.heeftRecht && k.bewijsbaar && decide (b.krediet.gesloten ≤ k.verzonden) && b.laatsteDag.all ((if k.duurzameDrager then k.verzonden else k.bereikt) ≤ ·)

/-- Een gewone lening van 2 maart 2026 met een volledig contract, voor de stellingen hieronder. -/
def voorbeeldLening (vorm : Kredietvorm := .gewoon) (vermeldt : List Kredietvermelding := ({} : Kredietkenmerken).vereist vorm false) (exemplaar : Datum := ⟨2026, 3, 2⟩) : Kredietbedenktijd :=
  { krediet := { gesloten := Datum.nr ⟨2026, 3, 2⟩, vorm := vorm }, contract := { vorm := vorm, vermeldt := vermeldt, exemplaarConsument := some exemplaar.nr } }

/-- **Een lening kun je veertien dagen terugdraaien, en zolang het contract niet klopt ook daarna.** Gesloten op maandag 2 maart 2026: tot en met 16 maart. Kwam het exemplaar pas op 9 maart, dan tot en met 23 maart. Een brief die op tijd is gepost, telt; een telefoontje zonder bewijs niet. -/
theorem art7_66_veertienDagen : let l := voorbeeldLening
    l.laatsteDag = some (Datum.nr ⟨2026, 3, 16⟩) ∧ l.ontbonden { verzonden := Datum.nr ⟨2026, 3, 16⟩, bereikt := Datum.nr ⟨2026, 3, 18⟩ } = true ∧ l.ontbonden { verzonden := Datum.nr ⟨2026, 3, 17⟩ } = false ∧
    l.ontbonden { verzonden := Datum.nr ⟨2026, 3, 16⟩, duurzameDrager := false, bereikt := Datum.nr ⟨2026, 3, 17⟩ } = false ∧ l.ontbonden { verzonden := Datum.nr ⟨2026, 3, 10⟩, bewijsbaar := false } = false ∧ l.ontbonden { verzonden := Datum.nr ⟨2026, 3, 1⟩ } = false ∧
    (voorbeeldLening (exemplaar := ⟨2026, 3, 9⟩)).laatsteDag = some (Datum.nr ⟨2026, 3, 23⟩) ∧ (voorbeeldLening (exemplaar := ⟨2026, 2, 20⟩)).laatsteDag = some (Datum.nr ⟨2026, 3, 16⟩) ∧ (voorbeeldLening (vermeldt := [.soort])).ontbonden { verzonden := Datum.nr ⟨2030, 1, 1⟩ } = true := by decide +kernel

/-- Ook op de dag van het tekenen zelf kan de consument al ontbinden. -/
theorem art7_66_zelfdeDag : voorbeeldLening.ontbonden { verzonden := voorbeeldLening.krediet.gesloten } = true := by decide +kernel

/-- **Beleggen met geleend geld kent geen bedenktijd**, en rood staan op verzoek ook niet. -/
theorem art7_66_lid7_effecten : (voorbeeldLening .effectenkrediet).ontbonden { verzonden := Datum.nr ⟨2026, 3, 3⟩ } = false ∧ (voorbeeldLening (.debetstand true)).ontbonden { verzonden := Datum.nr ⟨2026, 3, 3⟩ } = false ∧ (voorbeeldLening (.debetstand false)).ontbonden { verzonden := Datum.nr ⟨2026, 3, 3⟩ } = true := by decide +kernel

/-- Art. 7:66 lid 3 en art. 7:61 lid 2 onder q: de debetrente over het opgenomen kapitaal, van de dag van verstrekking tot de dag van terugbetaling, met een jaar van 365 dagen. -/
@[artikel "7:66" 3]
def debetrenteOver (kapitaal voet : Nat) (verstrekt terugbetaald : Dag) : Nat := kapitaal * voet * (terugbetaald - verstrekt) / (10000 * 365)

/-- Een ontbonden krediet afwikkelen (art. 7:66 lid 3 en 4). -/
@[artikel "7:66" 3, artikel "7:66" 4]
structure Kredietafwikkeling where
  kapitaal : Nat
  voet : Nat
  verstrekt : Dag
  terugbetaald : Dag
  /-- Lid 4: kosten die de kredietgever aan een overheidsorgaan betaalde en niet terugkrijgt. -/
  overheidskosten : Nat := 0
  /-- Andere kosten die hij wil rekenen, zoals afsluitkosten. -/
  andereKosten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:66 lid 3 en 4: wat de consument betaalt: kapitaal, rente en niet-terugkrijgbare overheidskosten, en niets anders. -/
@[artikel "7:66" 3, artikel "7:66" 4]
def Kredietafwikkeling.teBetalen (a : Kredietafwikkeling) : Nat := a.kapitaal + debetrenteOver a.kapitaal a.voet a.verstrekt a.terugbetaald + a.overheidskosten

/-- Art. 7:66 lid 3: de laatste dag om terug te betalen: binnen dertig kalenderdagen na de verzending. Ook eerder moet het onverwijld. -/
@[artikel "7:66" 3]
def art7_66_lid3_uiterlijk (verzonden : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verzonden (.dagen 30)

/-- **Wie € 10.000 tegen 7,3% leent en na tien dagen ontbindt, betaalt € 20 rente en geen afsluitkosten.** Verzonden op 16 maart 2026: betalen uiterlijk op 15 april. -/
theorem art7_66_lid3_rente (k : Nat) : let a : Kredietafwikkeling := { kapitaal := 1000000, voet := 730, verstrekt := 100, terugbetaald := 110, andereKosten := k }
    a.teBetalen = 1002000 ∧ { a with overheidskosten := 500 }.teBetalen = 1002500 ∧ art7_66_lid3_uiterlijk (Datum.nr ⟨2026, 3, 16⟩) = some (Datum.nr ⟨2026, 4, 15⟩) := by
  refine ⟨by simp [Kredietafwikkeling.teBetalen, debetrenteOver], by simp [Kredietafwikkeling.teBetalen, debetrenteOver], by decide +kernel⟩

/-- Art. 7:66 lid 5: een nevendienst, zoals een betaalbeschermer, valt van rechtswege mee weg als de kredietgever hem levert, of een derde op grond van een afspraak met hem. Dezelfde regel als bij art. 6:230q lid 2. -/
@[artikel "7:66" 5]
def Kredietbedenktijd.nevendienstVervalt (b : Kredietbedenktijd) (k : Kredietkennisgeving) (inVerband vanKredietgever derdeMetAfspraak : Bool) : Bool := art6_230q_meeOntbonden (b.ontbonden k) inVerband vanKredietgever derdeMetAfspraak

/-- Art. 7:66 lid 6: welke bedenktijd geldt voor een krediet dat op afstand of aan de deur is gesloten? Heeft de consument het recht van art. 7:66, dan gelden soortgelijke bepalingen niet, zoals art. 6:230x. -/
@[artikel "7:66" 6]
def Kredietbedenktijd.volgensArt6_230x (b : Kredietbedenktijd) (f : FinancieleBedenktijd) (c : Consumentencontract) (uitzonderingen : List GeenFinancieleBedenktijd) (verzonden : Dag) : Bool := !b.heeftRecht && f.ontbonden c uitzonderingen verzonden

/-- **De betaalbeschermer die bij de lening zat, vervalt mee; een losse verzekering niet.** Een online lening valt alleen onder art. 7:66; online krediet dat daarbuiten valt, zoals rood staan op verzoek, kan volgens art. 6:230x worden ontbonden. Effectenkrediet ontkomt daar vaak aan omdat de waarde van de markt afhangt. -/
theorem art7_66_lid6_online : let web := voorbeeldFinancieel { afstandssysteem := true, opAfstandGesloten := true }; let nu := Datum.nr ⟨2026, 3, 10⟩; let f : FinancieleBedenktijd := { gesloten := Datum.nr ⟨2026, 3, 2⟩, informatie := some (Datum.nr ⟨2026, 3, 2⟩) }
    voorbeeldLening.volgensArt6_230x f web [] nu = false ∧ f.ontbonden web [] nu = true ∧ (voorbeeldLening (.debetstand true)).volgensArt6_230x f web [] nu = true ∧ (voorbeeldLening .effectenkrediet).volgensArt6_230x f web [.marktwaarde] nu = false ∧
    voorbeeldLening.nevendienstVervalt { verzonden := nu } true false true = true ∧ voorbeeldLening.nevendienstVervalt { verzonden := nu } true false false = false ∧ voorbeeldLening.nevendienstVervalt { verzonden := nu } false true true = false := by decide +kernel

/-! ## Krediet dat aan een koop vastzit (art. 7:67) -/

/-- Waarom de koop of dienst van de baan is (art. 7:67 lid 1). -/
@[artikel "7:67" 1]
inductive Koopontbinding where
  /-- Art. 6:230o: de gewone bedenktijd. -/ | bedenktijd
  /-- Art. 6:230x: die voor financiële diensten. -/ | financieleDienst
  /-- Art. 7:50d lid 1: gebruik in deeltijd en dergelijke. -/ | deeltijd
  /-- Een andere ontbinding, bijvoorbeeld wegens een gebrek (art. 6:265 of 7:22). -/ | anders
  deriving DecidableEq, Repr

/-- Art. 7:67 lid 1 en 4: is de consument ook van het krediet af? -/
@[artikel "7:67" 1, artikel "7:67" 4]
def Krediet.eindigtMetKoop (k : Krediet) (a : Aankoopfinanciering) (koopOntbonden : Bool) (grond : Koopontbinding) : Bool :=
  k.regime.geldt "67" && k.vorm != .effectenkrediet && a.gelieerd && koopOntbonden && grond != .anders

/-- Art. 7:67 lid 2 en 3 (en 7:99 en 7:105): kan de consument zijn rechten tegen de kredietgever geldend maken? Als het goed of de dienst niet, deels of niet volgens de overeenkomst is geleverd, hij de leverancier aansprak en dat niets opleverde. -/
@[artikel "7:67" 2, artikel "7:67" 3]
def art7_67_kredietgeverAanspreken (gelieerd tekort leverancierAangesproken kreegWatHemToekomt : Bool) : Bool := gelieerd && tekort && leverancierAangesproken && !kreegWatHemToekomt

/-- **Stuur je de online bestelde tv binnen de bedenktijd terug, dan ben je ook van de afbetaling af** (art. 6:230o). Een losse persoonlijke lening loopt gewoon door. -/
theorem art7_67_tv (c : Consumentencontract) (b : Bedenktijd) (u : List GeenBedenktijd) (h : Herroeping) (d : Dag) (ho : c.ontbonden b u h = true) : let k : Krediet := { gesloten := d }
    k.eindigtMetKoop { viaLeverancier := true } (c.ontbonden b u h) .bedenktijd = true ∧ k.eindigtMetKoop {} (c.ontbonden b u h) .bedenktijd = false ∧ k.eindigtMetKoop { viaLeverancier := true } (c.ontbonden b u h) .anders = false ∧ k.eindigtMetKoop { viaLeverancier := true } false .bedenktijd = false ∧
    ({ gesloten := d, vorm := .effectenkrediet } : Krediet).eindigtMetKoop { viaLeverancier := true } true .bedenktijd = false ∧ ({ gesloten := d, vorm := .debetstand true } : Krediet).eindigtMetKoop { viaLeverancier := true } true .deeltijd = true := by
  rw [ho]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Ook de koper van een timeshare is meteen van de lening af**, als hij op tijd ontbindt (art. 7:50d). -/
theorem art7_67_timeshare (d verzonden : Dag) (b : Deeltijdbedenktijd) (o : Bool) : ({ gesloten := d } : Krediet).eindigtMetKoop { goedVermeld := true } (b.ontbonden verzonden o) .deeltijd = b.ontbonden verzonden o ∧
    ({ gesloten := d } : Krediet).eindigtMetKoop { goedVermeld := true } (b.ontbonden verzonden false) .deeltijd = false := by
  constructor
  · cases h : b.ontbonden verzonden o <;> rfl
  · rfl

/-- **Is de keukenzaak failliet, dan kan de klant naar de bank die de keuken betaalde**, maar pas nadat hij het bij de keukenzaak heeft geprobeerd. -/
theorem art7_67_lid2_keuken : art7_67_kredietgeverAanspreken true true true false = true ∧ art7_67_kredietgeverAanspreken true true false false = false ∧ art7_67_kredietgeverAanspreken false true true false = false ∧ art7_67_kredietgeverAanspreken true false true false = false ∧ art7_67_kredietgeverAanspreken true true true true = false := by decide

/-! ## Vervroegd aflossen (art. 7:68) -/

/-- Een vervroegde aflossing (art. 7:68). -/
@[artikel "7:68" 1, artikel "7:68" 2, artikel "7:68" 3, artikel "7:68" 4, artikel "7:68" 5]
structure VervroegdeAflossing where
  /-- Het vervroegd afgeloste bedrag. -/
  bedrag : Nat
  op : Dag
  /-- Het overeengekomen einde. -/
  einde : Dag
  /-- De periode waarin de aflossing valt. -/
  periode : Renteperiode := {}
  /-- De kosten die rechtstreeks met de aflossing samenhangen, voor zover billijk en objectief gegrond (oordeel). -/
  kosten : Nat
  /-- Lid 3: het bedrag van het krediet, en het verlies dat de kredietgever aannemelijk maakt. -/
  krediet : Nat
  verlies : Nat := 0
  /-- Lid 4: de rente die de consument tot het einde nog had betaald. -/
  resterendeRente : Nat
  /-- Lid 5 onder a: uit een verzekering die de aflossing garandeert. -/
  uitVerzekering : Bool := false
  /-- Lid 5 onder b: een geoorloofde debetstand. -/
  roodStaan : Bool := false
  deriving DecidableEq, Repr

namespace VervroegdeAflossing

/-- Art. 7:68 lid 2 onder a en b: het maximum: 0,5% als er hoogstens een jaar resteert, anders 1%. -/
@[artikel "7:68" 2]
def maximum (v : VervroegdeAflossing) : Nat := v.bedrag * (if v.einde ≤ jarenLater v.op 1 then 50 else 100) / 10000

/-- Art. 7:68 lid 3: boven een krediet van € 75.000 mag het meer zijn, als het verlies aannemelijk hoger is dan het maximum. -/
@[artikel "7:68" 3]
def hogerVerlies (v : VervroegdeAflossing) : Bool := decide (7500000 < v.krediet) && decide (v.maximum < v.verlies)

/-- Art. 7:68 lid 2–5: de vergoeding die de kredietgever mag rekenen. Alleen in een periode met een vaste rente, en nooit meer dan de rente die nog zou komen. -/
@[artikel "7:68" 2, artikel "7:68" 3, artikel "7:68" 4, artikel "7:68" 5]
def vergoeding (v : VervroegdeAflossing) : Nat :=
  if !v.periode.vast || v.uitVerzekering || v.roodStaan then 0 else min (if v.hogerVerlies then v.verlies else min v.kosten v.maximum) v.resterendeRente

end VervroegdeAflossing

/-- Art. 7:68 lid 1: het recht om "te allen tijde geheel of gedeeltelijk" af te lossen: wat er nog openstaat nadat de consument `bedrag` betaalt. Er is geen vaste dag, geen minimum en geen termijn van melding. `none`: het recht bestaat niet, omdat art. 7:58 dit artikel niet laat gelden, of hij betaalt meer dan hij schuldig is. -/
@[artikel "7:68" 1]
def Krediet.naAflossing (k : Krediet) (openstaand bedrag : Nat) : Option Nat := if k.regime.geldt "68" && decide (bedrag ≤ openstaand) then some (openstaand - bedrag) else none

/-- **Een consument mag altijd aflossen, hoe weinig ook, en ook alles.** Bij rood staan op verzoek geeft art. 7:68 dat recht niet. Een beding dat het recht uitsluit, is vernietigbaar. -/
theorem art7_68_lid1_altijd (d : Dag) (s b : Nat) (h : b ≤ s) : ({ gesloten := d } : Krediet).naAflossing s b = some (s - b) ∧ ({ gesloten := d } : Krediet).naAflossing s s = some 0 ∧ ({ gesloten := d } : Krediet).naAflossing 100000 100001 = none ∧
    ({ gesloten := d, vorm := .debetstand true } : Krediet).naAflossing s b = none ∧ ({ gesloten := d } : Krediet).beding "68" = .vernietigbaar := by
  have hr : ({ gesloten := d } : Krediet).regime.geldt "68" = true := rfl
  have hk : ({ gesloten := d, vorm := .debetstand true } : Krediet).regime.geldt "68" = false := rfl
  exact ⟨by simp [Krediet.naAflossing, hr, h], by simp [Krediet.naAflossing, hr], by simp [Krediet.naAflossing], by simp [Krediet.naAflossing, hk], rfl⟩

/-- Art. 7:68 lid 1 en 7:127 lid 1, tweede zin: wat de consument na aflossing van de kredietkosten nog kwijt is: de rente en kosten over de resterende duur vallen weg. -/
@[artikel "7:68" 1, artikel "7:127" 1]
def art7_68_lid1_kosten (totaleKosten overResterendeDuur : Nat) : Nat := totaleKosten - overResterendeDuur

/-- Art. 7:68 lid 3: het verlies: het verschil tussen de afgesproken rente en die waarvoor de kredietgever het bedrag nu kan uitlenen, over de resterende dagen, met de administratiekosten. -/
@[artikel "7:68" 3]
def art7_68_lid3_verlies (bedrag afgesproken marktrente : Nat) (op einde : Dag) (administratie : Nat) : Nat := debetrenteOver bedrag (afgesproken - marktrente) op einde + administratie

/-- **Eerder aflossen kost hoogstens 1%, in het laatste jaar 0,5%, en bij een variabele rente niets.** Van € 10.000, afgelost op 2 maart 2026: € 50 als het krediet uiterlijk 2 maart 2027 eindigt, € 100 als het later eindigt. -/
theorem art7_68_eenProcent : let v : VervroegdeAflossing := { bedrag := 1000000, op := Datum.nr ⟨2026, 3, 2⟩, einde := Datum.nr ⟨2027, 3, 3⟩, kosten := 50000, krediet := 7500000, verlies := 60000, resterendeRente := 70000 }
    v.vergoeding = 10000 ∧ { v with einde := Datum.nr ⟨2027, 3, 2⟩ }.vergoeding = 5000 ∧ { v with periode := { vastPercentage := false } }.vergoeding = 0 ∧ { v with uitVerzekering := true }.vergoeding = 0 ∧ { v with roodStaan := true }.vergoeding = 0 ∧ { v with kosten := 3000 }.vergoeding = 3000 ∧
    { v with resterendeRente := 4000 }.vergoeding = 4000 ∧ { v with krediet := 7500001 }.vergoeding = 60000 ∧ { v with krediet := 7500001, verlies := 90000 }.vergoeding = 70000 ∧ { v with krediet := 7500001, verlies := 10000, kosten := 3000 }.vergoeding = 3000 := by decide +kernel

/-- **De boete is nooit hoger dan de rente die je anders had betaald**, hoe groot het verlies van de bank ook is. Is de marktrente gestegen, dan heeft de bank alleen administratiekosten. -/
theorem art7_68_lid4_plafond (v : VervroegdeAflossing) (b r m a : Nat) (o e : Dag) (h : r ≤ m) : v.vergoeding ≤ v.resterendeRente ∧ art7_68_lid3_verlies b r m o e a = a ∧ art7_68_lid3_verlies 10000000 500 300 100 465 2000 = 202000 ∧ art7_68_lid1_kosten 90000 30000 = 60000 := by
  refine ⟨?_, by simp [art7_68_lid3_verlies, debetrenteOver, Nat.sub_eq_zero_of_le h], by decide, by decide⟩
  unfold VervroegdeAflossing.vergoeding; split
  · exact Nat.zero_le _
  · exact Nat.min_le_right _ _

/-! ## Een nieuwe kredietgever (art. 7:69 en 7:128ba) -/

/-- Art. 7:69 lid 1 en 7:128ba lid 1: kan de consument dit verweer ook tegen de verkrijger inroepen? Altijd, ook verrekening, en ook als er een toonder- of orderpapier is; buiten deze titels beslist art. 6:146. -/
@[artikel "7:69" 1, artikel "7:128ba" 1]
def Verweermiddel.tegenKredietverkrijger (v : Verweermiddel) (consumentenkrediet papier : Bool) : Bool := consumentenkrediet || v.tegenwerpbaar papier

/-- Art. 7:69 lid 2 en 7:128ba lid 2: moet de consument over de overdracht worden ingelicht? Niet als de oude kredietgever in overleg met de verkrijger het krediet blijft beheren. -/
@[artikel "7:69" 2, artikel "7:128ba" 2]
def art7_69_lid2_informeren (oudeBeheertVerder inOverleg : Bool) : Bool := !(oudeBeheertVerder && inOverleg)

/-- **Verkoopt de bank je lening door, dan houd je al je verweren.** Bij een gewone schuld op een orderpapier kan een verweer verloren gaan als de koper het niet kende; bij consumentenkrediet niet. -/
theorem art7_69_doorverkocht (v : Verweermiddel) (p : Bool) : v.tegenKredietverkrijger true p = true ∧ (Verweermiddel.uitVerhouding false false).tegenKredietverkrijger false true = false ∧ (Verweermiddel.uitVerhouding false false).tegenKredietverkrijger false false = true ∧
    art7_69_lid2_informeren true true = false ∧ art7_69_lid2_informeren false true = true ∧ art7_69_lid2_informeren true false = true := by
  refine ⟨by simp [Verweermiddel.tegenKredietverkrijger], by decide, by decide, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
