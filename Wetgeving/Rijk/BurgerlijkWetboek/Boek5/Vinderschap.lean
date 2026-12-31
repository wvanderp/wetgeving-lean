import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Eigendom

/-!
# Burgerlijk Wetboek Boek 5, titel 2: vinder en schat (art. 5:5–5:13)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

`Vondst` volgt één gevonden zaak van de vondst tot de verkrijging of de verkoop door de burgemeester. "Terstond", "onverwijld" en "met bekwame spoed" zijn oordelen en dus invoer. Een termijn waarna iets mag, loopt tot dezelfde datum
later; een termijn waarbinnen iemand iets moet doen, volgt de Algemene termijnenwet.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De plichten van de vinder (art. 5:5 en 5:12) -/

/-- Bij wie de vinder zich meldt (art. 5:5 lid 2). -/
@[artikel "5:5" 2]
inductive Meldadres where
  /-- De daartoe aangewezen ambtenaar, in welke gemeente dan ook. -/
  | aangewezenAmbtenaar
  /-- Wie de woning bewoont of het gebouw of vervoermiddel gebruikt of exploiteert. -/
  | bewonerGebruikerOfExploitant
  /-- Wie daar voor hem toezicht houdt, zoals een conducteur. -/
  | toezichthouder
  | anders
  deriving DecidableEq, Repr

/-- Wie als bewoner, gebruiker of exploitant geldt: hijzelf of zijn toezichthouder (art. 5:5 lid 2, tweede zin, en 5:7). -/
@[artikel "5:5" 2]
def Meldadres.vanDeRuimte (m : Meldadres) : Bool := m == .bewonerGebruikerOfExploitant || m == .toezichthouder

/-- Een melding met bekwame spoed. -/
structure Vondstmelding where
  op : Dag
  bij : Meldadres
  bekwameSpoed : Bool := true
  deriving DecidableEq, Repr

/-- De bewaargeving aan een gemeente (art. 5:5 lid 1 onder c en lid 3). -/
@[artikel "5:5" 1, artikel "5:5" 3]
structure Inbewaringgeving where
  op : Dag
  /-- Op vordering van de gemeente; anders uit eigen beweging van de vinder. -/
  opVordering : Bool := false
  deriving DecidableEq, Repr

/-- Een gevonden onbeheerde zaak die de vinder onder zich nam (art. 5:5–5:12). -/
@[artikel "5:5" 1, artikel "5:12"]
structure Vondst where
  /-- Lid 1 onder a, slot: terstond meegedeeld aan wie hij als eigenaar of tot ontvangst bevoegd mocht beschouwen. -/
  terstondGemeldAanEigenaar : Option Dag := none
  /-- Lid 1 onder a: de aangifte. -/
  aangifte : Option Vondstmelding := none
  /-- Lid 1 onder b: gevonden in een woning, gebouw of vervoermiddel. -/
  inGebouwOfVervoermiddel : Bool := false
  /-- Lid 1 onder b: de mededeling daar. -/
  mededelingTerPlaatse : Option Vondstmelding := none
  /-- Lid 1 onder c: een gemeente heeft de zaak opgevorderd. -/
  gevorderd : Bool := false
  inBewaring : Option Inbewaringgeving := none
  /-- Art. 5:12 onder b: aangewezen als niet-kostbare zaak. -/
  nietKostbaar : Bool := false
  /-- Art. 5:12 onder c: bij algemene maatregel van bestuur vrijgesteld van de aangifteplicht. -/
  vrijgesteldVanAangifte : Bool := false
  /-- Art. 5:6 lid 1: na het jaar nog in de macht van de vinder of de gemeente. -/
  nogInMacht : Bool := true
  /-- Art. 5:6 lid 4: de dag waarop de eigenaar zich meldde bij wie de zaak bewaart. -/
  eigenaarGemeldOp : Option Dag := none
  deriving DecidableEq, Repr

/-- De geldige aangifte: bij de aangewezen ambtenaar en met bekwame spoed. -/
@[artikel "5:5" 1, artikel "5:5" 2]
def Vondst.geldigeAangifte (v : Vondst) : Option Dag := (v.aangifte.filter fun m => m.bij == .aangewezenAmbtenaar && m.bekwameSpoed).map (·.op)

/-- Art. 5:5 lid 1: heeft de vinder aan zijn plichten voldaan? Wie de eigenaar terstond inlichtte, hoeft geen aangifte te doen en ook niets ter plaatse te melden (onder b, slot). -/
@[artikel "5:5" 1, artikel "5:12"]
def Vondst.voldaan (v : Vondst) : Bool :=
  let ingelicht := v.terstondGemeldAanEigenaar.isSome
  (ingelicht || v.vrijgesteldVanAangifte || v.geldigeAangifte.isSome) &&
    (ingelicht || !v.inGebouwOfVervoermiddel || v.mededelingTerPlaatse.any fun m => m.bij.vanDeRuimte && m.bekwameSpoed) &&
    (!v.gevorderd || v.inBewaring.isSome)

/-- Art. 5:5 lid 3: tot de zaak bij een gemeente ligt, zorgt de vinder zelf voor bewaring en onderhoud. Lid 4: van de ambtenaar kan hij een bewijs van aangifte of inbewaringgeving verlangen. Eerst de zorgplicht, dan het bewijs. -/
@[artikel "5:5" 3, artikel "5:5" 4]
def Vondst.zorgplichtEnBewijs (v : Vondst) : Bool × Bool := (v.inBewaring.isNone, v.geldigeAangifte.isSome || v.inBewaring.isSome)

/-- **Wie in de trein een telefoon vindt en alleen de gemeente belt, doet te weinig**: de conducteur of vervoerder moet het ook horen. Belde hij meteen de eigenaar, dan is niets anders nodig, maar een bewijs krijgt hij dan ook niet. -/
theorem art5_5_trein (d : Dag) : let v : Vondst := { inGebouwOfVervoermiddel := true, aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ }
    v.voldaan = false ∧ Vondst.voldaan { v with mededelingTerPlaatse := some ⟨d, .toezichthouder, true⟩ } = true ∧
    Vondst.voldaan { inGebouwOfVervoermiddel := true, terstondGemeldAanEigenaar := some d } = true ∧
    Vondst.zorgplichtEnBewijs { terstondGemeldAanEigenaar := some d } = (true, false) := by
  simp [Vondst.voldaan, Vondst.geldigeAangifte, Vondst.zorgplichtEnBewijs, Meldadres.vanDeRuimte]

/-! ## Eigenaar worden, of de burgemeester aan zet (art. 5:6 en 5:11) -/

/-- Art. 5:6 lid 2, aanhef: een niet-kostbare zaak die de vinder uit eigen beweging inleverde. Lid 1 geldt dan niet. -/
@[artikel "5:6" 2]
def Vondst.nietKostbaarIngeleverd (v : Vondst) : Bool := v.nietKostbaar && v.inBewaring.any (!·.opVordering)

/-- De dag van de "aangifte of mededeling" waarmee het jaar van art. 5:6 lid 1 begint. Zijn beide gedaan, dan telt de eerste. -/
@[artikel "5:6" 1]
def Vondst.meldingsdag (v : Vondst) : Option Dag := eerste v.terstondGemeldAanEigenaar v.geldigeAangifte

/-- Art. 5:6 lid 1 en 4: de dag waarop de vinder eigenaar wordt. -/
@[artikel "5:6" 1, artikel "5:6" 4]
def Vondst.verkrijgtOp (v : Vondst) : Option Dag :=
  if v.voldaan && !v.nietKostbaarIngeleverd && v.nogInMacht then
    (v.meldingsdag.map (jarenLater · 1)).filter fun e => !v.eigenaarGemeldOp.any (· < e)
  else none

/-- Art. 5:6 lid 2 en 3: vanaf welke dag de burgemeester de zaak mag verkopen, weggeven of vernietigen: drie maanden na inlevering van iets niet-kostbaars, een jaar als lid 1 om een andere reden niet geldt. -/
@[artikel "5:6" 2, artikel "5:6" 3]
def Vondst.burgemeesterVanaf (v : Vondst) : Option Dag := v.inBewaring.bind fun b =>
  if v.nietKostbaarIngeleverd then some (maandenLater b.op 3) else if v.voldaan then none else some (jarenLater b.op 1)

/-- Art. 5:6 lid 2–4: mag de burgemeester op dag `op`? Niet als de eigenaar zich voor het einde van de termijn meldde, en ook niet als hij later kwam maar de gemeente de zaak redelijkerwijs nog kan teruggeven. -/
@[artikel "5:6" 2, artikel "5:6" 3, artikel "5:6" 4]
def Vondst.burgemeesterMag (v : Vondst) (op : Dag) (nogTerugTeGeven : Bool) : Bool :=
  v.burgemeesterVanaf.any fun e => decide (e ≤ op) && !v.eigenaarGemeldOp.any fun m => decide (m < e) || (decide (m ≤ op) && nogTerugTeGeven)

/-- **Meldt de eigenaar zich voor het einde van de termijn, dan is de burgemeester zijn bevoegdheid kwijt; meldt hij zich later, dan alleen als de zaak er nog is.** Iets niet-kostbaars, ingeleverd op 12 januari 2026: de termijn eindigt op 12 april. -/
theorem art5_6_eigenaarGemeld : let v : Vondst := { nietKostbaar := true, inBewaring := some { op := Datum.nr ⟨2026, 1, 12⟩ } }; let op := Datum.nr ⟨2026, 5, 1⟩
    v.burgemeesterMag (Datum.nr ⟨2026, 4, 11⟩) false = false ∧ v.burgemeesterMag (Datum.nr ⟨2026, 4, 12⟩) false = true ∧ Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 4, 11⟩) } op false = false ∧
    Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 4, 12⟩) } op false = true ∧ Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 4, 12⟩) } op true = false ∧
    Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (op + 1) } op true = true := by decide +kernel

/-- **Na precies een jaar is de fiets van de vinder.** Aangifte op 10 januari 2025: meldt de eigenaar zich op 9 januari 2026, dan houdt hij zijn fiets; op 10 januari is hij te laat. -/
theorem art5_6_fiets : let v : Vondst := { aangifte := some ⟨Datum.nr ⟨2025, 1, 10⟩, .aangewezenAmbtenaar, true⟩ }
    v.verkrijgtOp = some (Datum.nr ⟨2026, 1, 10⟩) ∧ Vondst.verkrijgtOp { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 1, 9⟩) } = none ∧
    Vondst.verkrijgtOp { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 1, 10⟩) } = some (Datum.nr ⟨2026, 1, 10⟩) := by decide +kernel

/-- **Wie een paraplu netjes inlevert, wordt nooit eigenaar; wie hem thuis bewaart en aangeeft wel.** Voor aangewezen niet-kostbare zaken geldt lid 1 niet meer zodra de vinder ze uit zichzelf inlevert. -/
theorem art5_6_paraplu (v : Vondst) (h : v.nietKostbaarIngeleverd = true) : v.verkrijgtOp = none ∧ v.burgemeesterVanaf = v.inBewaring.map fun b => maandenLater b.op 3 := by
  refine ⟨by simp [Vondst.verkrijgtOp, h], ?_⟩
  cases hb : v.inBewaring <;> simp [Vondst.burgemeesterVanaf, h, hb]

/-- **Wie zwijgt, wint er niets mee**: zonder melding geen eigendom na een jaar. Alleen de verjaring van twintig jaar (art. 3:105) helpt wie de zaak voor zichzelf houdt. -/
theorem art5_6_zwijgen (v : Vondst) (h1 : v.terstondGemeldAanEigenaar = none) (h2 : v.aangifte = none) : v.verkrijgtOp = none := by
  simp [Vondst.verkrijgtOp, Vondst.meldingsdag, Vondst.geldigeAangifte, h1, h2, eerste]

/-- **De vrijstelling van aangifte kan de vinder de eigendom kosten.** Het jaar van art. 5:6 lid 1 begint met de aangifte of mededeling; wie is vrijgesteld en niets meldt, heeft aan zijn plichten voldaan maar geen begin van de termijn. -/
theorem art5_12_vrijgesteld (b : Option Inbewaringgeving) (h : b.isNone) : let v : Vondst := { vrijgesteldVanAangifte := true, inBewaring := b }
    v.voldaan = true ∧ v.verkrijgtOp = none ∧ v.burgemeesterVanaf = none := by
  cases b <;> simp_all [Vondst.voldaan, Vondst.verkrijgtOp, Vondst.meldingsdag, Vondst.geldigeAangifte, eerste, Vondst.burgemeesterVanaf]

/-- Art. 5:11: de vinder werd eigenaar van een zaak bij de gemeente, maar meldde zich niet binnen een maand. Dan mag de burgemeester haar verkopen, weggeven of vernietigen. -/
@[artikel "5:11"]
def Vondst.nietAfgehaald (v : Vondst) (vinderGemeldOp : Option Dag) (op : Dag) : Bool :=
  v.inBewaring.isSome && v.verkrijgtOp.any fun d => (AlgemeneTermijnenwet.einddag d (.maanden 1)).any fun e => decide (e < op) && !vinderGemeldOp.any (· ≤ e)

/-- **De vinder is eigenaar en kan het in een maand weer kwijtraken.** Verkregen op zaterdag 10 januari 2026: de maand loopt tot en met 10 februari, en op 11 februari mag de burgemeester verkopen. -/
theorem art5_11_maand : let v : Vondst := { aangifte := some ⟨Datum.nr ⟨2025, 1, 10⟩, .aangewezenAmbtenaar, true⟩, gevorderd := true, inBewaring := some ⟨Datum.nr ⟨2025, 1, 12⟩, true⟩ }
    v.nietAfgehaald none (Datum.nr ⟨2026, 2, 10⟩) = false ∧ v.nietAfgehaald none (Datum.nr ⟨2026, 2, 11⟩) = true ∧
    v.nietAfgehaald (some (Datum.nr ⟨2026, 2, 10⟩)) (Datum.nr ⟨2026, 2, 11⟩) = false := by decide +kernel

/-! ## Afgeven ter plaatse, bederf, dieren en geld (art. 5:7–5:9) -/

/-- Art. 5:7: door de zaak onverwijld af te geven aan de bewoner, gebruiker of exploitant van de ruimte of zijn toezichthouder gaat de hele positie van de vinder over. -/
@[artikel "5:7"]
def art5_7_positieOvergegaan (afgegevenAan : Option Meldadres) (onverwijld : Bool) : Bool := onverwijld && afgegevenAan.any (·.vanDeRuimte)

/-- Art. 5:10 lid 2 en 5:7, slot: recht op een redelijke beloning, naar omstandigheden (`omstandigheden`). Wie zijn positie overdroeg krijgt niets, en wie haar kreeg evenmin. -/
@[artikel "5:10" 2, artikel "5:7"]
def art5_10_beloning (v : Vondst) (omstandigheden : Bool) (afgegevenAan : Option Meldadres) (onverwijld : Bool) : Bool :=
  v.voldaan && omstandigheden && !art5_7_positieOvergegaan afgegevenAan onverwijld

/-- **Wie de portemonnee bij de kassa afgeeft, krijgt geen vindersloon; wie hem bij de gemeente aangeeft kan het wel krijgen.** -/
theorem art5_7_kassa (v : Vondst) (h : v.voldaan = true) : art5_10_beloning v true (some .bewonerGebruikerOfExploitant) true = false ∧ art5_10_beloning v true none false = true := by
  simp [art5_10_beloning, art5_7_positieOvergegaan, Meldadres.vanDeRuimte, h]

/-- Wat de burgemeester met een bewaarde zaak mag doen (art. 5:8). -/
@[artikel "5:8" 1, artikel "5:8" 2, artikel "5:8" 3]
inductive Vondstmaatregel where
  | bewaren
  | verkopen
  | omNietOverdragenOfVernietigen
  | omNietOverdragen
  | afmaken
  deriving DecidableEq, Repr

/-- Art. 5:8 lid 1 en 2: bij snel bederf of onevenredige kosten of nadeel verkopen, of weggeven of vernietigen als verkoop niet gaat. -/
@[artikel "5:8" 1, artikel "5:8" 2]
def art5_8_zaak (bederfOfAchteruitgang onevenredigeKostenOfNadeel geschiktVoorVerkoop : Bool) : Vondstmaatregel :=
  if !(bederfOfAchteruitgang || onevenredigeKostenOfNadeel) then .bewaren else if geschiktVoorVerkoop then .verkopen else .omNietOverdragenOfVernietigen

/-- Art. 5:8 lid 3: een gevonden dier. Na twee weken bewaring eerst proberen te verkopen, dan weggeven, en pas daarna afmaken. De twee weken gelden niet bij onevenredig hoge kosten of een geneeskundige noodzaak tot afmaken. -/
@[artikel "5:8" 3]
def art5_8_dier (inBewaring op : Dag) (onevenredigeKosten afmakenGeneeskundigVereist koperGevonden ontvangerGevonden : Bool) : Vondstmaatregel :=
  if !(onevenredigeKosten || afmakenGeneeskundigVereist || decide (inBewaring + 14 ≤ op)) then .bewaren
  else if koperGevonden then .verkopen else if ontvangerGevonden then .omNietOverdragen else .afmaken

/-- **Een gezonde hond die iemand gratis wil hebben, mag de burgemeester nooit laten afmaken**, en de eerste twee weken mag hij bij gewone kosten niets. -/
theorem art5_8_hond (b op : Dag) (k g v : Bool) : art5_8_dier b op k g v true ≠ .afmaken ∧ (op < b + 14 → art5_8_dier b op false false v false = .bewaren) := by
  constructor
  · unfold art5_8_dier; split <;> (try split) <;> simp
  · intro h; simp [art5_8_dier, Nat.not_le.2 h]

/-- Taart en een lekkend vat: de een wordt verkocht, de ander vernietigd; een ring blijft gewoon liggen. -/
theorem art5_8_taart : art5_8_zaak true false true = .verkopen ∧ art5_8_zaak false true false = .omNietOverdragenOfVernietigen ∧ art5_8_zaak false false true = .bewaren := by decide

/-- Art. 5:9 en 5:8 lid 4: wat de gemeente nog moet uitkeren van bewaard geld. De opbrengst van een verkochte zaak treedt in de plaats van die zaak en is zelf geld. Het recht vervalt zodra de burgemeester voor rekening van de gemeente
had mogen verkopen: volgens art. 5:6 of, tegenover de vinder die eigenaar werd, art. 5:11. -/
@[artikel "5:8" 4, artikel "5:9"]
def Vondst.uitTeKeren (v : Vondst) (geldOfOpbrengst : Nat) (vinderGemeldOp : Option Dag) (op : Dag) : Nat :=
  if v.burgemeesterMag op false || v.nietAfgehaald vinderGemeldOp op then 0 else geldOfOpbrengst

/-- **Gevonden geld dat zonder aangifte bij de gemeente ligt, is na een jaar van de gemeente.** Ingeleverd op 12 januari 2025: op 11 januari 2026 krijgt de eigenaar nog alles, een dag later niets. -/
theorem art5_9_geld (n : Nat) : let v : Vondst := { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } }
    v.uitTeKeren n none (Datum.nr ⟨2026, 1, 11⟩) = n ∧ v.uitTeKeren n none (Datum.nr ⟨2026, 1, 12⟩) = 0 := by
  have h1 : Vondst.burgemeesterMag { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } } (Datum.nr ⟨2026, 1, 11⟩) false = false := by decide +kernel
  have h2 : Vondst.burgemeesterMag { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } } (Datum.nr ⟨2026, 1, 12⟩) false = true := by decide +kernel
  have h3 : Vondst.nietAfgehaald { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } } none (Datum.nr ⟨2026, 1, 11⟩) = false := by decide +kernel
  simp [Vondst.uitTeKeren, h1, h2, h3]

/-! ## Kosten (art. 5:10 lid 1) -/

/-- Art. 5:10 lid 1: tot de kosten van bewaring, onderhoud en opsporing zijn betaald, mag de gemeente of de vinder die zijn plichten nakwam de afgifte opschorten. Dat is een retentierecht (art. 3:290). Wie de zaak opeist, moet zelf de kosten vergoeden en is dus altijd de schuldenaar (`Afgifteiser.schuldenaar`), hoe oud zijn recht ook is. -/
@[artikel "5:10" 1]
def Vondst.retentie (v : Vondst) (kosten betaald : Nat) (gevondenOp kostenOp : Dag) : Retentie :=
  { wettelijkGeval := v.voldaan || v.inBewaring.isSome, openstaand := kosten - betaald, vorderingOntstaan := kostenOp, inMachtSinds := gevondenOp }

/-- **De slordige vinder moet de hond meteen teruggeven, de keurige pas na betaling van het voer.** -/
theorem art5_10_voer (g k : Dag) (d : Dag) : let slordig : Vondst := {}; let keurig : Vondst := { terstondGemeldAanEigenaar := some d }
    art5_2_kanOpeisen true (.retentierecht (slordig.retentie 5000 0 g k) .schuldenaar) = true ∧ art5_2_kanOpeisen true (.retentierecht (keurig.retentie 5000 0 g k) .schuldenaar) = false ∧
    art5_2_kanOpeisen true (.retentierecht (keurig.retentie 5000 5000 g k) .schuldenaar) = true := by
  simp [art5_2_kanOpeisen, Houdtitel.geeftRecht, Vondst.retentie, Retentie.werktTegen, Retentie.magOpschorten, Vondst.voldaan, Vondst.geldigeAangifte]

/-- Art. 5:10 lid 1, laatste zin: wie de kosten niet binnen een maand na de opgave betaalt, wordt geacht zijn recht te hebben prijsgegeven. -/
@[artikel "5:10" 1]
def art5_10_prijsgegeven (opgegeven : Dag) (betaaldOp : Option Dag) (op : Dag) : Bool :=
  (AlgemeneTermijnenwet.einddag opgegeven (.maanden 1)).any fun e => decide (e < op) && !betaaldOp.any (· ≤ e)

/-- **Een maand niet betalen kost de eigenaar zijn hond**, hoe laag de rekening ook is. Opgegeven op 2 maart 2026: betalen kan tot en met 2 april. -/
theorem art5_10_maand : art5_10_prijsgegeven (Datum.nr ⟨2026, 3, 2⟩) none (Datum.nr ⟨2026, 4, 2⟩) = false ∧ art5_10_prijsgegeven (Datum.nr ⟨2026, 3, 2⟩) none (Datum.nr ⟨2026, 4, 3⟩) = true ∧
    art5_10_prijsgegeven (Datum.nr ⟨2026, 3, 2⟩) (some (Datum.nr ⟨2026, 4, 2⟩)) (Datum.nr ⟨2026, 4, 3⟩) = false := by decide +kernel

/-! ## Een schat (art. 5:13) -/

/-- Art. 5:13 lid 2: "een zaak van waarde, die zolang verborgen is geweest dat daardoor de eigenaar niet meer kan worden opgespoord". -/
@[artikel "5:13" 2]
structure Verborgen where
  vanWaarde : Bool := true
  langVerborgen : Bool := true
  /-- Juist door die lange tijd is de eigenaar niet meer te vinden. -/
  eigenaarDaardoorOnvindbaar : Bool := true
  deriving DecidableEq, Repr

@[artikel "5:13" 2]
def Verborgen.schat (v : Verborgen) : Bool := v.vanWaarde && v.langVerborgen && v.eigenaarDaardoorOnvindbaar

/-- Twee gelijke delen van een bedrag in hele centen, naar beneden afgerond. Ook gebruikt voor de kosten van afpaling en scheidsmuur (art. 5:46 en 5:49). -/
@[artikel "5:13" 1]
def gelijkeHelften (bedrag : Nat) : List Nat := evenredig bedrag [1, 1]

/-- Art. 5:13 lid 1: het deel van de ontdekker en van de eigenaar van de zaak waarin de schat zat. Geen schat: dan gelden de regels voor de vinder en krijgt niemand hier iets. -/
@[artikel "5:13" 1]
def Verborgen.delen (v : Verborgen) (waarde : Nat) : List Nat := if v.schat then gelijkeHelften waarde else []

/-- **De timmerman die onder de vloer gouden munten vindt, krijgt de helft**, ook als hij in opdracht werkte. Is de eigenaar nog te vinden, dan is het geen schat en moet alles terug. -/
theorem art5_13_vloer : Verborgen.delen {} 1000000 = [500000, 500000] ∧ Verborgen.delen { eigenaarDaardoorOnvindbaar := false } 1000000 = [] ∧
    (∀ w, (gelijkeHelften w).sum ≤ w) := ⟨by decide, by decide, fun w => evenredig_nietMeer w _⟩

/-- Art. 5:13 lid 3: de ontdekker doet aangifte volgens art. 5:5 lid 1 onder a. Zonder aangifte, of bij twijfel over de rechthebbende, kan de gemeente de schat opvorderen. -/
@[artikel "5:13" 3]
def art5_13_gemeenteKanVorderen (v : Vondst) (rechthebbendeOnzeker : Bool) : Bool := (v.terstondGemeldAanEigenaar.isNone && v.geldigeAangifte.isNone) || rechthebbendeOnzeker

/-- Melden bij de politieagent op straat is geen aangifte: alleen de aangewezen ambtenaar telt. -/
theorem art5_13_verkeerdeAmbtenaar (d : Dag) : art5_13_gemeenteKanVorderen { aangifte := some ⟨d, .anders, true⟩ } false = true ∧
    art5_13_gemeenteKanVorderen { aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ } false = false := by
  simp [art5_13_gemeenteKanVorderen, Vondst.geldigeAangifte]

end Wetgeving.BurgerlijkWetboek
