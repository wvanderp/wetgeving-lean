import Wetgeving.Europa.RichtlijnConsumentenkrediet.H02.Informatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 2A, afdeling 1: wat consumentenkrediet is, reclame, kosten en bemiddelaars (art. 7:57–7:60 en 7:71–7:73)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De titel verwijst naar Richtlijn 2008/48/EG, die op 20 november 2026 is ingetrokken; zie `BEVINDINGEN.md`. Bedragen in centen, percentages in honderdsten van een procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)
open RichtlijnConsumentenkrediet (Reclamegegeven isJkp)

/-! ## Wat een kredietovereenkomst is (art. 7:57 lid 1) -/

/-- In welke vorm het krediet wordt gegeven (art. 7:57 lid 1 onder c, d, e en o). -/
@[artikel "7:57" 1]
inductive Kredietvorm where
  /-- c: een lening, uitstel van betaling of een soortgelijke faciliteit. -/
  | gewoon
  /-- d: rood staan volgens een uitdrukkelijke overeenkomst. `opVerzoek`: de bank kan het altijd terugvragen. -/
  | debetstand (opVerzoek : Bool)
  /-- e: rood staan dat stilzwijgend wordt aanvaard, boven het tegoed of boven wat is afgesproken. -/
  | overschrijding
  /-- o: doorlopend krediet met effecten als onderpand, voor transacties waarbij de kredietgever betrokken is. -/
  | effectenkrediet
  deriving DecidableEq, Repr

/-- Waarom een kredietovereenkomst buiten de titel valt (art. 7:58 lid 2, zonder onder d). -/
@[artikel "7:58" 2]
inductive Kredietuitzondering where
  /-- a: gewaarborgd door hypotheek, een vergelijkbare zekerheid op een registergoed, of een recht daarop tegen gebruikelijke hypotheekvoorwaarden. -/
  | registergoedAlsZekerheid
  /-- b: om eigendom van grond of een gebouw te krijgen of te houden. -/
  | grondOfGebouw
  /-- c: huur of lease. `aankoopplicht`: de huurder moet het kopen, of de kredietgever kan dat eenzijdig beslissen; `goederenkrediet`: het is goederenkrediet volgens art. 7:84. -/
  | huurOfLease (aankoopplicht goederenkrediet : Bool)
  /-- e: rente en kosten. `kosteloos`: geen; `onbetekenend`: slechts onbetekenende kosten. -/
  | kosten (kosteloos onbetekenend : Bool)
  /-- f: van de werkgever, als nevenactiviteit, rentevrij of goedkoper dan de markt. -/
  | werkgever (nevenactiviteit rentevrijOfGoedkoper aanPubliek : Bool)
  /-- g: een schikking voor de rechter of een andere bevoegde instantie. -/
  | schikking
  /-- h: uitstel van een bestaande schuld. -/
  | uitstelBestaandeSchuld (kosteloos : Bool)
  /-- i: tegen afgifte van een goed; `alleenPand`: de consument staat alleen met dat goed in. -/
  | goedInBewaring (alleenPand : Bool)
  /-- j: volgens een wettelijke bepaling van algemeen belang aan een beperkt publiek. `gunstiger`: rentevrij, goedkoper of tegen betere voorwaarden zonder hogere rente. -/
  | algemeenBelang (beperktPubliek gunstiger : Bool)
  deriving DecidableEq, Repr

/-- Een krediet, voor zover art. 7:57 en 7:58 ernaar vragen. -/
@[artikel "7:57" 1, artikel "7:58" 1, artikel "7:58" 2]
structure Krediet where
  kredietgever : Partij := ⟨false, true⟩
  nemer : Partij := ⟨true, false⟩
  vorm : Kredietvorm := .gewoon
  /-- Onder c: een doorlopende dienst of levering van dezelfde goederen, in termijnen betaald zolang er wordt geleverd, zoals een energiecontract. -/
  doorlopendeLevering : Bool := false
  gesloten : Dag
  /-- De dag waarop het krediet uiterlijk moet zijn terugbetaald; `none`: zonder zo'n dag. -/
  terugUiterlijk : Option Dag := none
  uitzonderingen : List Kredietuitzondering := []
  deriving DecidableEq, Repr

namespace Krediet

/-- Art. 7:57 lid 1 onder a–c: is dit een kredietovereenkomst? Tussen iemand die in beroep of bedrijf krediet geeft en een consument. -/
@[artikel "7:57" 1]
def kredietovereenkomst (k : Krediet) : Bool := k.kredietgever.inBeroepOfBedrijf && k.nemer.consument && !k.doorlopendeLevering

/-- Moet het krediet binnen dit aantal maanden zijn terugbetaald?
Leeskeuze: de maanden lopen van datum tot datum, dus drie maanden na 28 februari eindigen op 28 mei. Zo telt ook het spiegelbeeld, "langer is dan drie maanden nadat" in art. 7:84 lid 1 (`Goederenkrediet.langerDanDrieMaanden`), en een uitzondering op de bescherming van de consument wordt zo niet ruimer. Andere lezing: de maanden beginnen de dag erna en lopen dan tot en met 31 mei, zoals bij art. 7:229 en 7:230a (`termijnEindeMaanden`). Het verschil bestaat alleen na de laatste dag van een korte maand. -/
@[artikel "7:58" 2, artikel "7:58" 3]
def binnenMaanden (k : Krediet) (n : Nat) : Bool := k.terugUiterlijk.any (· ≤ maandenLater k.gesloten n)

end Krediet

/-- Art. 7:58 lid 2: geldt deze uitzondering? `binnenDrieMaanden`: het krediet moet binnen drie maanden terug. -/
@[artikel "7:58" 2]
def Kredietuitzondering.geldt (binnenDrieMaanden : Bool) : Kredietuitzondering → Bool
  | .registergoedAlsZekerheid | .grondOfGebouw | .schikking => true
  | .huurOfLease aankoop goederenkrediet => !aankoop && !goederenkrediet
  | .kosten kosteloos onbetekenend => kosteloos || (onbetekenend && binnenDrieMaanden)
  | .werkgever neven goedkoper publiek => neven && goedkoper && !publiek
  | .uitstelBestaandeSchuld kosteloos => kosteloos
  | .goedInBewaring alleenPand => alleenPand
  | .algemeenBelang beperkt gunstiger => beperkt && gunstiger

/-- Hoeveel van afdeling 1 voor een krediet geldt (art. 7:58). -/
@[artikel "7:58" 1, artikel "7:58" 2, artikel "7:58" 3, artikel "7:58" 4]
inductive Kredietregime where
  | geen
  | volledig
  /-- Lid 3: rood staan dat op verzoek of binnen drie maanden terug moet. -/
  | kortRood
  /-- Lid 4 -/
  | overschrijding
  deriving DecidableEq, Repr

/-- Art. 7:58: welk regime geldt er? -/
@[artikel "7:58" 1, artikel "7:58" 2, artikel "7:58" 3, artikel "7:58" 4]
def Krediet.regime (k : Krediet) : Kredietregime :=
  if !k.kredietovereenkomst || k.uitzonderingen.any (·.geldt (k.binnenMaanden 3)) then .geen else match k.vorm with
    | .overschrijding => .overschrijding
    | .debetstand opVerzoek => if k.binnenMaanden 1 then .geen else if opVerzoek || k.binnenMaanden 3 then .kortRood else .volledig
    | .gewoon | .effectenkrediet => .volledig

/-- Art. 7:58 lid 3 en 4: geldt deze bepaling van afdeling 1? `standaardinfoOntbreekt`: de kredietgever geeft bij kort rood staan de informatie van art. 4 lid 2 onder a–c of art. 6 van de richtlijn niet; alleen dan gelden art. 7:59 en 7:60.
Art. 7:61a en 7:70a, van 18 juli 2025, staan niet in deze opsommingen. -/
@[artikel "7:58" 1, artikel "7:58" 3, artikel "7:58" 4]
def Kredietregime.geldt (r : Kredietregime) (artikel : String) (lid : Nat := 1) (standaardinfoOntbreekt : Bool := false) : Bool := match r with
  | .geen => false
  | .volledig => true
  | .kortRood => ["57", "58", "63", "67", "69", "71", "72", "73"].contains artikel || (artikel == "61" && [1, 5, 6].contains lid) || (["59", "60"].contains artikel && standaardinfoOntbreekt)
  | .overschrijding => ["57", "58", "70", "73"].contains artikel

/-- **Lenen bij de bank valt onder de titel, lenen bij een vriend niet**, en een lening van de bank aan een bedrijf ook niet. Een energiecontract is geen krediet. -/
theorem art7_57_vriend (d : Dag) : ({ gesloten := d } : Krediet).regime = .volledig ∧ ({ gesloten := d, kredietgever := ⟨true, false⟩ } : Krediet).regime = .geen ∧ ({ gesloten := d, nemer := ⟨false, true⟩ } : Krediet).regime = .geen ∧
    ({ gesloten := d, nemer := ⟨true, true⟩ } : Krediet).regime = .geen ∧ ({ gesloten := d, doorlopendeLevering := true } : Krediet).regime = .geen ∧ ({ gesloten := d, vorm := .effectenkrediet } : Krediet).regime = .volledig := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Gratis achteraf betalen valt buiten de titel, en met kleine kosten ook als het binnen drie maanden moet.** Geld lenen op 2 maart 2026: terug op 2 juni telt als binnen drie maanden, terug op 3 juni niet. -/
theorem art7_58_achterafBetalen : let k (kosteloos onbetekenend : Bool) (terug : Datum) : Krediet := { gesloten := Datum.nr ⟨2026, 3, 2⟩, terugUiterlijk := some terug.nr, uitzonderingen := [.kosten kosteloos onbetekenend] }
    (k true false ⟨2027, 3, 2⟩).regime = .geen ∧ (k false true ⟨2026, 6, 2⟩).regime = .geen ∧ (k false true ⟨2026, 6, 3⟩).regime = .volledig ∧ (k false false ⟨2026, 6, 2⟩).regime = .volledig ∧
    ({ gesloten := 100, uitzonderingen := [.kosten false true] } : Krediet).regime = .volledig := by decide +kernel

/-- Private lease met een koopplicht valt eronder, gewone huur niet. De andere uitzonderingen gelden alleen als aan al hun eisen is voldaan. -/
theorem art7_58_uitzonderingen (b : Bool) : [Kredietuitzondering.huurOfLease true false, .huurOfLease false true, .huurOfLease false false].map (·.geldt b) = [false, false, true] ∧
    [Kredietuitzondering.werkgever true true false, .werkgever false true false, .werkgever true false false, .werkgever true true true].map (·.geldt b) = [true, false, false, false] ∧
    [Kredietuitzondering.registergoedAlsZekerheid, .grondOfGebouw, .schikking, .uitstelBestaandeSchuld true, .goedInBewaring true, .algemeenBelang true true].all (·.geldt b) = true ∧
    [Kredietuitzondering.uitstelBestaandeSchuld false, .goedInBewaring false, .algemeenBelang false true, .algemeenBelang true false].any (·.geldt b) = false := by cases b <;> decide

/-- **Rood staan kent vier gradaties.** Moet het binnen een maand worden aangevuld, dan geldt niets; kan de bank het altijd terugvragen of moet het binnen drie maanden, dan een deel; anders alles. Stilzwijgend rood staan heeft een eigen, korte lijst. -/
theorem art7_58_roodStaan : let k (v : Kredietvorm) (terug : Option Datum) : Krediet := { gesloten := Datum.nr ⟨2026, 3, 2⟩, vorm := v, terugUiterlijk := terug.map (·.nr) }
    (k (.debetstand true) (some ⟨2026, 4, 2⟩)).regime = .geen ∧ (k (.debetstand false) (some ⟨2026, 4, 3⟩)).regime = .kortRood ∧ (k (.debetstand false) (some ⟨2026, 6, 2⟩)).regime = .kortRood ∧ (k (.debetstand false) (some ⟨2026, 6, 3⟩)).regime = .volledig ∧
    (k (.debetstand true) none).regime = .kortRood ∧ (k (.debetstand false) none).regime = .volledig ∧ (k .overschrijding none).regime = .overschrijding := by decide +kernel

/-- **Wie rood mag staan tot de bank het terugvraagt, heeft geen veertien dagen bedenktijd en geen recht op een respijtregeling volgens deze titel**; de wet noemt art. 7:66 en 7:70a niet. De regels over dwingend recht gelden overal. -/
theorem art7_58_lid3_lijst : ["61a", "62", "65", "66", "68", "70a"].map (Kredietregime.kortRood.geldt ·) = [false, false, false, false, false, false] ∧ [1, 2, 3, 4, 5, 6, 7].filter (fun l => Kredietregime.kortRood.geldt "61" l) = [1, 5, 6] ∧
    Kredietregime.kortRood.geldt "59" = false ∧ Kredietregime.kortRood.geldt "59" 1 true = true ∧ Kredietregime.kortRood.geldt "60" 1 true = true ∧ Kredietregime.kortRood.geldt "66" 1 true = false ∧
    [Kredietregime.volledig, .kortRood, .overschrijding, .geen].map (·.geldt "73") = [true, true, true, false] ∧ ["63", "67", "69", "71", "72"].all (Kredietregime.kortRood.geldt ·) = true ∧ ["57", "58", "70", "73"].all (Kredietregime.overschrijding.geldt ·) = true ∧
    Kredietregime.overschrijding.geldt "61" = false := by decide

/-! ## Kosten en percentage (art. 7:57 lid 1 onder g–l, lid 2–4 en art. 7:71) -/

/-- Een kostenpost voor de consument (art. 7:57 lid 1 onder g, lid 2 en 3). -/
@[artikel "7:57" 1, artikel "7:57" 2, artikel "7:57" 3]
inductive Kredietkosten where
  /-- g: rente, commissie, belasting of een andere vergoeding. `bekend`: bekend aan de kredietgever. -/
  | vergoeding (bekend : Bool)
  | notaris
  /-- Lid 2: een nevendienst, zoals een verzekering. `verplicht`: nodig om het krediet (op deze voorwaarden) te krijgen. -/
  | nevendienst (verplicht : Bool)
  /-- Lid 3: beheer van de rekening, het betaalmiddel en betalingsverrichtingen. `facultatief`: de rekening hoeft niet; `apartVastgesteld`: de kosten staan duidelijk en afzonderlijk in een overeenkomst. -/
  | rekening (facultatief apartVastgesteld : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:57 lid 1 onder g, lid 2 en 3: telt de post mee? Rekeningkosten alleen voor het jaarlijks kostenpercentage. -/
@[artikel "7:57" 1, artikel "7:57" 2, artikel "7:57" 3]
def Kredietkosten.teltMee (voorPercentage : Bool) : Kredietkosten → Bool
  | .vergoeding bekend => bekend
  | .notaris => false
  | .nevendienst verplicht => verplicht
  | .rekening facultatief apart => voorPercentage && !(facultatief && apart)

/-- Art. 7:57 lid 1 onder g en i: de totale kosten van het krediet, uit een lijst van posten met hun bedrag. -/
@[artikel "7:57" 1, artikel "7:57" 2, artikel "7:57" 3]
def totaleKredietkosten (posten : List (Kredietkosten × Nat)) (voorPercentage : Bool := false) : Nat := ((posten.filter fun p => p.1.teltMee voorPercentage).map (·.2)).sum

/-- Art. 7:57 lid 1 onder h: het totale door de consument te betalen bedrag: kredietbedrag plus kosten. -/
@[artikel "7:57" 1]
def totaalTeBetalen (kredietbedrag : Nat) (posten : List (Kredietkosten × Nat)) : Nat := kredietbedrag + totaleKredietkosten posten

/-- Art. 7:57 lid 1 onder i en 7:71: is `x` het jaarlijks kostenpercentage van een krediet dat na één keer, na `jaren`, wordt terugbetaald? De formule staat in art. 19 van de richtlijn. -/
@[artikel "7:57" 1, artikel "7:71"]
def jaarlijksKostenpercentage (kredietbedrag jaren : Nat) (posten : List (Kredietkosten × Nat)) (x : Nat) : Bool := isJkp [(0, kredietbedrag)] [(jaren, kredietbedrag + totaleKredietkosten posten true)] x

/-- **Een verplichte verzekering maakt een lening van 5% er een van 9%.** Is zij vrijwillig, dan telt zij niet mee, en de notaris telt nooit mee. -/
theorem art7_57_verzekering : let posten (verplicht : Bool) : List (Kredietkosten × Nat) := [(.vergoeding true, 5000), (.nevendienst verplicht, 4000), (.notaris, 60000)]
    totaleKredietkosten (posten true) = 9000 ∧ totaleKredietkosten (posten false) = 5000 ∧ totaalTeBetalen 100000 (posten true) = 109000 ∧ jaarlijksKostenpercentage 100000 1 (posten true) 900 = true ∧ jaarlijksKostenpercentage 100000 1 (posten false) 500 = true ∧
    jaarlijksKostenpercentage 100000 1 (posten true) 500 = false := by decide +kernel

/-- **Rekeningkosten verhogen het percentage maar niet de "totale kosten"**, tenzij de rekening vrijwillig is én de kosten apart in het contract staan. Kosten die de kredietgever niet kent, tellen niet. -/
theorem art7_57_lid3_rekening (a b : Bool) : totaleKredietkosten [(.rekening a b, 1000)] = 0 ∧ totaleKredietkosten [(.rekening true true, 1000)] true = 0 ∧ totaleKredietkosten [(.rekening false b, 1000)] true = 1000 ∧ totaleKredietkosten [(.rekening a false, 1000)] true = 1000 ∧
    totaleKredietkosten [(.vergoeding false, 1000)] true = 0 := by cases a <;> cases b <;> decide

/-- **Een verplichte betaalrekening telt in het jaarlijks kostenpercentage**: € 1.000 lenen voor € 50 rente en € 10 rekeningkosten is 6%, geen 5%. -/
theorem art7_57_lid3_percentage : let posten : List (Kredietkosten × Nat) := [(.vergoeding true, 5000), (.rekening false false, 1000)]
    jaarlijksKostenpercentage 100000 1 posten 600 = true ∧ jaarlijksKostenpercentage 100000 1 posten 500 = false := by decide +kernel

/-- Een periode van de overeenkomst met haar rente (art. 7:57 lid 1 onder k en lid 4). -/
@[artikel "7:57" 1, artikel "7:57" 4]
structure Renteperiode where
  /-- De rentevoet is bij het sluiten overeengekomen. -/
  bijSluiting : Bool := true
  /-- Zij is een vast, specifiek percentage. -/
  vastPercentage : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:57 lid 4: geldt in deze periode een vaste debetrentevoet? -/
@[artikel "7:57" 4]
def Renteperiode.vast (p : Renteperiode) : Bool := p.bijSluiting && p.vastPercentage

/-- Art. 7:57 lid 1 onder k: heeft de hele overeenkomst een vaste debetrentevoet? Eén rente of voor elke deeltermijn een vaste. -/
@[artikel "7:57" 1]
def vasteDebetrente (perioden : List Renteperiode) : Bool := !perioden.isEmpty && perioden.all (·.vast)

/-- **Drie jaar 6% en daarna de marktrente is alleen de eerste drie jaar vast**; drie jaar 6% en daarna 7% is helemaal vast. -/
theorem art7_57_lid4_deels : vasteDebetrente [{}, { vastPercentage := false }] = false ∧ [({} : Renteperiode), { vastPercentage := false }, { bijSluiting := false }].map (·.vast) = [true, false, false] ∧ vasteDebetrente [{}, {}] = true ∧ vasteDebetrente [] = false := by decide

/-! ## Krediet dat bij een koop hoort (art. 7:57 lid 1 onder n en lid 5) -/

/-- Hoe een aankoop wordt gefinancierd (art. 7:57 lid 1 onder n en lid 5). -/
@[artikel "7:57" 1, artikel "7:57" 5]
structure Aankoopfinanciering where
  /-- n 1°: het krediet dient alleen om dit goed of deze dienst te betalen. -/
  uitsluitendDaarvoor : Bool := true
  /-- Lid 5 onder a: de leverancier financiert zelf. -/
  leverancierFinanciert : Bool := false
  /-- Lid 5 onder b 1°: de kredietgever gebruikt de diensten van de leverancier bij het voorbereiden of sluiten van het krediet. -/
  viaLeverancier : Bool := false
  /-- Lid 5 onder b 2°: het goed of de dienst staat uitdrukkelijk in de kredietovereenkomst. -/
  goedVermeld : Bool := false
  /-- De overeenkomsten vormen ook zonder die gevallen, objectief gezien, een commerciële eenheid (oordeel). -/
  andersEenheid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:57 lid 5: vormen de koop en het krediet een commerciële eenheid? -/
@[artikel "7:57" 5]
def Aankoopfinanciering.commercieleEenheid (a : Aankoopfinanciering) : Bool := a.leverancierFinanciert || a.viaLeverancier || a.goedVermeld || a.andersEenheid

/-- Art. 7:57 lid 1 onder n: is het een gelieerde kredietovereenkomst? -/
@[artikel "7:57" 1]
def Aankoopfinanciering.gelieerd (a : Aankoopfinanciering) : Bool := a.uitsluitendDaarvoor && a.commercieleEenheid

/-- **De lening die de keukenzaak regelt, hoort bij de keuken; de persoonlijke lening waar je toevallig een keuken van koopt, niet.** Een creditcard dient niet alleen voor één aankoop. -/
theorem art7_57_lid5_keuken : ({ viaLeverancier := true } : Aankoopfinanciering).gelieerd = true ∧ ({ leverancierFinanciert := true } : Aankoopfinanciering).gelieerd = true ∧ ({ goedVermeld := true } : Aankoopfinanciering).gelieerd = true ∧ ({} : Aankoopfinanciering).gelieerd = false ∧
    ({ viaLeverancier := true, uitsluitendDaarvoor := false } : Aankoopfinanciering).gelieerd = false ∧ ({ andersEenheid := true } : Aankoopfinanciering).gelieerd = true := by decide

/-! ## Reclame en informatie vooraf (art. 7:59 en 7:60) -/

/-- Reclame voor effectenkrediet: wat daar extra in moet (art. 7:59 lid 2 onder a). -/
@[artikel "7:59" 2]
structure Effectenreclame where
  /-- Er staat dat het een doorlopend krediet is met effecten als onderpand. -/
  onderpandVermeld : Bool := true
  /-- Er staat dat de kredietlimiet afhangt van de waarde daarvan. -/
  limietVermeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:59: is de reclame een oneerlijke handelspraktijk? Bij effectenkrediet telt van art. 4 lid 2 van de richtlijn alleen onderdeel a, en ook de vermelding van onderpand en limiet. -/
@[artikel "7:59" 1, artikel "7:59" 2]
def kredietreclameOneerlijk (r : RichtlijnConsumentenkrediet.Reclame) (effecten : Option Effectenreclame) : Bool := match effecten with
  | none => !r.voldoet
  | some e => !r.voldoet [.debetrente] || !e.onderpandVermeld || !e.limietVermeld

/-- Art. 7:59, 7:60 lid 3 en 7:120 lid 5: het tekort als handelspraktijk van Boek 6: essentiële informatie ontbreekt. De wet bepaalt zelf dat zij oneerlijk is; dat de consument anders had besloten, hoeft daarom niet te blijken. -/
@[artikel "7:59" 1, artikel "7:60" 3, artikel "7:120" 5]
def kredietpraktijk (kredietgever : Partij) (tekort : Bool) : Handelspraktijk := { van := kredietgever, grond := .omissie (if tekort then .weggelaten else .gegeven) true true }

/-- **Reclame met alleen een lage rente maakt de lening aantastbaar.** Heeft de consument daardoor getekend, dan kan hij vernietigen (art. 6:193j lid 3) of schade vergoed krijgen. Bij volledige reclame niet. -/
theorem art7_59_lageRente : let slecht : RichtlijnConsumentenkrediet.Reclame := { vermeldt := [.debetrente] }; let goed : RichtlijnConsumentenkrediet.Reclame := { vermeldt := [.debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .totaalEnTermijnen] }; let bank : Partij := ⟨false, true⟩
    (kredietpraktijk bank (kredietreclameOneerlijk slecht none)).onrechtmatig = true ∧ (kredietpraktijk bank (kredietreclameOneerlijk slecht none)).overeenkomst true = .vernietigbaar ∧ (kredietpraktijk bank (kredietreclameOneerlijk goed none)).onrechtmatig = false ∧
    (kredietpraktijk bank (kredietreclameOneerlijk goed none)).overeenkomst true = .geldig ∧ kredietreclameOneerlijk slecht (some {}) = false ∧ kredietreclameOneerlijk goed (some { limietVermeld := false }) = true ∧ kredietreclameOneerlijk goed (some { onderpandVermeld := false }) = true ∧
    kredietreclameOneerlijk { vermeldt := [] } (some {}) = true := by decide

/-- De informatie vooraf (art. 7:60 lid 1 en 2). -/
@[artikel "7:60" 1, artikel "7:60" 2]
structure Kredietinformatie where
  /-- Geruime tijd voordat de consument is gebonden (oordeel). -/
  geruimeTijdVooraf : Bool := true
  /-- Op de wijze die de richtlijn voorschrijft: op papier of een andere duurzame drager, volgens het formulier. -/
  voorgeschrevenWijze : Bool := true
  /-- De verstrekte onderdelen van art. 5 lid 1 of 6 lid 1 van de richtlijn, naar hun letter. -/
  onderdelen : List Char
  /-- De onderdelen die in dit geval niet spelen ("in voorkomend geval"), zoals notariskosten. -/
  nietVanToepassing : List Char := []
  /-- Bij effectenkrediet, lid 2: onder a (onderpand, limiet, dekkingspercentage, spreidingseisen), b (welke) en c (per soort effect, als dat verschilt). -/
  effecten : List Char := []
  deriving DecidableEq, Repr

/-- Welke lijst van de richtlijn geldt (art. 7:60 lid 1 en 2). -/
@[artikel "7:60" 1, artikel "7:60" 2]
inductive Informatielijst where
  /-- Art. 5: een gewoon krediet. -/ | gewoon
  /-- Art. 6: kort rood staan. -/ | roodStaan
  /-- Art. 6, zonder c, d, f, h en k, en met lid 2 onder a–c. `verschillendePercentages`: per soort effect een ander dekkingspercentage. -/ | effecten (verschillendePercentages : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:60 lid 1 en 2: de letters die de richtlijn voor dit krediet vraagt. -/
@[artikel "7:60" 1, artikel "7:60" 2]
def Informatielijst.vereist : Informatielijst → List Char
  | .gewoon => RichtlijnConsumentenkrediet.art5_lid1_onderdelen
  | .roodStaan => RichtlijnConsumentenkrediet.art6_lid1_onderdelen
  | .effecten _ => RichtlijnConsumentenkrediet.art6_lid1_onderdelen.filter fun c => !['c', 'd', 'f', 'h', 'k'].contains c

/-- Art. 7:60 lid 2 onder a–c: wat er bij effectenkrediet bij moet. -/
@[artikel "7:60" 2]
def Informatielijst.extra : Informatielijst → List Char
  | .effecten verschillend => ['a', 'b'] ++ if verschillend then ['c'] else []
  | _ => []

/-- Art. 7:60 lid 1–3: voldoet de informatie? Zo niet, dan is er een oneerlijke handelspraktijk (`kredietpraktijk`). -/
@[artikel "7:60" 1, artikel "7:60" 2, artikel "7:60" 3]
def Kredietinformatie.voldoet (i : Kredietinformatie) (l : Informatielijst) : Bool :=
  i.geruimeTijdVooraf && i.voorgeschrevenWijze && l.vereist.all (fun c => i.onderdelen.contains c || i.nietVanToepassing.contains c) && l.extra.all i.effecten.contains

/-- **Een formulier dat pas bij het tekenen op tafel komt, is te laat, en één weggelaten onderdeel is genoeg.** Bij effectenkrediet hoeft het kredietbedrag er niet in, wel hoe de limiet beweegt. -/
theorem art7_60_teLaat : let alles := RichtlijnConsumentenkrediet.art5_lid1_onderdelen
    ({ onderdelen := alles } : Kredietinformatie).voldoet .gewoon = true ∧ ({ onderdelen := alles, geruimeTijdVooraf := false } : Kredietinformatie).voldoet .gewoon = false ∧ ({ onderdelen := alles, voorgeschrevenWijze := false } : Kredietinformatie).voldoet .gewoon = false ∧
    ({ onderdelen := alles.erase 'g' } : Kredietinformatie).voldoet .gewoon = false ∧ ({ onderdelen := alles.erase 'j', nietVanToepassing := ['j'] } : Kredietinformatie).voldoet .gewoon = true ∧
    ({ onderdelen := ['a', 'b', 'e', 'g', 'i', 'j', 'l'], effecten := ['a', 'b'] } : Kredietinformatie).voldoet (.effecten false) = true ∧ ({ onderdelen := ['a', 'b', 'e', 'g', 'i', 'j', 'l'], effecten := ['a', 'b'] } : Kredietinformatie).voldoet (.effecten true) = false ∧
    ({ onderdelen := ['a', 'b', 'e', 'g', 'i', 'j', 'l'] } : Kredietinformatie).voldoet (.effecten false) = false ∧ ({ onderdelen := ['a', 'b', 'e', 'g', 'i', 'j', 'l'] } : Kredietinformatie).voldoet .roodStaan = false ∧
    (Informatielijst.effecten true).vereist = ['a', 'b', 'e', 'g', 'i', 'j', 'l'] ∧ (kredietpraktijk ⟨false, true⟩ true).onrechtmatig = true := by decide

/-! ## Kredietbemiddelaars (art. 7:57 lid 1 onder f en 7:72) -/

/-- Wat een tussenpersoon doet (art. 7:57 lid 1 onder f en 7:118 lid 1 onder e). -/
@[artikel "7:57" 1, artikel "7:118" 1]
structure Kredietbemiddeling where
  persoon : Partij := ⟨false, true⟩
  /-- Hij treedt niet zelf op als kredietgever. -/
  zelfKredietgever : Bool := false
  tegenVergoeding : Bool := true
  /-- 1°: overeenkomsten voorstellen of aanbieden; 2°: helpen bij de voorbereiding; 3°: namens de kredietgever sluiten. -/
  biedtAan : Bool := false
  helptVoorbereiden : Bool := false
  sluitNamens : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:57 lid 1 onder f: is hij kredietbemiddelaar? -/
@[artikel "7:57" 1]
def Kredietbemiddeling.isBemiddelaar (b : Kredietbemiddeling) : Bool := !b.zelfKredietgever && b.persoon.inBeroepOfBedrijf && b.tegenVergoeding && (b.biedtAan || b.helptVoorbereiden || b.sluitNamens)

/-- Of de bemiddelaar deed wat art. 7:72 vraagt. -/
@[artikel "7:72" 1, artikel "7:72" 2, artikel "7:72" 3]
structure Bemiddelaarsplichten where
  /-- Lid 1: de omvang van zijn volmacht staat in de stukken voor de consument. -/
  volmachtVermeld : Bool := true
  /-- Lid 1: daarin staat of hij exclusief of onafhankelijk werkt. -/
  bindingVermeld : Bool := true
  /-- Lid 2: hij maakte het bedrag van zijn vergoeding kenbaar. -/
  bedragKenbaar : Bool := true
  /-- Lid 2: het bedrag is op papier of een andere duurzame drager afgesproken, op deze dag. -/
  afgesprokenOp : Option Dag
  /-- Lid 2: gebeurde dat op de dag waarop het krediet is gesloten, dan toch eerder op die dag. -/
  dezelfdeDagEerder : Bool := false
  /-- Lid 3: hij deelde de vergoeding aan de kredietgever mee, voor het jaarlijks kostenpercentage. -/
  aanKredietgeverGemeld : Bool := true
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "4:74" voor Bemiddelaarsplichten omdat "art. 7:72 lid 2: of een bemiddelaar de consument een vergoeding mag vragen"

/-- Art. 7:72 lid 1–3: heeft hij aan al zijn plichten voldaan? Het bedrag moet "voor sluiting van de kredietovereenkomst" zijn afgesproken: op een eerdere dag, of eerder op dezelfde dag. -/
@[artikel "7:72" 1, artikel "7:72" 2, artikel "7:72" 3]
def Bemiddelaarsplichten.voldaan (p : Bemiddelaarsplichten) (kredietGesloten : Dag) : Bool := p.volmachtVermeld && p.bindingVermeld && p.bedragKenbaar && p.afgesprokenOp.any (fun d => decide (d < kredietGesloten) || (d == kredietGesloten && p.dezelfdeDagEerder)) && p.aanKredietgeverGemeld

/-- Art. 7:72 lid 4: wat de consument de bemiddelaar schuldig is. -/
@[artikel "7:72" 4]
def Bemiddelaarsplichten.verschuldigd (p : Bemiddelaarsplichten) (kredietGesloten : Dag) (vergoeding : Nat) : Nat := if p.voldaan kredietGesloten then vergoeding else 0

/-- **Wie bemiddelt en één ding vergeet, krijgt van de klant niets.** Achteraf een nota sturen helpt niet. -/
theorem art7_72_nota (v : Nat) : let goed : Bemiddelaarsplichten := { afgesprokenOp := some 99 }
    goed.verschuldigd 100 v = v ∧ ({ afgesprokenOp := some 100 } : Bemiddelaarsplichten).verschuldigd 100 v = 0 ∧ ({ afgesprokenOp := none } : Bemiddelaarsplichten).verschuldigd 100 v = 0 ∧ { goed with volmachtVermeld := false }.verschuldigd 100 v = 0 ∧ { goed with bindingVermeld := false }.verschuldigd 100 v = 0 ∧
    { goed with bedragKenbaar := false }.verschuldigd 100 v = 0 ∧ { goed with aanKredietgeverGemeld := false }.verschuldigd 100 v = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **'s Ochtends de vergoeding afspreken en 's middags de lening tekenen is op tijd; andersom niet.** Een afspraak van een dag later is nooit op tijd. -/
theorem art7_72_lid2_zelfdeDag (d : Dag) (v : Nat) (e : Bool) : ({ afgesprokenOp := some d, dezelfdeDagEerder := true } : Bemiddelaarsplichten).verschuldigd d v = v ∧ ({ afgesprokenOp := some d } : Bemiddelaarsplichten).verschuldigd d v = 0 ∧
    ({ afgesprokenOp := some (d + 1), dezelfdeDagEerder := e } : Bemiddelaarsplichten).verschuldigd d v = 0 := by
  have h1 : ¬ d + 1 < d := Nat.not_lt.2 (Nat.le_succ d)
  simp [Bemiddelaarsplichten.verschuldigd, Bemiddelaarsplichten.voldaan, h1]

/-- **Een vergelijkingssite met commissie is kredietbemiddelaar, een behulpzame buurman niet.** -/
theorem art7_57_f_buurman : ({ biedtAan := true } : Kredietbemiddeling).isBemiddelaar = true ∧ ({ helptVoorbereiden := true } : Kredietbemiddeling).isBemiddelaar = true ∧ ({ sluitNamens := true } : Kredietbemiddeling).isBemiddelaar = true ∧ ({} : Kredietbemiddeling).isBemiddelaar = false ∧
    ({ helptVoorbereiden := true, persoon := ⟨true, false⟩ } : Kredietbemiddeling).isBemiddelaar = false ∧ ({ biedtAan := true, tegenVergoeding := false } : Kredietbemiddeling).isBemiddelaar = false ∧ ({ biedtAan := true, zelfKredietgever := true } : Kredietbemiddeling).isBemiddelaar = false := by decide

/-! ## Dwingend recht (art. 7:73) -/

/-- Art. 7:73 lid 1: het gevolg van een beding dat ten nadele van de consument afwijkt van een bepaling die voor zijn krediet geldt. -/
@[artikel "7:73" 1]
def Krediet.beding (k : Krediet) (artikel : String) (lid : Nat := 1) (tenNadele : Bool := true) : Geldigheid := if k.regime.geldt artikel lid then halfdwingend tenNadele false else .geldig

/-- Art. 7:73 lid 2: welk regime geldt als het krediet in een andere overeenkomst is verstopt? Dat van wat het werkelijk is. -/
@[artikel "7:73" 2]
def art7_73_lid2_regime (werkelijk vermomming : Krediet) (alleenDoorVorm : Bool) : Kredietregime := if alleenDoorVorm then werkelijk.regime else vermomming.regime

/-- De rechtskeuze (art. 7:73 lid 3). -/
@[artikel "7:73" 3]
inductive Kredietrecht where
  /-- Het recht van een lidstaat van de Unie. -/ | lidstaat
  | derdeLand
  deriving DecidableEq, Repr

/-- Art. 7:73 lid 3: houdt de consument de bescherming van de richtlijn? Altijd bij een nauwe band met een lidstaat, welk recht ook is gekozen. -/
@[artikel "7:73" 3]
def Kredietrecht.richtlijnbescherming (r : Kredietrecht) (nauweBandMetLidstaat : Bool) : Bool := r == .lidstaat || nauweBandMetLidstaat

/-- **"U ziet af van de bedenktijd" is vernietigbaar, ook als het contract een andere naam heeft of het recht van een ver land kiest.** Bij rood staan op verzoek geldt art. 7:66 niet en is er dus niets om van af te wijken. -/
theorem art7_73_afstand (g : Dag) : let lening : Krediet := { gesloten := g }; let energie : Krediet := { gesloten := g, doorlopendeLevering := true }
    lening.beding "66" = .vernietigbaar ∧ lening.beding "66" 1 false = .geldig ∧ art7_73_lid2_regime lening energie true = .volledig ∧ art7_73_lid2_regime lening energie false = .geen ∧ energie.beding "66" = .geldig ∧
    ({ gesloten := g, vorm := .debetstand true } : Krediet).beding "66" = .geldig ∧ ({ gesloten := g, vorm := .debetstand true } : Krediet).beding "67" = .vernietigbaar ∧ Kredietrecht.derdeLand.richtlijnbescherming true = true ∧ Kredietrecht.derdeLand.richtlijnbescherming false = false ∧
    Kredietrecht.lidstaat.richtlijnbescherming false = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
