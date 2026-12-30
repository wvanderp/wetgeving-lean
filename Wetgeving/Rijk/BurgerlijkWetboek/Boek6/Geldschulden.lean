import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 6: verbintenissen tot betaling van een geldsom (art. 6:111–6:126)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De wettelijke rente zelf (art. 6:119, 6:119a lid 1, 2, 5 en 6 en 6:120 lid 1) en het koersverlies (art. 6:125) staan in `WettelijkeRente.lean`. Hier staan het bedrag, het moment, de plaats en de munt van de betaling, en de rente bij handels- en
overheidscontracten. Een koers telt in tienduizendsten: 11000 is 1,10. Bedragen in centen, naar beneden afgerond.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Hoeveel en waarmee (art. 6:111, 6:112 en 6:114) -/

/-- Art. 6:111: een geldschuld wordt naar haar nominale bedrag voldaan, tenzij uit wet, gewoonte of rechtshandeling iets anders volgt, zoals een indexering. -/
@[artikel "6:111"]
def art6_111_bedrag (nominaal : Nat) (andersBepaald : Option Nat := none) : Nat := andersBepaald.getD nominaal

/-- Hoe iemand een geldschuld betaalt (art. 6:112 en 6:114). -/
@[artikel "6:112", artikel "6:114" 1, artikel "6:114" 2]
inductive Geldbetaling where
  /-- Met munten of biljetten. `gangbaar`: op het tijdstip van betaling gangbaar in het land van dat geld. -/
  | contant (op : Dag) (gangbaar : Bool)
  /-- Door bijschrijving. `rekeningInLand`: een rekening op naam van de schuldeiser, voor girale betaling, in een land waar moet of mag worden betaald. `uitgesloten`: de schuldeiser heeft betaling op die rekening geldig uitgesloten. -/
  | giraal (afgeschreven : Dag) (bijgeschreven : Option Dag) (rekeningInLand uitgesloten : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:112 en 6:114: de dag waarop de betaling is geschied; `none` als zij niet bevrijdt. Een overboeking telt pas als de rekening van de schuldeiser is gecrediteerd. -/
@[artikel "6:112", artikel "6:114" 1, artikel "6:114" 2]
def Geldbetaling.betaaldOp : Geldbetaling → Option Dag
  | .contant op g => if g then some op else none
  | .giraal _ bij r u => if r && !u then bij else none

/-- **Op de laatste dag overmaken is te laat als het geld een dag later binnenkomt.** De schuldenaar is dan een dag in verzuim geweest; contant betalen op de laatste dag is wel op tijd. -/
theorem art6_114_teLaatBijgeschreven (u : Dag) : let t (b : Geldbetaling) : Tekortkoming := { opeisbaar := u, oorzaak := { schuld := true }, gronden := [.termijn u], nagekomen := b.betaaldOp }
    (t (.giraal u (some (u + 2)) true false)).inVerzuim (u + 1) = true ∧ (t (.contant u true)).inVerzuim (u + 1) = false := by
  constructor
  · simp [Geldbetaling.betaaldOp, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.isOnmogelijk, Tekortkoming.openstaand, Tekortkoming.begin_, Verzuimgrond.vanaf, Oorzaak.toerekenbaar]
  · have h : ¬ u + 1 < u := Nat.not_lt.2 (Nat.le_succ u)
    simp [Geldbetaling.betaaldOp, Tekortkoming.inVerzuim, Tekortkoming.verzuimLoopt, Tekortkoming.openstaand, h]

/-- **Oude biljetten betalen niet, en een rekening die de schuldeiser heeft uitgesloten ook niet.** -/
theorem art6_112_en_114_nietBevrijdend (d : Dag) (b : Option Dag) (r : Bool) : (Geldbetaling.contant d false).betaaldOp = none ∧ (Geldbetaling.giraal d b r true).betaaldOp = none := by
  cases r <;> simp [Geldbetaling.betaaldOp]

/-! ## Waar (art. 6:115–6:118) -/

/-- Een plaats in een land. -/
structure Betaalplek where
  land : String
  naam : String
  deriving DecidableEq, Repr

/-- Waar de schuldeiser zit, voor art. 6:115–6:118. -/
@[artikel "6:116" 1, artikel "6:116" 2, artikel "6:118"]
structure Geldschuldplaats where
  /-- De woonplaats toen de verbintenis ontstond, en die bij de betaling. -/
  woonplaatsBijOntstaan : Betaalplek
  woonplaatsNu : Betaalplek
  /-- Art. 6:118: ontstond de verbintenis bij het bedrijf of beroep van de schuldeiser, dan telt de vestiging waar dat wordt uitgeoefend: bij het ontstaan en nu. -/
  vestiging : Option (Betaalplek × Betaalplek) := none
  /-- Art. 6:116 lid 2: een plaats die de schuldeiser aanwees. -/
  aangewezen : Option Betaalplek := none
  /-- Art. 6:115: een andere plaats volgens wet, gewoonte of rechtshandeling. -/
  andersBepaald : Option Betaalplek := none
  deriving DecidableEq, Repr

/-- Art. 6:118: de woonplaats bij het ontstaan. -/
@[artikel "6:118"]
def Geldschuldplaats.toen (b : Geldschuldplaats) : Betaalplek := b.vestiging.elim b.woonplaatsBijOntstaan (·.1)

/-- Art. 6:118: de woonplaats bij de betaling. -/
@[artikel "6:118"]
def Geldschuldplaats.nu (b : Geldschuldplaats) : Betaalplek := b.vestiging.elim b.woonplaatsNu (·.2)

/-- Art. 6:116 lid 2: in welke landen de schuldeiser een andere plaats mag aanwijzen. -/
@[artikel "6:116" 2]
def Geldschuldplaats.magAanwijzen (b : Geldschuldplaats) (p : Betaalplek) : Bool := p.land == b.nu.land || p.land == b.toen.land

/-- Art. 6:115 en 6:116: de plaats van betaling. -/
@[artikel "6:115", artikel "6:116" 1, artikel "6:116" 2]
def Geldschuldplaats.plaats (b : Geldschuldplaats) : Betaalplek := b.andersBepaald.getD ((b.aangewezen.filter b.magAanwijzen).getD b.nu)

/-- Art. 6:117: de schuldenaar mag opschorten als hij door de andere plaats aanmerkelijk zwaarder af is, tot de schuldeiser een plaats zonder dat bezwaar aanwijst. Alleen bij een plaats die uit art. 6:116 volgt. -/
@[artikel "6:117"]
def Geldschuldplaats.magOpschorten (b : Geldschuldplaats) (aanmerkelijkBezwaarlijker : Bool) : Bool := b.andersBepaald.isNone && b.plaats != b.toen && aanmerkelijkBezwaarlijker

/-- **Verhuist de schuldeiser naar Brazilië, dan mag de schuldenaar wachten tot hij een plaats in Nederland aanwijst.** Een rekeningplaats in een derde land kan hij hem niet opdringen. -/
theorem art6_117_verhuisd : let b : Geldschuldplaats := { woonplaatsBijOntstaan := ⟨"NL", "Spijkenisse"⟩, woonplaatsNu := ⟨"BR", "Recife"⟩ }
    b.plaats = ⟨"BR", "Recife"⟩ ∧ b.magOpschorten true = true ∧ ({ b with aangewezen := some ⟨"NL", "Spijkenisse"⟩ } : Geldschuldplaats).magOpschorten true = false ∧
    ({ b with aangewezen := some ⟨"PA", "Colón"⟩ } : Geldschuldplaats).plaats = ⟨"BR", "Recife"⟩ := by decide

/-- **Een ondernemer die privé verhuist, verandert niets aan de plaats van betaling.** -/
theorem art6_118_ondernemer (b : Geldschuldplaats) (v : Betaalplek) (w : Bool) (h : b.vestiging = some (v, v)) (ha : b.aangewezen = none) : b.magOpschorten w = false := by
  cases hb : b.andersBepaald <;> simp [Geldschuldplaats.magOpschorten, Geldschuldplaats.plaats, Geldschuldplaats.nu, Geldschuldplaats.toen, h, ha, hb]

/-! ## Handelsrente en overheidsrente (art. 6:119a, 6:119b en 6:120 lid 2) -/

/-- Een meest recente basisherfinancieringstransactie van de Europese Centrale Bank: de dag en de rente in honderdsten van een procent (art. 6:120 lid 2). -/
@[artikel "6:120" 2]
structure Herfinanciering where
  op : Dag
  rente : Nat
  deriving DecidableEq, Repr

/-- De eerste kalenderdag van het halfjaar waarin een dag valt. -/
@[artikel "6:120" 2]
def beginHalfjaar (d : Dag) : Dag := let x := Kalender.datumVan d; Datum.nr ⟨x.jaar, if x.maand ≤ 6 then 1 else 7, 1⟩

/-- Art. 6:120 lid 2: de wettelijke handelsrente op een dag: de herfinancieringsrente van de laatste transactie vóór het halfjaar, plus acht procentpunten. De transacties staan op volgorde, de oudste vooraan. -/
@[artikel "6:120" 2]
def art6_120_lid2_voet (transacties : List Herfinanciering) (op : Dag) : Nat := (transacties.filter (·.op < beginHalfjaar op)).getLast?.elim 0 fun t => t.rente + 800

/-- **Een renteverlaging in maart werkt pas op 1 juli door**, anders dan bij de gewone wettelijke rente, die meteen verandert (lid 1). Verzonnen rentes: 4% en daarna 3%. -/
theorem art6_120_lid2_halfjaar : let t : List Herfinanciering := [⟨Datum.nr ⟨2025, 12, 30⟩, 400⟩, ⟨Datum.nr ⟨2026, 3, 11⟩, 300⟩]
    art6_120_lid2_voet t (Datum.nr ⟨2026, 6, 30⟩) = 1200 ∧ art6_120_lid2_voet t (Datum.nr ⟨2026, 7, 1⟩) = 1100 ∧
    art6_120_voet [⟨0, 400⟩, ⟨Datum.nr ⟨2026, 3, 11⟩, 300⟩] (Datum.nr ⟨2026, 3, 11⟩) = 300 := by decide +kernel

/-- Of de schuldenaar een overheidsinstantie is (art. 6:119b lid 1). -/
@[artikel "6:119b" 1]
inductive Overheidsinstantie where
  | staat | provincie | gemeente | waterschap
  /-- Een publiekrechtelijke instelling volgens art. 2 lid 2 van Richtlijn 2011/7/EU. -/
  | publiekrechtelijkeInstelling
  /-- Een samenwerkingsverband van overheden of publiekrechtelijke instellingen. -/
  | samenwerkingsverband
  deriving DecidableEq, Repr

/-- Welke regeling de vertraging in een handelsovereenkomst regeert. -/
@[artikel "6:119a" 1, artikel "6:119b" 1]
inductive Handelsregime where
  | bedrijf (schuldenaar schuldeiser : Grootte)
  | overheid (wie : Overheidsinstantie)
  deriving DecidableEq, Repr

/-- Art. 6:119a lid 5 en 6 en 6:119b lid 5: de langste betaaltermijn in dagen; `none`: geen vast maximum. `uitdrukkelijkLanger`: de overeenkomst noemt uitdrukkelijk een langere termijn. `gerechtvaardigd`: bij bedrijven dat hij niet kennelijk onbillijk
is, bij een overheid dat de bijzondere aard of eigenschappen van de overeenkomst hem objectief rechtvaardigen. -/
@[artikel "6:119a" 5, artikel "6:119a" 6, artikel "6:119b" 5]
def Handelsregime.langsteTermijn (h : Handelsregime) (uitdrukkelijkLanger gerechtvaardigd : Bool) : Option Nat := match h with
  | .bedrijf a b => art6_119a_langsteTermijn a b (uitdrukkelijkLanger && gerechtvaardigd)
  | .overheid _ => some (if uitdrukkelijkLanger && gerechtvaardigd then 60 else 30)

/-- **Een gemeente betaalt binnen dertig dagen en nooit later dan na zestig**, terwijl een klein bedrijf met een ander bedrijf nog langer kan afspreken. -/
theorem art6_119b_gemeente (u g : Bool) (o : Overheidsinstantie) : ((Handelsregime.overheid o).langsteTermijn u g).any (· ≤ 60) = true ∧ (Handelsregime.overheid o).langsteTermijn true false = some 30 ∧
    (Handelsregime.bedrijf .klein .klein).langsteTermijn true true = none := by cases u <;> cases g <;> simp [Handelsregime.langsteTermijn, art6_119a_langsteTermijn]

/-- Art. 6:119a lid 4 en 6:119b lid 4: de langste termijn om een prestatie te keuren, in dagen na ontvangst. `none`: geen vast maximum, omdat partijen uitdrukkelijk een langere termijn kozen (bij een overheid ook in de aanbestedingsstukken) die niet
kennelijk onbillijk is. -/
@[artikel "6:119a" 4, artikel "6:119b" 4]
def Handelsregime.langsteKeuring (h : Handelsregime) (uitdrukkelijk kennelijkOnbillijk inAanbestedingsstukken : Bool) : Option Nat :=
  let magLanger := uitdrukkelijk && !kennelijkOnbillijk && match h with | .bedrijf _ _ => true | .overheid _ => inAanbestedingsstukken
  if magLanger then none else some 30

/-- Art. 6:119a lid 2 onder c en lid 4: de dag die als keuring telt. Spreekt de schuldenaar zich niet uit, dan is dat het einde van de termijn, en die is niet langer dan toegestaan. -/
@[artikel "6:119a" 2, artikel "6:119a" 4, artikel "6:119b" 2, artikel "6:119b" 4]
def keuringsdag (prestatie : Dag) (bedongen : Nat) (hoogstens : Option Nat) (uitgesproken : Option Dag) : Dag :=
  let einde := prestatie + hoogstens.elim bedongen (min bedongen)
  uitgesproken.elim einde (min einde)

/-- **Eindeloos keuren stelt de rente niet uit.** Een gemeente die negentig dagen keuring bedingt zonder dat in de aanbestedingsstukken te zetten, betaalt vanaf dezelfde dag rente als bij dertig dagen: de 61e dag na de levering. -/
theorem art6_119b_eindeloosKeuren (p f : Dag) (o : Overheidsinstantie) (hf : f < p) :
    art6_119a_renteVanaf none (some f) p (some (keuringsdag p 90 ((Handelsregime.overheid o).langsteKeuring true false false) none)) = p + 61 := by
  have h : f < p + 30 := Nat.lt_of_lt_of_le hf (Nat.le_add_right _ _)
  simp [Handelsregime.langsteKeuring, keuringsdag, art6_119a_renteVanaf, h, Nat.add_assoc]

/-- De feiten waarvan de handelsrente afhangt (art. 6:119a en 6:119b). -/
@[artikel "6:119a" 7, artikel "6:119a" 8, artikel "6:119a" 9, artikel "6:119b" 6, artikel "6:119b" 7, artikel "6:119b" 8]
structure Handelsvertraging where
  regime : Handelsregime
  hoofdsom : Nat
  /-- De eerste dag met rente, uit `art6_119a_renteVanaf`. -/
  vanaf : Dag
  voldaanOp : Dag
  /-- Een overeengekomen andere rentevoet. -/
  bedongen : Option Nat := none
  schuldeiserZelfInVerzuim : Bool := false
  toerekenbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:119a lid 9 en 6:119b lid 8: de rentevoet die geldt. Tussen bedrijven is een "andere" afgesproken rente gelijkgesteld, dus ook een lagere; bij een overheid alleen een "hogere". -/
@[artikel "6:119a" 9, artikel "6:119b" 8]
def Handelsvertraging.voet (v : Handelsvertraging) (wettelijk : Dag → Nat) (d : Dag) : Nat := match v.regime with
  | .bedrijf _ _ => v.bedongen.getD (wettelijk d)
  | .overheid _ => v.bedongen.elim (wettelijk d) (max (wettelijk d))

/-- Art. 6:119a en 6:119b: de verschuldigde rente, tot en met de dag van voldoening, met rente op rente na elk jaar. Niet als de schuldeiser zelf in verzuim is of de vertraging niet is toe te rekenen. -/
@[artikel "6:119a" 1, artikel "6:119a" 3, artikel "6:119a" 7, artikel "6:119a" 8, artikel "6:119b" 1, artikel "6:119b" 3, artikel "6:119b" 6, artikel "6:119b" 7]
def Handelsvertraging.rente (v : Handelsvertraging) (wettelijk : Dag → Nat) : Nat :=
  if v.schuldeiserZelfInVerzuim || !v.toerekenbaar || decide (v.voldaanOp < v.vanaf) then 0 else art6_119_rente (v.voet wettelijk) v.hoofdsom v.vanaf (v.voldaanOp + 1)

/-- **Een lage rente in de kleine letters helpt een bedrijf, maar een gemeente niet.** -/
theorem art6_119b_lageRente (v : Handelsvertraging) (o : Overheidsinstantie) (a b : Grootte) (r d : Nat) (w : Dag → Nat) :
    w d ≤ ({ v with regime := .overheid o, bedongen := some r } : Handelsvertraging).voet w d ∧ ({ v with regime := .bedrijf a b, bedongen := some r } : Handelsvertraging).voet w d = r :=
  ⟨Nat.le_max_left _ _, rfl⟩

/-- **De dag van betaling telt mee.** Betaalt een bedrijf op de eerste dag van vertraging, dan is het een dag rente verschuldigd, een dag eerder niets. Bij 10% over € 3.650 is dat € 1. -/
theorem art6_119a_dagVanBetaling : let v : Handelsvertraging := { regime := .bedrijf .klein .klein, hoofdsom := 365000, vanaf := Datum.nr ⟨2026, 3, 2⟩, voldaanOp := Datum.nr ⟨2026, 3, 2⟩ }
    v.rente (fun _ => 1000) = 100 ∧ ({ v with voldaanOp := Datum.nr ⟨2026, 3, 1⟩ } : Handelsvertraging).rente (fun _ => 1000) = 0 ∧
    ({ v with schuldeiserZelfInVerzuim := true } : Handelsvertraging).rente (fun _ => 1000) = 0 ∧ ({ v with toerekenbaar := false } : Handelsvertraging).rente (fun _ => 1000) = 0 := by decide +kernel

/-! ## Vreemd geld (art. 6:121–6:124 en 6:126) -/

/-- Een schuld in ander geld dan dat van het land van betaling (art. 6:121–6:123). -/
@[artikel "6:121" 1, artikel "6:121" 2, artikel "6:122" 1, artikel "6:122" 2]
structure Valutaschuld where
  /-- De verbintenis luidt in ander geld dan dat van het land waar moet worden betaald. -/
  vreemdGeld : Bool
  /-- Art. 6:121 lid 2: uit wet, gewoonte of rechtshandeling volgt dat effectief in dat geld moet worden betaald. -/
  effectief : Bool := false
  /-- Art. 6:122: de schuldenaar kan niet in dat geld voldoen, of zegt dat. -/
  kanOfZegtNiet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:121: mag de schuldenaar in het geld van de plaats van betaling voldoen? -/
@[artikel "6:121" 1, artikel "6:121" 2]
def Valutaschuld.schuldenaarMagPlaatselijk (v : Valutaschuld) : Bool := v.vreemdGeld && !v.effectief

/-- Art. 6:122: kan de schuldeiser voldoening in het geld van de plaats van betaling vorderen? Ook bij een effectief-beding (lid 2). -/
@[artikel "6:122" 1, artikel "6:122" 2]
def Valutaschuld.schuldeiserMagPlaatselijk (v : Valutaschuld) : Bool := v.vreemdGeld && v.kanOfZegtNiet

/-- Art. 6:123: in Nederland kan de schuldeiser naar keuze veroordeling in vreemd of in Nederlands geld vorderen en bij executie van een titel in vreemd geld Nederlands geld opeisen, ook bij een effectief-beding. `inNederland`: de vordering of de
executie loopt hier. Bij een executie is er geen keuze meer voor het vreemde geld. -/
@[artikel "6:123" 1, artikel "6:123" 2, artikel "6:123" 3]
def Valutaschuld.eisInNederlandsGeld (v : Valutaschuld) (inNederland : Bool) : Bool := v.vreemdGeld && inNederland

/-- **"Betaling in dollars" bindt de schuldenaar, maar de schuldeiser niet als hij in Nederland gaat procederen.** -/
theorem art6_121_tot_123_effectief (k : Bool) : let v : Valutaschuld := { vreemdGeld := true, effectief := true, kanOfZegtNiet := k }
    v.schuldenaarMagPlaatselijk = false ∧ v.schuldeiserMagPlaatselijk = k ∧ v.eisInNederlandsGeld true = true ∧ ({ v with effectief := false } : Valutaschuld).schuldenaarMagPlaatselijk = true := by cases k <;> decide

/-- Art. 6:126: de koers waartegen de schuldeiser zich onverwijld het geld kan verschaffen, per dag, tenzij wet, gewoonte of de verbintenis een andere aanwijst. -/
@[artikel "6:126"]
structure Koersbron where
  verschaffing : Dag → Nat
  anders : Option (Dag → Nat) := none

@[artikel "6:126"]
def Koersbron.koers (k : Koersbron) (d : Dag) : Nat := (k.anders.getD k.verschaffing) d

/-- Art. 6:124: de omrekening naar de koers van de dag waarop de betaling plaatsvindt, bij art. 6:121–6:123 en bij omzetting in schadevergoeding (art. 6:87). -/
@[artikel "6:124"]
def Koersbron.omgerekend (k : Koersbron) (bedrag : Nat) (betaaldag : Dag) : Nat := bedrag * k.koers betaaldag / 10000

/-- **Koersverlies tijdens het verzuim zit niet in de omrekening, maar kan de schuldeiser apart vragen** (art. 6:125). Zakt de koers tussen de vervaldag en de betaling van 1,00 naar 0,90, dan krijgt hij voor $ 1.000 eerst € 900, en het verschil als
schade. Is alles Nederlands, dan bestaat dat recht niet. -/
theorem art6_124_en_125_koersdaling (v : Dag) : let k : Koersbron := { verschaffing := fun d => if d ≤ v then 10000 else 9000 }
    k.omgerekend 100000 v = 100000 ∧ k.omgerekend 100000 (v + 1) = 90000 ∧ art6_125_koersverlies true ⟨false, true, true⟩ = true ∧ art6_125_koersverlies true ⟨true, true, true⟩ = false := by
  have h : ¬ v + 1 ≤ v := Nat.not_succ_le_self v
  simp [Koersbron.omgerekend, Koersbron.koers, h, art6_125_koersverlies]

/-- **Geldontwaarding is voor rekening van de schuldeiser**: de som blijft de nominale, ook als zij in ander geld wordt omgerekend. Alleen een afwijking zoals een indexering verandert haar. -/
theorem art6_111_nominaal (n : Nat) (k : Koersbron) (d : Dag) : k.omgerekend (art6_111_bedrag n) d = k.omgerekend n d ∧ art6_111_bedrag 100000 (some 105000) = 105000 := ⟨rfl, rfl⟩

/-- **Een half jaar begint op 1 januari of 1 juli, en een rentebesluit van die dag zelf telt pas het volgende half jaar** (art. 6:120 lid 2: "voor de eerste kalenderdag"). -/
theorem art6_120_lid2_grenzen : beginHalfjaar (Datum.nr ⟨2026, 6, 30⟩) = Datum.nr ⟨2026, 1, 1⟩ ∧ beginHalfjaar (Datum.nr ⟨2026, 7, 1⟩) = Datum.nr ⟨2026, 7, 1⟩ ∧ beginHalfjaar (Datum.nr ⟨2026, 12, 31⟩) = Datum.nr ⟨2026, 7, 1⟩ ∧
    art6_120_lid2_voet [⟨Datum.nr ⟨2026, 1, 1⟩, 400⟩, ⟨Datum.nr ⟨2026, 7, 1⟩, 300⟩] (Datum.nr ⟨2026, 7, 1⟩) = 1200 ∧ art6_120_lid2_voet [] 5 = 0 := by decide +kernel

/-- **Een langere termijn moet uitdrukkelijk zijn afgesproken én redelijk zijn**, voor betalen en voor keuren. -/
theorem art6_119a_beideEisen : (Handelsregime.bedrijf .klein .klein).langsteTermijn true false = some 60 ∧ (Handelsregime.bedrijf .klein .klein).langsteTermijn false true = some 60 ∧ (Handelsregime.bedrijf .klein .klein).langsteKeuring true true false = some 30 ∧
    (Handelsregime.bedrijf .klein .klein).langsteKeuring true false false = none ∧ (Handelsregime.overheid .gemeente).langsteKeuring true false false = some 30 := by decide

/-- **De keuze voor Nederlands geld geldt alleen bij een vordering in vreemd geld én een procedure of executie in Nederland.** -/
theorem art6_123_alleenHier : ({ vreemdGeld := true } : Valutaschuld).eisInNederlandsGeld false = false ∧ ({ vreemdGeld := false } : Valutaschuld).eisInNederlandsGeld true = false := by decide

end Wetgeving.BurgerlijkWetboek
