import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Handelingsbekwaamheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ToetsingVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAfwijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Bewaarneming
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Bewijs

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 1: de arbeidsovereenkomst, algemene bepalingen (art. 7:610–7:614)

Bron: BWBR0005290, toestand 1 januari 2027.
<https://wetten.overheid.nl/BWBR0005290/2027-01-01>

Art. 7:610 lid 1 staat in `Overeenkomsten.lean`, art. 7:612 lid 1, eerste zin, in `Boek3/Handelingsbekwaamheid.lean`. Art. 7:613a tot en met 7:613c en 7:615 zijn vervallen.

**Lezingen.**
1. *Maand (7:610a en 7:610b).* Een maand loopt van een dag tot dezelfde dag in de volgende maand, zodat de drie maanden op elke dag kunnen beginnen. Bestaat de begindag drie maanden eerder niet (31 juli, 31 december en, naar de lengte van februari, 29 tot en met 31 mei), dan heeft die maand bij 7:610b geen eigen berekening; een maand die op de laatste dag van februari begint, kan juist bij meer dan één begindag horen. Andere lezing: alleen kalendermaanden.
2. *Wekelijks (7:610a).* In elke volle week van zeven dagen, geteld vanaf de eerste dag van de drie maanden. De laatste dagen die geen hele week vormen, tellen niet. Andere lezing: in elke kalenderweek.
3. *Twintig uren per maand (7:610a).* In elk van de drie maanden. Andere lezing: gemiddeld.
4. *Vermoed (7:610a en 7:610b).* De wederpartij moet het tegendeel bewijzen; twijfel is niet genoeg. Andere lezing: twijfel zaaien is genoeg.
5. *Omvang (7:610b).* De drie voorafgaande maanden vallen helemaal binnen de arbeidsovereenkomst. Alle verrichte arbeid telt, ook overwerk. Alleen een andere bewezen omvang weerlegt het vermoeden; dat de drie maanden ongewoon druk waren, is op zichzelf niet genoeg. Andere lezing: dan vervalt het vermoeden, en moet de werknemer de omvang bewijzen.
6. *Verplicht scholing te verstrekken (7:611a lid 2).* De plicht van lid 1 zelf telt niet als zo'n verplichting; anders zou lid 2 voor alle scholing van lid 1 gelden. Een individuele afspraak noemt lid 2 niet. Andere lezing: elke scholing die volgens lid 1 nodig is voor de functie, is door nationaal recht verplicht.
7. *Scholing als bedoeld in lid 2 (7:611a lid 4).* Geldt lid 2 niet, ook door lid 3, dan is het beding niet volgens lid 4 nietig. Andere lezing: lid 4 geldt ook voor de huishoudelijke hulp, want lid 3 noemt alleen lid 2.
8. *Vier weken (7:612 lid 2).* Achtentwintig dagen achtereen in dienst, vanaf de eerste werkdag; dat de jongere niet elke dag werkt, doet er niet toe. Na afloop van de laatste dag is de toestemming er, zonder terugwerking voor wat de jongere eerder deed. Andere lezing: alleen gewerkte dagen tellen; en de toestemming geldt vanaf het aangaan, zodat een eerdere opzegging alsnog bevoegd was.
9. *Zestien jaar (7:612).* Voor het aangaan telt de leeftijd op die dag. Voor latere handelingen en voor een geding telt de leeftijd op dat moment. Andere lezing: wie met vijftien begon, blijft voor die overeenkomst onder lid 3 en 4 vallen.
10. *Beroep op het beding (7:614).* Het eerste beroep. Andere lezing: elk nieuw beroep laat een nieuwe termijn beginnen.
11. *Ten behoeve van een ander (7:610a).* Degene voor wie het werk wordt gedaan. Wie via een bureau werkt, werkt ten behoeve van de inlener. Andere lezing: ook ten behoeve van het bureau, dat dan als betaler wel onder het vermoeden valt.
12. *Verhaald op (7:611a lid 4).* Elk verhaal van de kosten op de werknemer, uit welk geld hij ook betaalt. Andere lezing: alleen verhaal op en verrekening met "geldelijke inkomsten uit hoofde van de dienstbetrekking".
13. *Toegekende rechten (7:611a lid 5).* Het verbod beschermt wie een beroep op lid 2 of 4 doet, ook als later blijkt dat dit lid voor hem niet gold. Andere lezing: alleen wie het recht werkelijk heeft.

14. *Het uurtarief (7:610aa).* Voor elke dag arbeid telt het bedrag dat op die dag geldt, ook als de afspraak ouder is: Stb. 2026, 158 heeft geen overgangsrecht. Over arbeid van vóór 31 december 2026 geeft het artikel geen vermoeden. Andere lezing: beslissend is het bedrag bij het aangaan.
15. *De ander (7:610aa).* Net als bij 7:610a telt alleen een beloning die de ander zelf geeft aan wie ten behoeve van hem werkt (lezing 11). Andere lezing: het bureau dat betaalt, is ook zo'n ander.

**Invoer.** Open normen: goed werkgever en goed werknemer, noodzakelijke scholing, "redelijkerwijs", "nagenoeg uitsluitend" en het zwaarwichtige belang.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Samenloop met een andere overeenkomst (art. 7:610 lid 2) -/

/-- Art. 7:610 lid 2: wat geldt er op één punt, als de overeenkomst ook aan de omschrijving van een andere bijzondere overeenkomst voldoet (`andereSoort`)? Beide bepalingen gelden "naast elkaar"; "in geval van strijd" blijft alleen die van titel 10 over.
`uitTitel10` en `uitAndere`: wat elk van beide zegt, `none` als zij zwijgt. `strijd`: kunnen de twee antwoorden niet samengaan? -/
@[artikel "7:610" 2]
def art7_610_lid2_bepalingen {α : Type} (c : Contract) (andereSoort : Bool) (strijd : α → α → Bool) (uitTitel10 uitAndere : Option α) : List α :=
  let titel10 := if art7_610_arbeidsovereenkomst c then uitTitel10.toList else []
  let andere := if andereSoort then uitAndere.toList else []
  titel10 ++ andere.filter fun a => !titel10.any (strijd · a)

/-- **Naast elkaar, tot het botst.** Zwijgt titel 10, dan geldt de andere bepaling; gaan beide samen, dan gelden zij allebei; botsen zij, dan alleen titel 10. Is er geen andere bijzondere overeenkomst, dan geldt ook alleen titel 10. -/
theorem art7_610_lid2_voorrang {α : Type} (c : Contract) (strijd : α → α → Bool) (a b : α) (h : art7_610_arbeidsovereenkomst c = true) :
    art7_610_lid2_bepalingen c true strijd none (some b) = [b] ∧ art7_610_lid2_bepalingen c true strijd (some a) (some b) = (if strijd a b then [a] else [a, b]) ∧
    art7_610_lid2_bepalingen c false strijd (some a) (some b) = [a] := by
  cases hs : strijd a b <;> simp [art7_610_lid2_bepalingen, h, hs]

/-- **Zonder arbeidsovereenkomst doet titel 10 niet mee**, ook niet als zij met de andere bepaling zou botsen. -/
theorem art7_610_lid2_geenArbeidsovereenkomst {α : Type} (c : Contract) (strijd : α → α → Bool) (a : Option α) (b : α) (h : art7_610_arbeidsovereenkomst c = false) :
    art7_610_lid2_bepalingen c true strijd a (some b) = [b] := by simp [art7_610_lid2_bepalingen, h]

/-- **Een bewaker in loondienst die even niet oplet, betaalt de schade niet; een zelfstandige bewaarnemer wel.** Volgens titel 9 is wie de zorg van een goed bewaarder niet neemt, aansprakelijk (art. 7:602 met 6:74). Titel 10 zegt in de hoofdregel van art. 7:661 lid 1
dat een werknemer dat tegenover de werkgever alleen is bij opzet of bewuste roekeloosheid (die regel staat in afdeling 7; haar antwoord is hier ingevuld). Zonder opzet botst dat, dus titel 10 beslist; met opzet zeggen beide titels hetzelfde. De vruchten van art. 7:604 draagt ook de werknemer af: daarover zwijgt titel 10. -/
theorem art7_610_lid2_bewaarneming (vruchten : List (Dag × Nat)) :
    let inDienst : Contract := ⟨.werk .bewaren true .onbepaald, .geld⟩; let zelfstandig : Contract := ⟨.werk .bewaren false .onbepaald, .geld⟩
    let titel9 := (bewaringVoorbeeldTekortkoming (art7_602_oorzaak false)).schadeplichtig 5
    art7_610_lid2_bepalingen inDienst (art7_600_bewaarneming inDienst {}) (· != ·) (some false) (some titel9) = [false] ∧
    art7_610_lid2_bepalingen inDienst (art7_600_bewaarneming inDienst {}) (· != ·) (some true) (some titel9) = [true, true] ∧
    art7_610_lid2_bepalingen zelfstandig (art7_600_bewaarneming zelfstandig {}) (· != ·) (some false) (some titel9) = [true] ∧
    art7_610_lid2_bepalingen inDienst (art7_600_bewaarneming inDienst {}) (· != ·) none (some (art7_604_afdracht 1 9 vruchten)) = [art7_604_afdracht 1 9 vruchten] :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- **Met een opdracht kan een arbeidsovereenkomst nooit samenlopen**: art. 7:400 lid 1 sluit haar uit. De regels over opdracht gelden dan niet via lid 2 naast titel 10; art. 7:424 lid 1 kan er wel enkele van overeenkomstige toepassing maken. -/
theorem art7_610_lid2_opdracht {α : Type} (c : Contract) (strijd : α → α → Bool) (a : Option α) (h : art7_610_arbeidsovereenkomst c = true) :
    art7_610_lid2_bepalingen c (art7_400_opdracht c) strijd none a = [] := by
  have : art7_400_opdracht c = false := by
    rcases c with ⟨_ | _ | ⟨s, d, z⟩, t⟩ <;> first | rfl | (cases s <;> simp_all [art7_400_opdracht])
  simp [art7_610_lid2_bepalingen, this]

/-- **De bestuurder van een beursvennootschap is geen werknemer, ook al klopt alles van art. 7:610** (art. 2:132 lid 3). Bij een gewone nv beslist art. 7:610 lid 1. -/
theorem art7_610_beursbestuurder (n : Notering) : let c : Contract := ⟨.werk .dienst true .onbepaald, .geld⟩
    art7_610_arbeidsovereenkomst c = true ∧ art2_132_arbeidsovereenkomst (art7_610_arbeidsovereenkomst c) n = !n.ruim := ⟨rfl, rfl⟩

/-! ## Vermoeden van een arbeidsovereenkomst (art. 7:610a) -/

/-- Arbeid die iemand op een dag verrichtte. Partijen hebben een nummer. -/
@[artikel "7:610a"]
structure Arbeidsbeurt where
  op : Dag
  minuten : Nat
  /-- "ten behoeve van een ander" -/
  tenBehoeveVan : Nat := 1
  /-- Wie de beloning geeft; `none`: er is geen beloning. -/
  beloningDoor : Option Nat := some 1
  deriving DecidableEq, Repr

/-- Hoeveel minuten er vanaf dag `van` tot (niet tot en met) dag `tot` is gewerkt. -/
@[artikel "7:610a", artikel "7:610b"]
def minutenArbeid (beurten : List Arbeidsbeurt) (van tot : Dag) : Nat := ((beurten.filter fun b => decide (van ≤ b.op) && decide (b.op < tot)).map (·.minuten)).sum

/-- "wekelijks": in elke volle week van de drie maanden vanaf `van`. -/
@[artikel "7:610a"]
def arbeidWekelijks (beurten : List Arbeidsbeurt) (van : Dag) : Bool :=
  (List.range ((maandenLater van 3 - van) / 7)).all fun w => decide (0 < minutenArbeid beurten (van + 7 * w) (van + 7 * w + 7))

/-- "gedurende ten minste twintig uren per maand": in elk van de drie maanden vanaf `van`. -/
@[artikel "7:610a"]
def arbeidTwintigUren (beurten : List Arbeidsbeurt) (van : Dag) : Bool :=
  [0, 1, 2].all fun m => decide (20 * 60 ≤ minutenArbeid beurten (maandenLater van m) (maandenLater van (m + 1)))

/-- Art. 7:610a: ontstaat tegenover `ander` het vermoeden van een arbeidsovereenkomst, over de drie opeenvolgende maanden vanaf `van`? Alleen arbeid ten behoeve van die ander telt, en alleen "tegen beloning door die ander". Wekelijks óf twintig uren per maand is genoeg. -/
@[artikel "7:610a"]
def art7_610a_vermoeden (beurten : List Arbeidsbeurt) (ander : Nat) (van : Dag) : Bool :=
  let eigen := beurten.filter fun b => b.tenBehoeveVan == ander && b.beloningDoor == some ander
  arbeidWekelijks eigen van || arbeidTwintigUren eigen van

/-- **Elke week iets is genoeg, hoe kort ook; één week overslaan niet.** De tekst noemt bij "wekelijks" geen aantal uren. Van 5 januari tot 5 april 2026 zijn er twaalf volle weken. -/
theorem art7_610a_wekelijks : let van := Datum.nr ⟨2026, 1, 5⟩; let beurt (w : Nat) : Arbeidsbeurt := { op := van + 7 * w, minuten := 1 }
    art7_610a_vermoeden ((List.range 12).map beurt) 1 van = true ∧ art7_610a_vermoeden ((List.range 11).map beurt) 1 van = false ∧
    art7_610a_vermoeden (((List.range 12).filter (· != 5)).map beurt) 1 van = false := by decide +kernel

/-- **Precies twintig uur in elke maand is genoeg, ook op één dag; een minuut minder in één maand niet**, hoeveel er ook in de andere maanden is gewerkt. Twee maanden zijn te weinig. -/
theorem art7_610a_twintigUren : let van := Datum.nr ⟨2026, 1, 5⟩
    let maanden (a b c : Nat) : List Arbeidsbeurt := [{ op := van, minuten := a }, { op := Datum.nr ⟨2026, 3, 4⟩, minuten := b }, { op := Datum.nr ⟨2026, 3, 5⟩, minuten := c }]
    art7_610a_vermoeden (maanden 1200 1200 1200) 1 van = true ∧ art7_610a_vermoeden (maanden 5000 1199 5000) 1 van = false ∧ art7_610a_vermoeden (maanden 1199 5000 5000) 1 van = false ∧ art7_610a_vermoeden (maanden 1200 1200 0) 1 van = false := by decide +kernel

/-- **Betaalt een ander dan degene voor wie je werkt, dan is er geen vermoeden**, en zonder beloning ook niet. Zo kan wie via een bureau werkt, zich tegenover de inlener hier niet op beroepen. -/
theorem art7_610a_beloningDoorAnder : let van := Datum.nr ⟨2026, 1, 5⟩
    let week (voor : Nat) (door : Option Nat) : List Arbeidsbeurt := (List.range 12).map fun w => { op := van + 7 * w, minuten := 2400, tenBehoeveVan := voor, beloningDoor := door }
    art7_610a_vermoeden (week 1 (some 1)) 1 van = true ∧ art7_610a_vermoeden (week 1 (some 2)) 1 van = false ∧ art7_610a_vermoeden (week 1 none) 1 van = false ∧
    art7_610a_vermoeden (week 1 (some 2)) 2 van = false := by decide +kernel

/-- Wat over de onderdelen van art. 7:610 lid 1 is bewezen: `some true` het onderdeel zelf, `some false` het tegendeel, `none` geen van beide. -/
@[artikel "7:610" 1, artikel "7:610a"]
structure Arbeidsbewijs where
  /-- De werkende "verbindt" zich arbeid te verrichten. Verbond hij zich nergens toe, ook niet per oproep die hij aannam, dan is dit weerlegd. -/
  verbondenTotArbeid : Option Bool := none
  inDienst : Option Bool := none
  loon : Option Bool := none
  zekereTijd : Option Bool := none
  deriving DecidableEq, Repr

/-- De overeenkomst waarvan de rechter uitgaat, als de werkende zich tot arbeid verbond. Het vermoeden vult in wat niet is bewezen; zonder vermoeden telt een onbewezen onderdeel niet mee. -/
@[artikel "7:610a"]
def Arbeidsbewijs.contract (b : Arbeidsbewijs) (vermoeden : Bool) (soort : Werksoort) : Contract :=
  ⟨.werk soort (b.inDienst.getD vermoeden) (if b.zekereTijd.getD vermoeden then .onbepaald else .geen), if b.loon.getD vermoeden then .geld else .geen⟩

/-- Art. 7:610a met 7:610 lid 1: wordt de arbeid krachtens arbeidsovereenkomst verricht? Het is een vermoeden: blijkt het tegendeel van één onderdeel, dan is er geen arbeidsovereenkomst. -/
@[artikel "7:610" 1, artikel "7:610a"]
def art7_610a_krachtensArbeidsovereenkomst (b : Arbeidsbewijs) (vermoeden : Bool) (soort : Werksoort) : Bool :=
  b.verbondenTotArbeid.getD vermoeden && art7_610_arbeidsovereenkomst (b.contract vermoeden soort)

/-- **Met het vermoeden wint de werkende, tenzij het tegendeel van een onderdeel is bewezen; zonder vermoeden moet hij elk onderdeel zelf bewijzen.** -/
theorem art7_610a_tegenbewijs (b : Arbeidsbewijs) (s : Werksoort) :
    (art7_610a_krachtensArbeidsovereenkomst b true s = false ↔ b.verbondenTotArbeid = some false ∨ b.inDienst = some false ∨ b.loon = some false ∨ b.zekereTijd = some false) ∧
    (art7_610a_krachtensArbeidsovereenkomst b false s = true ↔ b.verbondenTotArbeid = some true ∧ b.inDienst = some true ∧ b.loon = some true ∧ b.zekereTijd = some true) := by
  rcases b with ⟨_ | _ | _, _ | _ | _, _ | _ | _, _ | _ | _⟩ <;> cases s <;> decide

/-- **Twintig uren per maand, drie maanden lang, zijn genoeg om zonder verder bewijs als werknemer te gelden; een minuut te weinig niet.** Bewijst de ander dat de werkende niet in dienst was, dan is er geen arbeidsovereenkomst. -/
theorem art7_610a_uitUren : let van := Datum.nr ⟨2026, 1, 5⟩
    let beurten (laatste : Nat) : List Arbeidsbeurt := [{ op := van, minuten := 1200 }, { op := Datum.nr ⟨2026, 2, 5⟩, minuten := 1200 }, { op := Datum.nr ⟨2026, 3, 5⟩, minuten := laatste }]
    art7_610a_krachtensArbeidsovereenkomst {} (art7_610a_vermoeden (beurten 1200) 1 van) .dienst = true ∧ art7_610a_krachtensArbeidsovereenkomst {} (art7_610a_vermoeden (beurten 1199) 1 van) .dienst = false ∧
    art7_610a_krachtensArbeidsovereenkomst { inDienst := some false } (art7_610a_vermoeden (beurten 1200) 1 van) .dienst = false := by decide +kernel

open WetboekVanBurgerlijkeRechtsvordering (Procespartij art150_bewijslast art150_wintOpDitPunt) in
/-- **Het vermoeden draait de bewijslast van art. 150 Rv om.** Staat er niets vast en is alles betwist, dan verliest de werkende die zich op een arbeidsovereenkomst beroept, behalve als art. 7:610a geldt. -/
theorem art7_610a_bewijslast (vermoeden : Bool) (s : Werksoort) :
    art7_610a_krachtensArbeidsovereenkomst {} vermoeden s = art150_wintOpDitPunt { inGeding := true, voldoendeBetwist := true } (art150_bewijslast .eiser (if vermoeden then some .gedaagde else none)) .eiser := by
  cases vermoeden <;> cases s <;> decide

/-! ## Vermoeden bij een laag uurtarief (art. 7:610aa) -/

/-- Een bedrag van art. 7:610aa: in euro's en centen vóór het afronden, en de dagen waarop het geldt (`tot`: niet tot en met). -/
@[artikel "7:610aa" 1, artikel "7:610aa" 2]
structure Uurtariefgrens where
  van : Dag
  tot : Dag
  onafgerond : Nat
  deriving DecidableEq, Repr

/-- Art. 7:610aa lid 2: het bedrag van lid 1 in hele euro's: "naar boven afgerond op gehele euro's". -/
@[artikel "7:610aa" 2]
def naarHeleEuros (centen : Nat) : Nat := (centen + 99) / 100

/-- Art. 7:610aa lid 1: de bekende bedragen, uit de ministeriële regeling van 8 december 2026 (Stcrt. 2026, 44362, art. II en de toelichting): € 37,79, afgerond € 38, op 31 december 2026, de eerste dag van het artikel (Stb. 2026, 207), en € 38,54, afgerond € 39, vanaf 1 januari 2027. Op 1 juli 2027 volgt een nieuw bedrag (art. 14 lid 2
Wet minimumloon en minimumvakantiebijslag). De € 36 uit de wet zelf heeft nooit gegolden (Stb. 2026, 158, art. III lid 2). -/
@[artikel "7:610aa" 1, artikel "7:610aa" 2]
def uurtariefgrenzen : List Uurtariefgrens :=
  [⟨Datum.nr ⟨2026, 12, 31⟩, Datum.nr ⟨2027, 1, 1⟩, 3779⟩, ⟨Datum.nr ⟨2027, 1, 1⟩, Datum.nr ⟨2027, 7, 1⟩, 3854⟩]

/-- Art. 7:610aa lid 1: het hoogste uurtarief in hele euro's waarbij op dag `op` het vermoeden geldt. `none`: het artikel gold nog niet, of het bedrag is nog niet bekend. -/
@[artikel "7:610aa" 1, artikel "7:610aa" 2]
def art7_610aa_grens (grenzen : List Uurtariefgrens) (op : Dag) : Option Nat := (grenzen.find? fun g => decide (g.van ≤ op) && decide (op < g.tot)).map (naarHeleEuros ·.onafgerond)

/-- Art. 7:610aa lid 2: het bedrag na een aantal herzieningen, in hele euro's. Elke herziening is een factor in tienduizendsten, zoals 10200 voor 2% erbij; hoe hoog zij is, volgt uit de ontwikkeling van de contractlonen (art. 14 lid 1 en 2 Wet minimumloon en minimumvakantiebijslag). "Bij de wijziging wordt uitgegaan van het niet-afgeronde
bedrag": afgerond wordt pas aan het eind. -/
@[artikel "7:610aa" 2]
def art7_610aa_herzien (onafgerond : Nat) (factoren : List Nat) : Nat := let deler := 100 * 10000 ^ factoren.length; (onafgerond * factoren.foldl (· * ·) 1 + (deler - 1)) / deler

vereist WetMinimumloonEnMinimumvakantiebijslag art "14" lid 1 voor art7_610aa_herzien omdat "art. 7:610aa lid 2: de herziening op 1 januari"
vereist WetMinimumloonEnMinimumvakantiebijslag art "14" lid 2 voor art7_610aa_herzien omdat "art. 7:610aa lid 2: de herziening op 1 juli"

/-- **Alleen op oudejaarsdag 2026 was de grens € 38; sinds nieuwjaarsdag is zij € 39**, tot en met 30 juni 2027. Daarvoor was er geen vermoeden, en wat er daarna geldt, is nog niet bekend. -/
theorem art7_610aa_bedragen : let g := art7_610aa_grens uurtariefgrenzen
    g (Datum.nr ⟨2026, 12, 30⟩) = none ∧ g (Datum.nr ⟨2026, 12, 31⟩) = some 38 ∧ g (Datum.nr ⟨2027, 1, 1⟩) = some 39 ∧ g (Datum.nr ⟨2027, 6, 30⟩) = some 39 ∧ g (Datum.nr ⟨2027, 7, 1⟩) = none := by decide +kernel

/-- **Afronden telt niet door.** Komt er twee keer 1% bij € 38,54, dan is het eerst € 38,93 en dus nog € 39, en pas daarna € 39,31 en dus € 40. Wie van de afgeronde € 39 uitgaat, zit er een half jaar te vroeg op. Een heel bedrag wordt niet verhoogd. -/
theorem art7_610aa_lid2_afronden : art7_610aa_herzien 3854 [] = 39 ∧ art7_610aa_herzien 3779 [] = 38 ∧ art7_610aa_herzien 3854 [10100] = 39 ∧ art7_610aa_herzien 3854 [10100, 10100] = 40 ∧ art7_610aa_herzien 3900 [10100] = 40 ∧ art7_610aa_herzien 3900 [] = 39 ∧
    (uurtariefgrenzen.all fun g => naarHeleEuros g.onafgerond == art7_610aa_herzien g.onafgerond []) = true := by decide

/-- **Dalen de geraamde lonen, dan kan dit bedrag omlaag, anders dan het minimumloon**: art. 7:610aa lid 2 noemt alleen lid 1 en 2 van art. 14 Wet minimumloon en minimumvakantiebijslag, niet lid 4, dat een verlaging van het minimumloon uitsluit. -/
theorem art7_610aa_lid2_kanDalen : art7_610aa_herzien 3854 [9800] = 38 ∧ art7_610aa_herzien 3854 [9800] < art7_610aa_herzien 3854 [] := by decide

/-- Arbeid met een uurtarief (art. 7:610aa). -/
@[artikel "7:610aa" 1, artikel "7:610aa" 3]
structure Uurtariefarbeid where
  /-- De dag, de duur, voor wie het werk is en wie betaalt. -/
  beurt : Arbeidsbeurt
  /-- De beloning voor deze beurt, in centen. -/
  beloning : Nat
  /-- Lid 3: de ander is een natuurlijke persoon. -/
  anderIsMens : Bool := false
  /-- Lid 3: de ander handelt "in de uitoefening van een beroep of bedrijf". -/
  anderInBeroepOfBedrijf : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:610aa lid 3: geldt het artikel tegenover deze ander? Niet als hij "een natuurlijke persoon is die niet handelt in de uitoefening van een beroep of bedrijf". Een vereniging of stichting is geen natuurlijke persoon en valt er dus wel onder. -/
@[artikel "7:610aa" 3]
def Uurtariefarbeid.vanToepassing (u : Uurtariefarbeid) : Bool := !u.anderIsMens || u.anderInBeroepOfBedrijf

/-- Art. 7:610aa lid 1 en 3: ontstaat tegenover `ander` het vermoeden van een arbeidsovereenkomst? De beloning is "ten hoogste" het bedrag per uur, en de ander geeft haar zelf. Hoe lang of hoe vaak er is gewerkt, maakt niet uit. -/
@[artikel "7:610aa" 1, artikel "7:610aa" 3]
def art7_610aa_vermoeden (u : Uurtariefarbeid) (ander : Nat) (grenzen : List Uurtariefgrens := uurtariefgrenzen) : Bool :=
  u.vanToepassing && u.beurt.tenBehoeveVan == ander && u.beurt.beloningDoor == some ander && decide (0 < u.beurt.minuten) && (art7_610aa_grens grenzen u.beurt.op).any fun g => decide (60 * u.beloning ≤ 100 * g * u.beurt.minuten)

-- Art. 7:610aa lid 1 heeft hetzelfde gevolg als art. 7:610a: de arbeid "wordt vermoed (…) te verrichten krachtens arbeidsovereenkomst". Tegenbewijs en bewijslast zijn dus gelijk.
attribute [artikel "7:610aa" 1] Arbeidsbewijs Arbeidsbewijs.contract art7_610a_krachtensArbeidsovereenkomst

/-- Art. 7:610a en 7:610aa naast elkaar: een van de twee vermoedens is genoeg. -/
@[artikel "7:610a", artikel "7:610aa" 1]
def arbeidsvermoeden (beurten : List Arbeidsbeurt) (tarieven : List Uurtariefarbeid) (ander : Nat) (van : Dag) : Bool := art7_610a_vermoeden beurten ander van || tarieven.any (art7_610aa_vermoeden · ander)

/-- **Eén uur voor € 39 is genoeg voor het vermoeden, voor een cent meer niet.** Op oudejaarsdag 2026 lag de grens bij € 38, en een dag eerder was er geen. Het gaat om het tarief per uur: € 58,50 voor anderhalf uur is ook € 39. Betaalt een bureau, dan geldt het tegenover niemand. -/
theorem art7_610aa_uurtarief : let n := Datum.nr ⟨2027, 1, 1⟩; let u (op minuten beloning : Nat) : Uurtariefarbeid := { beurt := { op := op, minuten := minuten }, beloning := beloning }; let v (x : Uurtariefarbeid) := art7_610aa_vermoeden x 1
    v (u n 60 3900) = true ∧ v (u n 60 3901) = false ∧ v (u (n - 1) 60 3800) = true ∧ v (u (n - 1) 60 3801) = false ∧ v (u (n - 2) 60 1500) = false ∧ v (u n 90 5850) = true ∧ v (u n 90 5851) = false ∧ v (u n 0 0) = false ∧
    (let bureau : Uurtariefarbeid := { beurt := { op := n, minuten := 60, beloningDoor := some 2 }, beloning := 2000 }; art7_610aa_vermoeden bureau 1 = false ∧ art7_610aa_vermoeden bureau 2 = false) ∧
    v { beurt := { op := n, minuten := 60, beloningDoor := none }, beloning := 0 } = false := by decide +kernel

/-- **De klusser die voor € 25 per uur bij iemand thuis schildert, heeft dit vermoeden niet, bij een winkel of een vereniging wel** (lid 3). Wie bij dezelfde particulier drie maanden elke week werkt, heeft wel het vermoeden van art. 7:610a, dat geen uitzondering voor particulieren kent. -/
theorem art7_610aa_particulier : let van := Datum.nr ⟨2027, 1, 4⟩; let beurten : List Arbeidsbeurt := (List.range 12).map fun w => { op := van + 7 * w, minuten := 240 }; let bij (mens zaak : Bool) : Uurtariefarbeid := { beurt := { op := van, minuten := 240 }, beloning := 10000, anderIsMens := mens, anderInBeroepOfBedrijf := zaak }
    art7_610aa_vermoeden (bij true false) 1 = false ∧ art7_610aa_vermoeden (bij true true) 1 = true ∧ art7_610aa_vermoeden (bij false false) 1 = true ∧ arbeidsvermoeden beurten [bij true false] 1 van = true ∧ arbeidsvermoeden (beurten.take 1) [bij true false] 1 van = false ∧
    arbeidsvermoeden (beurten.take 1) [bij false true] 1 van = true := by decide +kernel

/-- **Ook bij een laag tarief kan de opdrachtgever bewijzen dat er geen arbeidsovereenkomst is**: bewijst hij dat de werkende niet in zijn dienst was, dan is het een opdracht (art. 7:400). Bewijst niemand iets, dan geldt de werkende bij € 39 als werknemer en bij € 40 niet. -/
theorem art7_610aa_tegenbewijs : let u (b : Nat) : Uurtariefarbeid := { beurt := { op := Datum.nr ⟨2027, 3, 1⟩, minuten := 60 }, beloning := b }; let v (b : Nat) := art7_610aa_vermoeden (u b) 1; let zelfstandig : Arbeidsbewijs := { inDienst := some false }
    art7_610a_krachtensArbeidsovereenkomst {} (v 3900) .dienst = true ∧ art7_610a_krachtensArbeidsovereenkomst {} (v 4000) .dienst = false ∧ art7_610a_krachtensArbeidsovereenkomst zelfstandig (v 3900) .dienst = false ∧
    art7_400_opdracht (zelfstandig.contract (v 3900) .dienst) = true := by decide +kernel

/-! ## Vermoeden over de omvang (art. 7:610b) -/

/-- Art. 7:610b: driemaal de vermoede omvang, in minuten, van de bedongen arbeid in de maand die begint drie maanden na `van`. Dat is het totaal van de drie maanden vanaf `van`: zo wordt het gemiddelde niet afgerond.
`none`: de arbeidsovereenkomst (begonnen op `begonnen`) had nog geen drie maanden geduurd. `beurten`: de arbeid op grond van deze overeenkomst. -/
@[artikel "7:610b"]
def art7_610b_driemaalVermoed (begonnen van : Dag) (beurten : List Arbeidsbeurt) : Option Nat :=
  if begonnen ≤ van then some (minutenArbeid beurten van (maandenLater van 3)) else none

/-- Art. 7:610b: driemaal de omvang waarvan de rechter uitgaat. `bewezen`: de bedongen omvang per maand, in minuten, als die is bewezen; die gaat voor het vermoeden. -/
@[artikel "7:610b"]
def art7_610b_driemaalOmvang (bewezen : Option Nat) (begonnen van : Dag) (beurten : List Arbeidsbeurt) : Option Nat :=
  (bewezen.map (3 * ·)).or (art7_610b_driemaalVermoed begonnen van beurten)

/-- **Wie een nulurencontract heeft en drie maanden lang 100, 100 en 101 uur werkte, wordt vermoed de maand erna een derde van 301 uur te hebben, zonder afronding.** De eerste dag van de drie maanden telt mee, die van de vierde maand niet, en de dag vóór de drie maanden ook niet. Begon de overeenkomst een dag
later, dan is er nog geen vermoeden. Is een omvang van 40 uur bewezen, dan geldt die. -/
theorem art7_610b_gemiddelde : let d (m dag : Nat) := Datum.nr ⟨2026, m, dag⟩; let uren (op : Dag) (u : Nat) : Arbeidsbeurt := { op := op, minuten := 60 * u }
    let beurten := [uren (d 1 31) 50, uren (d 2 1) 100, uren (d 3 1) 100, uren (d 4 30) 101, uren (d 5 1) 80]
    art7_610b_driemaalOmvang none (d 2 1) (d 2 1) beurten = some (60 * 301) ∧ art7_610b_driemaalOmvang none (d 2 2) (d 2 1) beurten = none ∧
    art7_610b_driemaalOmvang (some (60 * 40)) (d 2 1) (d 2 1) beurten = some (3 * 60 * 40) := by decide +kernel

/-! ## Goed werkgever en goed werknemer (art. 7:611) -/

/-- De twee partijen bij een arbeidsovereenkomst. -/
@[artikel "7:610" 1, artikel "7:611"]
inductive Arbeidspartij where
  | werkgever | werknemer
  deriving DecidableEq, Repr

/-- Art. 7:611: wie van beiden schiet in zijn plicht tekort? `goed`: gedraagt deze partij zich als een goed werkgever of een goed werknemer (open norm)? -/
@[artikel "7:611"]
def art7_611_schiettekort (goed : Arbeidspartij → Bool) : List Arbeidspartij := [.werkgever, .werknemer].filter (!goed ·)

/-- **De plicht rust op allebei, en de fout van de een neemt de plicht van de ander niet weg.** -/
theorem art7_611_wederzijds (goed : Arbeidspartij → Bool) (p : Arbeidspartij) : p ∈ art7_611_schiettekort goed ↔ goed p = false := by
  cases p <;> simp [art7_611_schiettekort]

/-! ## Werk in het huishouden (art. 7:611a lid 3) -/

/-- Wat een werknemer doet, voor de regels over huishoudelijk werk. -/
@[artikel "7:611a" 3]
inductive Huistaak where
  /-- Diensten ten behoeve van het huishouden van de werkgever. -/
  | huishouden
  /-- "het verlenen van zorg aan de leden van dat huishouden" -/
  | zorgAanLid
  | ander
  deriving DecidableEq, Repr

/-- Een dienstbetrekking in of om een huis. Ook bruikbaar voor art. 7:629 lid 2 onder a en lid 13, die dezelfde woorden gebruiken; daar komt de uitzondering voor publieke financiering erbij. -/
@[artikel "7:611a" 3]
structure Huishoudwerk where
  /-- "doorgaans": het gewone aantal dagen per week. -/
  dagenPerWeek : Nat
  taken : List Huistaak
  /-- "nagenoeg uitsluitend": het andere werk is te verwaarlozen (open norm). -/
  anderWerkVerwaarloosbaar : Bool := false
  /-- Het huishouden is dat van een natuurlijk persoon tot wie de werknemer in dienstbetrekking staat. Werkt hij via een bureau, dan is dat onwaar. -/
  bijWerkgeverNatuurlijkPersoon : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:611a lid 3, tweede zin: zorg aan de leden van het huishouden valt er mede onder. -/
@[artikel "7:611a" 3]
def Huistaak.voorHuishouden : Huistaak → Bool
  | .huishouden | .zorgAanLid => true
  | .ander => false

/-- Art. 7:611a lid 3: "doorgaans op minder dan vier dagen per week uitsluitend of nagenoeg uitsluitend diensten … ten behoeve van het huishouden van een natuurlijk persoon tot wie hij in dienstbetrekking staat". -/
@[artikel "7:611a" 3]
def Huishoudwerk.valtOnderUitzondering (h : Huishoudwerk) : Bool :=
  decide (h.dagenPerWeek < 4) && h.taken.any (·.voorHuishouden) && (h.taken.all (·.voorHuishouden) || h.anderWerkVerwaarloosbaar) && h.bijWerkgeverNatuurlijkPersoon

/-- **Drie dagen per week is huishoudelijk werk, vier dagen niet meer.** Zorg telt mee. Wie ook in de winkel van de werkgever helpt, valt erbuiten, tenzij dat bijna niets is; wie bij een bureau in dienst is ook. -/
theorem Huishoudwerk.grenzen : let h : Huishoudwerk := { dagenPerWeek := 3, taken := [.huishouden, .zorgAanLid] }
    h.valtOnderUitzondering = true ∧ { h with dagenPerWeek := 4 }.valtOnderUitzondering = false ∧ { h with taken := [.zorgAanLid] }.valtOnderUitzondering = true ∧
    { h with taken := [.huishouden, .ander] }.valtOnderUitzondering = false ∧ { h with taken := [.huishouden, .ander], anderWerkVerwaarloosbaar := true }.valtOnderUitzondering = true ∧
    { h with taken := [.ander], anderWerkVerwaarloosbaar := true }.valtOnderUitzondering = false ∧ { h with bijWerkgeverNatuurlijkPersoon := false }.valtOnderUitzondering = false := by decide

/-! ## Scholing (art. 7:611a) -/

/-- Waarop een plicht van de werkgever om scholing te verstrekken, berust (art. 7:611a lid 2). -/
@[artikel "7:611a" 2]
inductive Scholingsbron where
  /-- "toepasselijk Unierecht" -/
  | unierecht
  /-- "toepasselijk nationaal recht", anders dan art. 7:611a lid 1 zelf. -/
  | nationaalRecht
  | cao
  /-- "een regeling door of namens een daartoe bevoegd bestuursorgaan" -/
  | bestuursorgaan
  /-- Alleen een afspraak met de werknemer. Lid 2 noemt haar niet. -/
  | individueleAfspraak
  deriving DecidableEq, Repr

/-- Art. 7:611a lid 2: bronnen die de scholing kosteloos maken. -/
@[artikel "7:611a" 2]
def Scholingsbron.genoemd : Scholingsbron → Bool
  | .unierecht | .nationaalRecht | .cao | .bestuursorgaan => true
  | .individueleAfspraak => false

/-- Eén scholing, of een deel ervan. -/
@[artikel "7:611a" 1, artikel "7:611a" 2]
structure Scholing where
  /-- Noodzakelijk voor de uitoefening van zijn functie. -/
  nodigVoorFunctie : Bool := false
  /-- Noodzakelijk voor het voortzetten van de arbeidsovereenkomst. -/
  nodigVoorVoortzetting : Bool := false
  functieVervalt : Bool := false
  /-- De werknemer is "niet langer in staat" zijn functie te vervullen. -/
  nietLangerInStaat : Bool := false
  /-- Deze scholing (of dit deel: "voor zover") kan redelijkerwijs van de werkgever worden verlangd. -/
  redelijkerwijsTeVerlangen : Bool := false
  /-- Lid 2: waarop een verplichting van de werkgever berust om deze scholing te verstrekken. -/
  verplichtDoor : List Scholingsbron := []
  /-- Lid 2: die verplichting ziet op scholing "om het werk waarvoor zij zijn aangenomen uit te voeren". -/
  voorAangenomenWerk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:611a lid 1: moet de werkgever de werknemer in staat stellen deze scholing te volgen? Voor de functie altijd. Voor het voortzetten van de arbeidsovereenkomst alleen als de functie vervalt of hij haar niet meer kan vervullen, en voor zover het redelijk is. -/
@[artikel "7:611a" 1]
def Scholing.inStaatStellen (s : Scholing) : Bool :=
  s.nodigVoorFunctie || (s.nodigVoorVoortzetting && (s.functieVervalt || s.nietLangerInStaat) && s.redelijkerwijsTeVerlangen)

/-- **Bij scholing voor de eigen functie helpt een beroep op de redelijkheid de werkgever niet; bij scholing voor ander werk wel.** Blijft de functie bestaan en kan de werknemer haar aan, dan hoeft omscholing niet. -/
theorem art7_611a_lid1_tweeGevallen : let om : Scholing := { nodigVoorVoortzetting := true, functieVervalt := true, redelijkerwijsTeVerlangen := true }
    ({ nodigVoorFunctie := true } : Scholing).inStaatStellen = true ∧ om.inStaatStellen = true ∧ { om with redelijkerwijsTeVerlangen := false }.inStaatStellen = false ∧
    { om with functieVervalt := false }.inStaatStellen = false ∧ { om with functieVervalt := false, nietLangerInStaat := true }.inStaatStellen = true ∧ { om with nodigVoorVoortzetting := false }.inStaatStellen = false := by decide

/-- Art. 7:611a lid 2 en 3: valt de scholing onder lid 2? Het gaat om "de in lid 1 bedoelde scholing" die de werkgever volgens een van de genoemde bronnen moet verstrekken. `huis`: het huishoudelijke werk van de werknemer, als hij dat doet (lid 3). -/
@[artikel "7:611a" 2, artikel "7:611a" 3]
def Scholing.onderLid2 (s : Scholing) (huis : Option Huishoudwerk := none) : Bool :=
  s.inStaatStellen && s.verplichtDoor.any (·.genoemd) && s.voorAangenomenWerk && !huis.any (·.valtOnderUitzondering)

/-- Wat lid 2 voor de scholing voorschrijft. -/
@[artikel "7:611a" 2]
structure Scholingsvoorwaarden where
  kosteloos : Bool
  arbeidstijd : Bool
  /-- Zij vindt plaats "tijdens de tijdstippen waarop arbeid verricht moet worden". -/
  tijdensWerktijden : Bool
  deriving DecidableEq, Repr

/-- Art. 7:611a lid 2: kosteloos, arbeidstijd en, "indien mogelijk", tijdens de werktijden. -/
@[artikel "7:611a" 2]
def Scholing.voorwaarden (s : Scholing) (onderWerktijdMogelijk : Bool) (huis : Option Huishoudwerk := none) : Scholingsvoorwaarden :=
  let geldt := s.onderLid2 huis
  ⟨geldt, geldt, geldt && onderWerktijdMogelijk⟩

/-- **Kan een verplichte cursus alleen 's avonds, dan blijft hij gratis en telt hij als arbeidstijd.** Dat geldt bij elke bron die de wet noemt, maar niet als alleen de werknemer en de werkgever het afspraken. Voor een hulp in de huishouding van drie dagen per week geldt het niet, van vier dagen wel. -/
theorem art7_611a_lid2_gevolgen : let s (b : Scholingsbron) : Scholing := { nodigVoorFunctie := true, verplichtDoor := [b] }; let hulp (d : Nat) : Huishoudwerk := { dagenPerWeek := d, taken := [.huishouden] }
    (∀ b ∈ [Scholingsbron.unierecht, .nationaalRecht, .cao, .bestuursorgaan], (s b).voorwaarden true = ⟨true, true, true⟩ ∧ (s b).voorwaarden false = ⟨true, true, false⟩) ∧
    (s .individueleAfspraak).voorwaarden true = ⟨false, false, false⟩ ∧ (s .cao).voorwaarden true (some (hulp 3)) = ⟨false, false, false⟩ ∧ (s .cao).voorwaarden true (some (hulp 4)) = ⟨true, true, true⟩ ∧
    { s .cao with voorAangenomenWerk := false }.voorwaarden true = ⟨false, false, false⟩ ∧ { s .cao with nodigVoorFunctie := false }.voorwaarden true = ⟨false, false, false⟩ ∧ ({ nodigVoorFunctie := true } : Scholing).voorwaarden true = ⟨false, false, false⟩ := by decide

/-- Wat een beding met de kosten van de scholing doet. -/
@[artikel "7:611a" 4]
inductive Studiekostenbeding where
  /-- De kosten worden op de werknemer verhaald. -/
  | verhaal
  /-- Zij worden verrekend met geldelijke inkomsten uit de dienstbetrekking. -/
  | verrekening
  /-- Het beding brengt geen kosten van de scholing bij de werknemer. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 7:611a lid 4: een beding dat de kosten van scholing als bedoeld in lid 2 verhaalt of verrekent, is nietig, waar het ook staat (`bron`). -/
@[artikel "7:611a" 4]
def art7_611a_lid4_beding (s : Scholing) (huis : Option Huishoudwerk) (b : Studiekostenbeding) (bron : Afspraakbron) : Geldigheid :=
  (if s.onderLid2 huis && b != .geen then Arbeidsdwang.dwingend (some .nietig) else .regelend).beding bron true

/-- **Een studiekostenbeding voor verplichte scholing is nietig, ook in een cao, en de rest van de arbeidsovereenkomst blijft staan** (art. 3:41). Voor een opleiding die geen van de bronnen van lid 2 verplicht stelt, mag het. -/
theorem art7_611a_lid4_nietig (bron : Afspraakbron) : let s : Scholing := { nodigVoorFunctie := true, verplichtDoor := [.nationaalRecht] }
    art7_611a_lid4_beding s none .verhaal bron = .nietig ∧ art7_611a_lid4_beding s none .verrekening bron = .nietig ∧ art7_611a_lid4_beding s none .geen bron = .geldig ∧
    art7_611a_lid4_beding { s with verplichtDoor := [] } none .verhaal bron = .geldig ∧
    art3_41_perDeel .meerzijdig [{}, { gebreken := [.anders (art7_611a_lid4_beding s none .verhaal bron)] }] = [.geldig, .nietig] := by cases bron <;> decide

/-! ## Niet benadelen wie voor een recht opkomt (art. 7:611a lid 5) -/

/-- Waarmee iemand voor een recht opkomt. -/
@[artikel "7:611a" 5]
inductive Opkomwijze where
  /-- "geldend maakt", of elders "een beroep heeft gedaan op". -/
  | beroep
  /-- "ter zake bijstand heeft verleend" -/
  | bijstand
  /-- "een klacht hierover heeft ingediend" -/
  | klacht
  deriving DecidableEq, Repr

/-- Wat een werknemer deed: hoe, over een recht uit welk lid van het artikel, en in of buiten rechte. -/
@[artikel "7:611a" 5]
structure Opkomen where
  wijze : Opkomwijze
  lid : Nat
  inRechte : Bool := false
  deriving DecidableEq, Repr

/-- Een verbod om een werknemer te benadelen omdat hij voor een recht opkwam. Titel 10 heeft het op meer plaatsen, telkens met eigen woorden. -/
@[artikel "7:611a" 5]
structure Benadelingsverbod where
  /-- De leden waaruit het recht moet komen; `none`: "de in dit artikel … toegekende rechten". -/
  leden : Option (List Nat)
  wijzen : List Opkomwijze
  deriving DecidableEq, Repr

/-- Beschermt het verbod deze handeling? "in of buiten rechte" maakt geen verschil. -/
@[artikel "7:611a" 5]
def Benadelingsverbod.beschermt (v : Benadelingsverbod) (o : Opkomen) : Bool := v.leden.all (·.contains o.lid) && v.wijzen.contains o.wijze

/-- Overtreedt de werkgever het verbod? `wegens`: de handelingen waarom hij de werknemer benadeelde. -/
@[artikel "7:611a" 5]
def Benadelingsverbod.overtreden (v : Benadelingsverbod) (benadeeld : Bool) (wegens : List Opkomen) : Bool := benadeeld && wegens.any v.beschermt

/-- Art. 7:611a lid 5: geen benadeling omdat de werknemer "de in de leden 2 of 4 aan hem toegekende rechten geldend maakt, ter zake bijstand heeft verleend of een klacht hierover heeft ingediend". -/
@[artikel "7:611a" 5]
def art7_611a_lid5 : Benadelingsverbod := ⟨some [2, 4], [.beroep, .bijstand, .klacht]⟩

/-- **Wie klaagt dat hij zijn verplichte cursus zelf moest betalen, mag daar geen nadeel van hebben, en wie een collega hielp ook niet.** Een beroep op lid 1 beschermt lid 5 niet; dan blijft art. 7:611 over. Benadeling om iets anders valt er ook buiten. -/
theorem art7_611a_lid5_bescherming (w : Opkomwijze) (r : Bool) : art7_611a_lid5.overtreden true [⟨w, 2, r⟩] = true ∧ art7_611a_lid5.overtreden true [⟨w, 4, r⟩] = true ∧
    art7_611a_lid5.overtreden true [⟨w, 1, r⟩] = false ∧ art7_611a_lid5.overtreden true [] = false ∧ art7_611a_lid5.overtreden false [⟨w, 2, r⟩] = false := by
  cases w <;> cases r <;> decide

/-- **De woorden van elk verbod tellen**: noemt een bepaling het hele artikel, dan is elk lid goed, en noemt zij de klacht niet, dan is die niet beschermd. -/
theorem Benadelingsverbod.verschillen (l : List Nat) (o : Opkomen) : (⟨none, [.beroep, .bijstand, .klacht]⟩ : Benadelingsverbod).beschermt o = true ∧
    (o.wijze = .klacht → (⟨some l, [.beroep, .bijstand]⟩ : Benadelingsverbod).beschermt o = false) := by
  refine ⟨?_, fun h => by simp [Benadelingsverbod.beschermt, h]⟩
  rcases o with ⟨_ | _ | _, _, _⟩ <;> rfl

/-! ## Minderjarige werknemers (art. 7:612) -/

/-- De tijd waarin iemand in dienst van de werkgever arbeid verricht. `totEnMet`: de laatste dag; `none`: hij werkt er nog. -/
@[artikel "7:612" 2]
structure Diensttijdvak where
  van : Dag
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Een minderjarige die een arbeidsovereenkomst aanging. Een meerderjarigverklaring (art. 1:253ha) en handlichting (art. 1:235) doen er niet toe: die kunnen pas vanaf zestien jaar, en dan is hij al bekwaam. -/
@[artikel "7:612" 1, artikel "7:612" 2, artikel "7:612" 3]
structure Jeugdcontract where
  geboren : Datum
  aangegaan : Datum
  /-- De toestemming die de wettelijke vertegenwoordiger werkelijk gaf. -/
  toestemming : Vertegenwoordigerstoestemming := .geen
  /-- Art. 1:234 lid 3: minderjarigen van zijn leeftijd doen dit gewoonlijk zelfstandig; dan wordt de toestemming verondersteld. -/
  gebruikelijk : Bool := false
  arbeid : Option Diensttijdvak := none
  /-- De dag waarop de wettelijke vertegenwoordiger een beroep deed op de vernietigingsgrond van de onbekwaamheid. Alleen protesteren is dat niet. -/
  beroepOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:612 lid 2: zijn er op dag `op` vier weken arbeid voorbij "zonder dat" de vertegenwoordiger een beroep op de vernietigingsgrond deed? De vier weken beginnen op de eerste werkdag, maar niet voor het aangaan: de jongere heeft de overeenkomst aangegaan "en vervolgens" gewerkt. Een beroep op de laatste dag van die vier weken is nog op tijd. -/
@[artikel "7:612" 2]
def Jeugdcontract.vierWekenGewerkt (j : Jeugdcontract) (op : Dag) : Bool :=
  j.arbeid.any fun a => let begin_ := max a.van j.aangegaan.nr
    decide (begin_ + 28 ≤ op) && a.totEnMet.all (begin_ + 27 ≤ ·) && j.beroepOp.all (begin_ + 28 ≤ ·)

/-- Art. 7:612 lid 2: de toestemming die op dag `op` geldt. Na de vier weken "wordt hij geacht de toestemming … te hebben verkregen", ook als zij was geweigerd. -/
@[artikel "7:612" 2]
def Jeugdcontract.toestemmingOp (j : Jeugdcontract) (op : Dag) : Vertegenwoordigerstoestemming := if j.vierWekenGewerkt op then .bepaald else j.toestemming

/-- De minderjarige bij het aangaan, met wat Boek 1 over hem vraagt, zoals het op dag `op` wordt beoordeeld. -/
@[artikel "7:612" 2, artikel "1:234" 1]
def Jeugdcontract.handelende (j : Jeugdcontract) (op : Dag) : Handelende :=
  if art1_233_minderjarig j.geboren j.aangegaan then .minderjarig (j.toestemmingOp op) j.gebruikelijk [] else .meerderjarig

/-- De gebreken van de arbeidsovereenkomst door onbekwaamheid (art. 3:32 met 7:612 lid 1 en 2), beoordeeld op dag `op`. -/
@[artikel "7:612" 1, artikel "7:612" 2, artikel "3:32" 2]
def Jeugdcontract.gebreken (j : Jeugdcontract) (op : Dag) : List Gebrek := (j.handelende op).gebreken .overig (art7_612_bekwaam j.geboren j.aangegaan)

/-- Hoe de arbeidsovereenkomst op dag `op` ervoor staat, los van de vernietiging zelf: `.vernietigbaar` zegt dat een tijdig beroep op de onbekwaamheid slaagt of is geslaagd. -/
@[artikel "7:612" 1, artikel "7:612" 2, artikel "3:32" 2]
def Jeugdcontract.geldigheid (j : Jeugdcontract) (op : Dag) : Geldigheid := Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := j.gebreken op }

/-- **Werkt een vijftienjarige vier weken en doen zijn ouders niets, dan zit het contract vast, ook als zij nee hadden gezegd.** Hij begint op 1 juni 2026: tot en met 28 juni kunnen de ouders het nog vernietigen, vanaf 29 juni niet meer. Een beroep op 28 juni is op tijd, een dag later niet. Stopt hij op 27 juni, dan
blijft het vernietigbaar; was 28 juni zijn laatste dag, dan niet. -/
theorem art7_612_lid2_vierWeken : let juni (d : Nat) := Datum.nr ⟨2026, 6, d⟩
    let j : Jeugdcontract := { geboren := ⟨2011, 1, 1⟩, aangegaan := ⟨2026, 5, 20⟩, toestemming := .geweigerd, arbeid := some ⟨juni 1, none⟩ }
    j.geldigheid (juni 28) = .vernietigbaar ∧ j.geldigheid (juni 29) = .geldig ∧ (j.gebreken (juni 29)).filterMap (·.vernietigingsgrond .meerzijdig none true (some (juni 1))) = [] ∧
    { j with beroepOp := some (juni 28) }.geldigheid (juni 29) = .vernietigbaar ∧ { j with beroepOp := some (juni 29) }.geldigheid (juni 30) = .geldig ∧
    { j with arbeid := some ⟨juni 1, some (juni 27)⟩ }.geldigheid (juni 30) = .vernietigbaar ∧ { j with arbeid := some ⟨juni 1, some (juni 28)⟩ }.geldigheid (juni 30) = .geldig ∧
    { j with arbeid := none }.geldigheid (juni 30) = .vernietigbaar := by decide +kernel

/-- **Werk van voor de overeenkomst telt niet mee voor de vier weken.** Hij werkt vanaf 1 mei 2026 en gaat de overeenkomst op 1 juni aan: pas op 29 juni wordt hij geacht toestemming te hebben, niet al op 1 juni. Was er in mei al een mondelinge overeenkomst, dan is zij toen aangegaan. -/
theorem art7_612_lid2_vervolgens : let j : Jeugdcontract := { geboren := ⟨2011, 1, 1⟩, aangegaan := ⟨2026, 6, 1⟩, arbeid := some ⟨Datum.nr ⟨2026, 5, 1⟩, none⟩ }
    j.geldigheid (Datum.nr ⟨2026, 6, 1⟩) = .vernietigbaar ∧ j.geldigheid (Datum.nr ⟨2026, 6, 28⟩) = .vernietigbaar ∧ j.geldigheid (Datum.nr ⟨2026, 6, 29⟩) = .geldig := by decide +kernel

/-- **Met zestien is toestemming niet nodig, met vijftien wel, tenzij jongeren van die leeftijd zulk werk gewoonlijk zelf aannemen.** -/
theorem art7_612_lid1_zestien (op : Dag) : let j : Jeugdcontract := { geboren := ⟨2010, 6, 1⟩, aangegaan := ⟨2026, 6, 1⟩ }
    j.geldigheid op = .geldig ∧ { j with aangegaan := ⟨2026, 5, 31⟩ }.geldigheid op = .vernietigbaar ∧ { j with aangegaan := ⟨2026, 5, 31⟩, toestemming := .bepaald }.geldigheid op = .geldig ∧
    { j with aangegaan := ⟨2026, 5, 31⟩, gebruikelijk := true }.geldigheid op = .geldig := by
  have h1 : art1_233_minderjarig ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩ = true := by decide +kernel
  have h2 : art1_233_minderjarig ⟨2010, 6, 1⟩ ⟨2026, 5, 31⟩ = true := by decide +kernel
  have h3 : art7_612_bekwaam ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩ = some true := by decide +kernel
  have h4 : art7_612_bekwaam ⟨2010, 6, 1⟩ ⟨2026, 5, 31⟩ = none := by decide +kernel
  simp only [Jeugdcontract.geldigheid, Jeugdcontract.gebreken, Jeugdcontract.handelende, Jeugdcontract.toestemmingOp, Jeugdcontract.vierWekenGewerkt, Option.any_none, Bool.false_eq_true, ite_true, ite_false, h1, h2, h3, h4]
  decide

/-- Art. 7:612 lid 1, tweede zin, en lid 3: staat de minderjarige op dag `op` "in alles wat betrekking heeft op die arbeidsovereenkomst met een meerderjarige gelijk"? Vanaf zestien jaar altijd; jonger alleen als hij haar met toestemming is aangegaan, ook de geachte toestemming van lid 2 of de veronderstelde
van art. 1:234 lid 3. Voor een geding geldt lid 4: zie `art7_612_zonderBijstandInRechte`. `none`: deze bepalingen zeggen niets en Boek 1 geldt. -/
@[artikel "7:612" 1, artikel "7:612" 3]
def Jeugdcontract.gelijkgesteld (j : Jeugdcontract) (op : Datum) : Option Bool :=
  (art7_612_bekwaam j.geboren op).or (if art1_233_minderjarig j.geboren op && art1_234_bekwaam .overig (j.toestemmingOp op.nr) j.gebruikelijk then some true else none)

/-- Art. 7:612 lid 1 en 3: kan hij op dag `op` zelf een handeling verrichten die op de arbeidsovereenkomst betrekking heeft, zoals opzeggen of loon ontvangen, zonder dat zijn vertegenwoordiger daarvoor nog toestemming geeft? -/
@[artikel "7:612" 1, artikel "7:612" 3]
def Jeugdcontract.handeltZelf (j : Jeugdcontract) (soort : Handelingssoort) (op : Datum) : Bool :=
  (if art1_233_minderjarig j.geboren op then Handelende.minderjarig .geen false [] else .meerderjarig).bekwaam soort (j.gelijkgesteld op)

/-- Art. 7:612 lid 1, tweede zin, en lid 4: kan iemand op dag `op` zonder bijstand van zijn wettelijke vertegenwoordiger in rechte verschijnen over zijn arbeidsovereenkomst? Jonger dan zestien alleen "wanneer de rechter is gebleken dat de wettelijke vertegenwoordiger niet bij machte is zich te verklaren". Ondercuratelestelling valt buiten deze regel. -/
@[artikel "7:612" 1, artikel "7:612" 4]
def art7_612_zonderBijstandInRechte (geboren op : Datum) (geblekenNietBijMachte : Bool) : Bool :=
  !art1_233_minderjarig geboren op || art7_612_bekwaam geboren op == some true || geblekenNietBijMachte

/-- **Een vijftienjarige die met toestemming werkt, kan zelf ontslag nemen, maar niet zelf naar de rechter.** Zonder toestemming kan hij het eerste ook niet. Op zijn zestiende verjaardag kan hij allebei. Kan zijn vertegenwoordiger zich niet verklaren, dan mag hij ook eerder alleen procederen. -/
theorem art7_612_lid3_lid4 : let j : Jeugdcontract := { geboren := ⟨2010, 6, 1⟩, aangegaan := ⟨2026, 1, 5⟩, toestemming := .bepaald }
    let voor : Datum := ⟨2026, 5, 31⟩; let zestien : Datum := ⟨2026, 6, 1⟩
    j.handeltZelf .overig voor = true ∧ { j with toestemming := .geen }.handeltZelf .overig voor = false ∧ { j with toestemming := .algemeen }.handeltZelf .overig voor = false ∧
    art7_612_zonderBijstandInRechte j.geboren voor false = false ∧ art7_612_zonderBijstandInRechte j.geboren voor true = true ∧
    { j with toestemming := .geen }.handeltZelf .overig zestien = true ∧ art7_612_zonderBijstandInRechte j.geboren zestien false = true ∧ art7_612_zonderBijstandInRechte j.geboren ⟨2028, 6, 1⟩ false = true := by decide +kernel

/-- **De geachte toestemming werkt ook voor de rest van de arbeidsovereenkomst**: na vier weken kan de vijftienjarige zelf opzeggen, een dag eerder niet. -/
theorem art7_612_lid2_lid3 : let j : Jeugdcontract := { geboren := ⟨2011, 1, 1⟩, aangegaan := ⟨2026, 5, 20⟩, arbeid := some ⟨Datum.nr ⟨2026, 6, 1⟩, none⟩ }
    j.handeltZelf .overig ⟨2026, 6, 28⟩ = false ∧ j.handeltZelf .overig ⟨2026, 6, 29⟩ = true := by decide +kernel

/-! ## Eenzijdig wijzigen (art. 7:613) -/

/-- Een wijziging van een arbeidsvoorwaarde door de werkgever alleen, met het beding waarop hij zich beroept. -/
@[artikel "7:613"]
structure EenzijdigeWijziging where
  /-- Er is een schriftelijk beding dat hem de bevoegdheid geeft een in de arbeidsovereenkomst voorkomende arbeidsvoorwaarde te wijzigen. -/
  schriftelijkBeding : Bool := true
  /-- Hij heeft "bij de wijziging" een zwaarwichtig belang (open norm). -/
  zwaarwichtigBelang : Bool := true
  /-- Dat belang is zo zwaar dat het geschade belang van de werknemer "daarvoor naar maatstaven van redelijkheid en billijkheid moet wijken" (open norm). -/
  werknemersbelangMoetWijken : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:613: kan de werkgever bij deze wijziging een beroep op het beding doen? -/
@[artikel "7:613"]
def EenzijdigeWijziging.beroepMogelijk (w : EenzijdigeWijziging) : Bool := w.schriftelijkBeding && w.zwaarwichtigBelang && w.werknemersbelangMoetWijken

/-- Art. 7:613: de arbeidsvoorwaarde na een reeks wijzigingen waarmee de werknemer niet instemde. Het beding zelf blijft geldig; alleen het beroep erop slaagt of mislukt, per wijziging. -/
@[artikel "7:613"]
def art7_613_geldendeVoorwaarde {α : Type} (oud : α) (wijzigingen : List (EenzijdigeWijziging × α)) : α :=
  wijzigingen.foldl (fun v w => if w.1.beroepMogelijk then w.2 else v) oud

/-- **Een mislukt beroep maakt het beding niet nietig.** Woog het belang de eerste keer niet zwaar genoeg, dan blijft de oude voorwaarde gelden, en een jaar later kan hetzelfde beding wel werken. Elk van de drie eisen is nodig. -/
theorem art7_613_perWijziging {α : Type} (oud a b : α) : art7_613_geldendeVoorwaarde oud [({ werknemersbelangMoetWijken := false }, a)] = oud ∧
    art7_613_geldendeVoorwaarde oud [({ werknemersbelangMoetWijken := false }, a), ({}, b)] = b ∧ art7_613_geldendeVoorwaarde oud [({ zwaarwichtigBelang := false }, a)] = oud ∧
    art7_613_geldendeVoorwaarde oud [({ schriftelijkBeding := false }, a)] = oud := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Vernietigen van een beding in strijd met titel 10 (art. 7:614) -/

/-- Art. 7:614 met 3:52 lid 1 onder d: de vernietigingsgrond voor een beding dat in strijd met een bepaling van titel 10 (`d`) ten nadele van de werknemer is gemaakt. De drie jaar beginnen "met de aanvang van de dag volgende op die waarop een beroep op het beding is gedaan". `none`: het beding is geldig of nietig, dus valt er
niets te vernietigen. Andere gronden, zoals dwaling, houden het begin van art. 3:52. -/
@[artikel "7:614", artikel "3:52" 1]
def art7_614_grond (d : Arbeidsdwang) (bron : Afspraakbron) (tenNadele : Bool) (beroepOpBeding : Option Dag) : Option Vernietigingsgrond :=
  if d.beding bron tenNadele == .vernietigbaar then some (.andereNaBeroep beroepOpBeding) else none

/-- **Een verboden beding dat jaren in de la ligt, kan de werknemer nog vernietigen als de werkgever er voor het eerst mee komt.** Zolang dat niet is gebeurd, loopt er geen termijn. Een nietig beding hoeft hij niet te vernietigen, en een beding in een cao die dat mag, kan hij niet vernietigen. -/
theorem art7_614_sluimerend (bron : Afspraakbron) (b : Option Dag) : (art7_614_grond .nooitTenNadele bron true none).map (·.laatsteDag) = some none ∧
    art7_614_grond (.tenNadeleAlleen [] (some .nietig)) bron true b = none ∧ art7_614_grond (.tenNadeleAlleen collectieveBronnen none) .cao true b = none ∧
    (art7_614_grond (.tenNadeleAlleen collectieveBronnen none) .schriftelijk true b).isSome = true := by cases bron <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Drie jaar, tot en met dezelfde datum.** Beroep op 1 maart 2026: vernietigen kan tot en met 1 maart 2029, daarna alleen nog als verweer. Na een beroep op 28 februari 2021 telt 29 februari 2024 nog mee. -/
theorem art7_614_drieJaar : let poging (w : Vernietigingsweg) (op : Datum) : Option Bool := (art7_614_grond .nooitTenNadele .schriftelijk true (some (Datum.nr ⟨2026, 3, 1⟩))).map fun g => Vernietigingspoging.slaagt { weg := w, grond := g, op := op.nr }
    poging (.verklaring { partijen := true }) ⟨2029, 3, 1⟩ = some true ∧ poging (.verklaring { partijen := true }) ⟨2029, 3, 2⟩ = some false ∧ poging .verweer ⟨2029, 3, 2⟩ = some true ∧
    (art7_614_grond .nooitTenNadele .schriftelijk true (some (Datum.nr ⟨2021, 2, 28⟩))).bind (·.laatsteDag) = some (Datum.nr ⟨2024, 2, 29⟩) := by decide +kernel

/-- **Voor een werknemer begint de termijn net als voor wie algemene voorwaarden bestrijdt** (art. 6:235 lid 4): beide bepalingen rekenen vanaf de dag na het beroep op het beding. -/
theorem art7_614_alsAlgemeneVoorwaarden (bron : Afspraakbron) (b : Option Dag) : art7_614_grond .nooitTenNadele bron true b = some (art6_235_lid4_grond b) := by cases bron <;> rfl

/-- **Het beding goedkeuren voordat de werkgever zich erop beroept, kost de werknemer niets** (art. 3:55 lid 1). De termijn begint pas de dag na het beroep: een bevestiging op de dag van het beroep zelf telt dus nog niet, een dag later wel. Bij dwaling, waar art. 3:52 zelf het begin bepaalt, telt zij al op de dag van de ontdekking (een lezing van `Vernietigingspoging.vervallen`). -/
theorem art7_614_bevestigen : let v (g : Vernietigingsgrond) (bevestigd : Dag) : Bool := Vernietigingspoging.vervallen { weg := .verweer, grond := g, op := 20, bevestigdOp := some bevestigd }
    (art7_614_grond .nooitTenNadele .schriftelijk true (some 10)).map (v · 10) = some false ∧ (art7_614_grond .nooitTenNadele .schriftelijk true (some 10)).map (v · 11) = some true ∧
    (art7_614_grond .nooitTenNadele .schriftelijk true none).map (v · 11) = some false ∧ v (.bedrogDwalingOfBenadeling (some 10)) 10 = true := by decide

end Wetgeving.BurgerlijkWetboek
