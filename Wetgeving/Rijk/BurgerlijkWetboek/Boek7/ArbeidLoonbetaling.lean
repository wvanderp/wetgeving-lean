import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoon

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: wanneer loon wordt betaald (art. 7:623–7:626)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:627 is vervallen. Bedragen in centen.

**Lezingen.**
1. *Week, maand, kwartaal (7:623).* Een tijdvak loopt van zijn eerste tot en met zijn laatste dag. Een maand loopt tot dezelfde dag in de volgende maand en bestaat die niet, dan tot en met de laatste dag van die maand (`termijnEindeMaanden`). Een kwartaal is drie maanden. Blijft er na hele maanden een stuk van minder dan een week over, dan geldt ook daarvoor het minimum van een week. Andere lezing: dat stuk wordt meteen na het tijdvak betaald.
2. *Na afloop (7:623 lid 1).* De betaaldag is de dag na de laatste dag van het tijdvak. Andere lezing: de laatste dag zelf.
3. *Tijdvak tussen een week en een maand (7:623 lid 2).* Voor bijvoorbeeld loon per vier weken noemt lid 2 geen grens aan de verlenging. Wij houden de maand van lid 1 aan; zie `BEVINDINGEN.md`. Andere lezing: er is geen grens.
   Valt zo'n tijdvak precies samen met een februari van 28 dagen, dan is het ook een maand lang en kan het tot een kwartaal worden verlengd. Andere lezing: loon per vier weken is nooit loon over een maand.
4. *Gemiddelde over drie maanden (7:624 lid 2).* Het gemiddelde van de betalingstermijnen met een betaaldag in de drie maanden voor deze betaaldag. Is er geen enkele, dan is het gemiddelde niet mogelijk. Andere lezingen: wie nog geen drie maanden werkt, valt altijd
   onder het gebruikelijke loon; of het gaat om loon dat over die drie maanden is verdiend, ook als het later is betaald.
5. *Werkdag (7:625).* Maandag tot en met vrijdag, zonder feestdagen en daarmee gelijkgestelde dagen, zoals in de Algemene termijnenwet (`teltMee`). De titel omschrijft het woord niet. Andere lezing: ook de zaterdag, of de dagen waarop in dit bedrijf wordt gewerkt.
6. *De dag van betaling (7:625).* Die telt mee: wie op de vierde werkdag betaalt, is vijf procent verschuldigd.
7. *"Voor zover" (7:625 lid 1).* Wie later in delen betaalt, is over elk deel de verhoging verschuldigd tot de dag waarop hij dat deel betaalde. De grens van de helft geldt zo ook voor het geheel.
8. *Art. 7:624 lid 2 en 4 (7:625 lid 1).* Lid 1 noemt alleen 7:623 en 7:624 lid 1. Een voorschot moet op de betaaldag van 7:624 lid 1 worden betaald en valt er daarom onder; loon dat van de administratie afhangt (lid 4) niet.
9. *Verrekening (7:625 lid 1).* De wet verwijst naar art. 628, bedoeld is art. 632 (`art7_625_verrekening`).

10. *Andere termijnen (7:624 lid 1).* "Met inachtneming van artikel 623": ook een kortere termijn dan bij vergelijkbare arbeid mag, in elke vorm, als zij niet korter is dan een week. Langer mag alleen zoals 7:623 lid 2 zegt, dus schriftelijk.
11. *Elektronische opgave zonder plicht (7:626 lid 3 en 4).* Die eisen gelden voor elke elektronische opgave, ook als er niets was gewijzigd. Andere lezing: alleen voor de opgave die lid 1 verplicht. Wat lid 2 wil zien, geldt wel alleen voor de verplichte opgave: "de opgave vermeldt voorts" vult lid 1 aan.

**Invoer.** Of de late betaling aan de werkgever is toe te rekenen, wat billijk is, en wat mag worden verrekend (art. 7:632, `Loonverrekening.totaal`) of aan derden toekomt (art. 7:633, `art7_633_lid1_geldig`), beide in `ArbeidInhouden.lean`. Of er een oproepovereenkomst is, zegt art. 7:628a lid 9 en 10 (`Werktijdafspraak.oproep`, in `ArbeidOproep.lean`).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater jarenLater)

/-! ## De betaaldag bij tijdloon (art. 7:623) -/

/-- Een tijdvak waarover loon wordt berekend of waarna het wordt betaald. -/
@[artikel "7:623" 1, artikel "7:623" 2]
structure Loontijdvak where
  van : Dag
  totEnMet : Dag
  deriving DecidableEq, Repr

/-- De laatste dag van een tijdvak van een week dat op dag `van` begint. -/
@[artikel "7:623" 1]
def weekVanaf (van : Dag) : Dag := van + 6

/-- De laatste dag van een tijdvak van `n` maanden dat op dag `van` begint, geteld zoals een termijn die loopt vanaf de dag na `van - 1`. -/
@[artikel "7:623" 1, artikel "7:623" 2]
def maandenVanaf (van : Dag) (n : Nat) : Dag := termijnEindeMaanden (van - 1) n

/-- Art. 7:623 lid 1: de laatste dag van het tijdvak voor voldoening: het tijdvak waarover het loon wordt berekend, maar "niet korter … dan één week en niet langer … dan één maand". -/
@[artikel "7:623" 1]
def Loontijdvak.einde (t : Loontijdvak) : Dag := max (weekVanaf t.van) (min t.totEnMet (maandenVanaf t.van 1))

/-- Art. 7:623 lid 1: de dag waarop het loon moet worden voldaan, "na afloop van het tijdvak". -/
@[artikel "7:623" 1]
def betaaldagNa (einde : Dag) : Dag := einde + 1

/-- Art. 7:623 lid 2: tot en met welke dag kan het tijdvak schriftelijk worden verlengd? Bij loon over een maand of langer een kwartaal, bij loon over een week of korter een maand. Daartussen zegt lid 2 niets en blijft de maand van lid 1 staan (lezing 3). -/
@[artikel "7:623" 2]
def Loontijdvak.uiterste (t : Loontijdvak) : Dag := if maandenVanaf t.van 1 ≤ t.totEnMet then maandenVanaf t.van 3 else maandenVanaf t.van 1

/-- Art. 7:623: hoe staat een beding ervoor dat het tijdvak voor voldoening laat eindigen op dag `einde`? Verlengen mag alleen schriftelijk en tot `uiterste`. -/
@[artikel "7:623" 1, artikel "7:623" 2, artikel "7:623" 3]
def Loontijdvak.beding (t : Loontijdvak) (einde : Dag) (bron : Afspraakbron) : Geldigheid :=
  if einde = t.einde || (bron == .schriftelijk && decide (t.einde < einde) && decide (einde ≤ t.uiterste)) then .geldig else Arbeidsdwang.werknemerVernietigt.beding bron true

/-- De betaaldag met een beding erbij. Een vernietigbaar beding geldt tot de werknemer het vernietigt (`loonbedingVernietigd`). -/
@[artikel "7:623" 1, artikel "7:623" 2, artikel "7:623" 3]
def Loontijdvak.betaaldag (t : Loontijdvak) (beding : Option (Dag × Afspraakbron)) (vernietigd : Bool) : Dag := betaaldagNa <| match beding with
  | none => t.einde
  | some (einde, bron) => if t.beding einde bron == .vernietigbaar && vernietigd then t.einde else einde

/-- Het deel van een loontijdvak waarna het loon over dag `op` wordt voldaan: de maand, geteld vanaf het begin van het tijdvak, waarin die dag valt. Een tijdvak van een maand of korter blijft heel. -/
@[artikel "7:623" 1]
def Loontijdvak.maandMet (t : Loontijdvak) (op : Dag) : Loontijdvak :=
  let n := ((List.range ((op - t.van) / 28 + 1)).filter fun i => maandenVanaf t.van (i + 1) < op).length
  ⟨if n = 0 then t.van else maandenVanaf t.van n + 1, min t.totEnMet (maandenVanaf t.van (n + 1))⟩

/-- Art. 7:623 lid 1 en 2: de dag waarop het loon over dag `op` uit dit loontijdvak moet worden voldaan. Is het tijdvak langer dan een maand, dan heeft elke maand haar eigen betaaldag; `Loontijdvak.betaaldag` geeft zonder beding die van de eerste. Een beding telt voor de dagen tot en met zijn einde, tenzij het is vernietigd. -/
@[artikel "7:623" 1, artikel "7:623" 2, artikel "7:623" 3]
def Loontijdvak.betaaldagVoor (t : Loontijdvak) (op : Dag) (beding : Option (Dag × Afspraakbron)) (vernietigd : Bool) : Dag :=
  match beding.filter fun (einde, _) => op ≤ einde with
  | some b => if t.beding b.1 b.2 == .vernietigbaar && vernietigd then (t.maandMet op).betaaldag none false else t.betaaldag (some b) false
  | none => (t.maandMet op).betaaldag none false

/-- **Kwartaalloon wordt elke maand betaald.** Loon over 20 mei uit het tweede kwartaal is op 1 juni verschuldigd, dat over 30 april op 1 mei en dat over 1 juni op 1 juli. Is schriftelijk betaling per kwartaal afgesproken, dan alles op 1 juli; een mondelinge afspraak kan de werknemer vernietigen.
Weekloon dat schriftelijk tot een maand is uitgesteld, komt op 1 mei. Een kwartaal vanaf 31 januari telt zijn maanden vanaf die dag: de eerste eindigt op 28 februari, de tweede op 30 maart. -/
theorem art7_623_lid1_elkeMaand : let d (t : Loontijdvak) (op : Datum) (b : Option (Datum × Afspraakbron)) (v : Bool) := Kalender.datumVan (t.betaaldagVoor op.nr (b.map fun (e, b) => (e.nr, b)) v)
    let kwartaal : Loontijdvak := ⟨Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 6, 30⟩⟩; let week : Loontijdvak := ⟨Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 4, 7⟩⟩; let winter : Loontijdvak := ⟨Datum.nr ⟨2026, 1, 31⟩, Datum.nr ⟨2026, 4, 29⟩⟩
    d kwartaal ⟨2026, 5, 20⟩ none false = ⟨2026, 6, 1⟩ ∧ d kwartaal ⟨2026, 4, 1⟩ none false = ⟨2026, 5, 1⟩ ∧ d kwartaal ⟨2026, 4, 30⟩ none false = ⟨2026, 5, 1⟩ ∧ d kwartaal ⟨2026, 5, 1⟩ none false = ⟨2026, 6, 1⟩ ∧ d kwartaal ⟨2026, 6, 1⟩ none false = ⟨2026, 7, 1⟩ ∧
    d kwartaal ⟨2026, 5, 20⟩ (some (⟨2026, 6, 30⟩, .schriftelijk)) true = ⟨2026, 7, 1⟩ ∧ d kwartaal ⟨2026, 5, 20⟩ (some (⟨2026, 6, 30⟩, .mondeling)) true = ⟨2026, 6, 1⟩ ∧ d kwartaal ⟨2026, 5, 20⟩ (some (⟨2026, 6, 30⟩, .mondeling)) false = ⟨2026, 7, 1⟩ ∧
    d kwartaal ⟨2026, 6, 20⟩ (some (⟨2026, 5, 31⟩, .schriftelijk)) false = ⟨2026, 7, 1⟩ ∧ d week ⟨2026, 4, 3⟩ none false = ⟨2026, 4, 8⟩ ∧ d week ⟨2026, 4, 3⟩ (some (⟨2026, 4, 30⟩, .schriftelijk)) false = ⟨2026, 5, 1⟩ ∧
    d kwartaal ⟨2026, 5, 15⟩ (some (⟨2026, 5, 15⟩, .schriftelijk)) false = ⟨2026, 5, 16⟩ ∧ d kwartaal ⟨2026, 5, 16⟩ (some (⟨2026, 5, 15⟩, .schriftelijk)) false = ⟨2026, 6, 1⟩ ∧ kwartaal.maandMet (Datum.nr ⟨2026, 5, 20⟩) = ⟨Datum.nr ⟨2026, 5, 1⟩, Datum.nr ⟨2026, 5, 31⟩⟩ ∧ week.maandMet (Datum.nr ⟨2026, 4, 3⟩) = week ∧
    d winter ⟨2026, 2, 28⟩ none false = ⟨2026, 3, 1⟩ ∧ d winter ⟨2026, 3, 30⟩ none false = ⟨2026, 3, 31⟩ ∧ d winter ⟨2026, 3, 31⟩ none false = ⟨2026, 4, 30⟩ := by decide +kernel

/-- **Dagloon wordt per week betaald, kwartaalloon per maand.** Loon over een week, vier weken of een maand volgt zijn eigen tijdvak. Een maand vanaf 31 januari 2027 eindigt op 28 februari. -/
theorem art7_623_lid1_grenzen : let e (van tot : Datum) := Kalender.datumVan (Loontijdvak.einde ⟨van.nr, tot.nr⟩)
    e ⟨2026, 6, 1⟩ ⟨2026, 6, 1⟩ = ⟨2026, 6, 7⟩ ∧ e ⟨2026, 6, 1⟩ ⟨2026, 6, 7⟩ = ⟨2026, 6, 7⟩ ∧ e ⟨2026, 6, 1⟩ ⟨2026, 6, 8⟩ = ⟨2026, 6, 8⟩ ∧ e ⟨2026, 6, 1⟩ ⟨2026, 6, 28⟩ = ⟨2026, 6, 28⟩ ∧
    e ⟨2026, 6, 1⟩ ⟨2026, 6, 30⟩ = ⟨2026, 6, 30⟩ ∧ e ⟨2026, 6, 1⟩ ⟨2026, 7, 1⟩ = ⟨2026, 6, 30⟩ ∧ e ⟨2026, 4, 1⟩ ⟨2026, 6, 30⟩ = ⟨2026, 4, 30⟩ ∧ e ⟨2027, 1, 31⟩ ⟨2027, 3, 30⟩ = ⟨2027, 2, 28⟩ ∧
    Kalender.datumVan ((Loontijdvak.mk (Datum.nr ⟨2026, 6, 1⟩) (Datum.nr ⟨2026, 6, 30⟩)).betaaldag none false) = ⟨2026, 7, 1⟩ := by decide +kernel

/-- **Een maand of kwartaal dat eindigt in een kortere maand, loopt tot en met de laatste dag daarvan.** Drie maanden vanaf 30 november 2026 eindigen op 28 februari 2027. Wie op 29 februari begint, is op 28 maart een maand verder, en wie op 1 maart begint op 31 maart. -/
theorem art7_623_maandeinde : let e (van : Datum) (n : Nat) := Kalender.datumVan (maandenVanaf van.nr n)
    e ⟨2027, 1, 31⟩ 1 = ⟨2027, 2, 28⟩ ∧ e ⟨2028, 1, 31⟩ 1 = ⟨2028, 2, 29⟩ ∧ e ⟨2026, 11, 30⟩ 3 = ⟨2027, 2, 28⟩ ∧ e ⟨2028, 2, 29⟩ 1 = ⟨2028, 3, 28⟩ ∧ e ⟨2027, 3, 1⟩ 1 = ⟨2027, 3, 31⟩ ∧ e ⟨2027, 2, 1⟩ 1 = ⟨2027, 2, 28⟩ ∧
    (Loontijdvak.mk (Datum.nr ⟨2027, 2, 1⟩) (Datum.nr ⟨2027, 2, 28⟩)).beding (Datum.nr ⟨2027, 4, 30⟩) .schriftelijk = .geldig := by decide +kernel

/-- **Weekloon kan schriftelijk tot een maand worden uitgesteld, maandloon tot een kwartaal, een dag langer niet.** Mondeling of in een cao kan het niet. Bij loon per vier weken blijft het bij een maand. -/
theorem art7_623_lid2_verlengen : let b (tot einde : Datum) (bron : Afspraakbron) := (Loontijdvak.mk (Datum.nr ⟨2026, 4, 1⟩) tot.nr).beding einde.nr bron
    b ⟨2026, 4, 7⟩ ⟨2026, 4, 30⟩ .schriftelijk = .geldig ∧ b ⟨2026, 4, 7⟩ ⟨2026, 5, 1⟩ .schriftelijk = .vernietigbaar ∧ b ⟨2026, 4, 30⟩ ⟨2026, 6, 30⟩ .schriftelijk = .geldig ∧ b ⟨2026, 4, 30⟩ ⟨2026, 7, 1⟩ .schriftelijk = .vernietigbaar ∧
    b ⟨2026, 4, 30⟩ ⟨2026, 6, 30⟩ .mondeling = .vernietigbaar ∧ b ⟨2026, 4, 30⟩ ⟨2026, 6, 30⟩ .cao = .vernietigbaar ∧ b ⟨2026, 4, 28⟩ ⟨2026, 4, 30⟩ .schriftelijk = .geldig ∧ b ⟨2026, 4, 28⟩ ⟨2026, 5, 1⟩ .schriftelijk = .vernietigbaar ∧
    b ⟨2026, 4, 29⟩ ⟨2026, 6, 30⟩ .schriftelijk = .vernietigbaar ∧ b ⟨2026, 4, 30⟩ ⟨2026, 4, 30⟩ .mondeling = .geldig ∧ b ⟨2026, 4, 30⟩ ⟨2026, 4, 15⟩ .schriftelijk = .vernietigbaar := by decide +kernel

/-- **Een te lang tijdvak geldt tot de werknemer het beding vernietigt; daarna is het loon na een maand verschuldigd.** Aan een geldig beding verandert dat niets. -/
theorem art7_623_lid3_naVernietiging : let april : Loontijdvak := ⟨Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 4, 30⟩⟩; let dag (einde : Datum) (v : Bool) := Kalender.datumVan (april.betaaldag (some (einde.nr, .schriftelijk)) v)
    dag ⟨2026, 9, 30⟩ false = ⟨2026, 10, 1⟩ ∧ dag ⟨2026, 9, 30⟩ true = ⟨2026, 5, 1⟩ ∧ dag ⟨2026, 6, 30⟩ true = ⟨2026, 7, 1⟩ := by decide +kernel

/-! ## Loon naar resultaat en het voorschot (art. 7:624) -/

/-- Art. 7:624 lid 1 en 5: hoe staat een andere betalingstermijn voor dit loon ervoor? "met inachtneming van artikel 623": niet korter dan een week, en langer dan bij vergelijkbare arbeid alleen zoals art. 7:623 lid 2 toelaat. -/
@[artikel "7:624" 1, artikel "7:624" 5, artikel "7:623" 1, artikel "7:623" 2]
def art7_624_lid1_beding (vergelijkbaar : Loontijdvak) (einde : Dag) (bron : Afspraakbron) : Geldigheid :=
  if weekVanaf vergelijkbaar.van ≤ einde && decide (einde ≤ vergelijkbaar.einde) then .geldig else vergelijkbaar.beding einde bron

/-- Art. 7:624 lid 1: de betaaldag van loon dat van de uitkomsten van de arbeid afhangt: die van het tijdloon voor vergelijkbare arbeid, tenzij met inachtneming van art. 7:623 iets anders is overeengekomen. Een andere afspraak geldt tot de werknemer haar vernietigt (lid 5). -/
@[artikel "7:624" 1, artikel "7:624" 5]
def art7_624_lid1_betaaldag (vergelijkbaar : Loontijdvak) (afspraak : Option (Dag × Afspraakbron)) (vernietigd : Bool) : Dag := betaaldagNa <| match afspraak with
  | none => vergelijkbaar.einde
  | some (einde, bron) => if art7_624_lid1_beding vergelijkbaar einde bron == .vernietigbaar && vernietigd then vergelijkbaar.einde else einde

/-- Art. 7:624 lid 2: de grondslag van het voorschot als breuk (teller, noemer): het gemiddelde per betalingstermijn over de drie maanden voor de betaaldag, en als dat niet kan, het gebruikelijke loon voor vergelijkbare arbeid. `termijnen`: elke eerdere betaaldag met het loon. -/
@[artikel "7:624" 2]
def art7_624_lid2_grondslag (termijnen : List (Dag × Nat)) (betaaldag : Dag) (gebruikelijk : Nat) : Nat × Nat :=
  let recent := (termijnen.filter fun t => decide (t.1 < betaaldag) && decide (betaaldag ≤ maandenLater t.1 3)).map (·.2)
  if recent.isEmpty then (gebruikelijk, 1) else (recent.sum, recent.length)

/-- Art. 7:624 lid 3 en 5: hoe staat een lager voorschot ervoor? Het moet schriftelijk en "niet op minder dan drie vierde" van de grondslag. -/
@[artikel "7:624" 3, artikel "7:624" 5]
def art7_624_lid3_beding (grondslag : Nat × Nat) (bedrag : Nat) (bron : Afspraakbron) : Geldigheid :=
  if grondslag.1 ≤ bedrag * grondslag.2 || (bron == .schriftelijk && decide (3 * grondslag.1 ≤ 4 * (bedrag * grondslag.2))) then .geldig else Arbeidsdwang.werknemerVernietigt.beding bron true

/-- Art. 7:624 lid 2, 3 en 5: is het betaalde voorschot hoog genoeg? Het is alleen nodig als het loon op de betaaldag "nog niet te bepalen is". -/
@[artikel "7:624" 2, artikel "7:624" 3, artikel "7:624" 5]
def art7_624_voorschotVoldoende (loonTeBepalen : Bool) (grondslag : Nat × Nat) (beding : Option (Nat × Afspraakbron)) (vernietigd : Bool) (betaald : Nat) : Bool :=
  loonTeBepalen || match beding with
    | none => decide (grondslag.1 ≤ betaald * grondslag.2)
    | some (bedrag, bron) => if art7_624_lid3_beding grondslag bedrag bron == .vernietigbaar && vernietigd then decide (grondslag.1 ≤ betaald * grondslag.2) else decide (bedrag ≤ betaald)

/-- **Het gemiddelde telt alleen de laatste drie maanden.** Op 1 juli tellen de betalingen van 1 april, 1 mei en 1 juni, niet die van 1 maart. Wie net begint, krijgt het gebruikelijke loon. -/
theorem art7_624_lid2_gemiddelde : let t : List (Dag × Nat) := [(Datum.nr ⟨2026, 3, 1⟩, 900000), (Datum.nr ⟨2026, 4, 1⟩, 200000), (Datum.nr ⟨2026, 5, 1⟩, 300000), (Datum.nr ⟨2026, 6, 1⟩, 250000)]
    art7_624_lid2_grondslag t (Datum.nr ⟨2026, 7, 1⟩) 220000 = (750000, 3) ∧ art7_624_lid2_grondslag [] (Datum.nr ⟨2026, 7, 1⟩) 220000 = (220000, 1) ∧
    art7_624_lid2_grondslag [(Datum.nr ⟨2026, 7, 1⟩, 999)] (Datum.nr ⟨2026, 7, 1⟩) 220000 = (220000, 1) := by decide +kernel

/-- **Een voorschot van driekwart kan op papier worden afgesproken, een cent minder niet.** Bij een gemiddelde van € 2.000 is € 1.500 de bodem. Een te laag bedrag geldt tot de werknemer het beding vernietigt, en zonder afspraak is het hele gemiddelde verschuldigd. -/
theorem art7_624_lid3_driekwart : let g : Nat × Nat := (600000, 3)
    art7_624_lid3_beding g 150000 .schriftelijk = .geldig ∧ art7_624_lid3_beding g 149999 .schriftelijk = .vernietigbaar ∧ art7_624_lid3_beding g 150000 .mondeling = .vernietigbaar ∧ art7_624_lid3_beding g 200000 .mondeling = .geldig ∧
    art7_624_voorschotVoldoende false g none false 200000 = true ∧ art7_624_voorschotVoldoende false g none false 199999 = false ∧ art7_624_voorschotVoldoende false g (some (150000, .schriftelijk)) true 150000 = true ∧
    art7_624_voorschotVoldoende false g (some (150000, .schriftelijk)) false 149999 = false ∧ art7_624_voorschotVoldoende false g (some (100000, .schriftelijk)) false 100000 = true ∧
    art7_624_voorschotVoldoende false g (some (100000, .schriftelijk)) true 100000 = false ∧ art7_624_voorschotVoldoende false g (some (100000, .schriftelijk)) true 200000 = true ∧ art7_624_voorschotVoldoende true g none false 0 = true := by decide

/-- **Stukloon volgt de betaaldag van vergelijkbaar tijdloon**, en een afspraak telt alleen blijvend als art. 7:623 haar toelaat. Is vergelijkbare arbeid per week betaald, dan kan tot een maand worden afgesproken, niet tot een kwartaal. -/
theorem art7_624_lid1_stukloon : let week : Loontijdvak := ⟨Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 4, 7⟩⟩; let dag (a : Option Datum) := Kalender.datumVan (art7_624_lid1_betaaldag week (a.map fun e => (e.nr, .schriftelijk)) true)
    dag none = ⟨2026, 4, 8⟩ ∧ dag (some ⟨2026, 4, 30⟩) = ⟨2026, 5, 1⟩ ∧ dag (some ⟨2026, 6, 30⟩) = ⟨2026, 4, 8⟩ := by decide +kernel

/-- **Stukloon mag per week worden betaald, ook als vergelijkbaar werk per maand wordt betaald.** Korter dan een week mag niet, en langer dan een maand alleen op papier en tot een kwartaal. Voor tijdloon zelf zou een kortere termijn van art. 7:623 lid 1 afwijken. -/
theorem art7_624_lid1_korter : let april : Loontijdvak := ⟨Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 4, 30⟩⟩; let b (einde : Datum) (bron : Afspraakbron) := art7_624_lid1_beding april einde.nr bron
    b ⟨2026, 4, 7⟩ .mondeling = .geldig ∧ b ⟨2026, 4, 6⟩ .schriftelijk = .vernietigbaar ∧ b ⟨2026, 4, 30⟩ .mondeling = .geldig ∧ b ⟨2026, 5, 1⟩ .mondeling = .vernietigbaar ∧ b ⟨2026, 6, 30⟩ .schriftelijk = .geldig ∧ b ⟨2026, 7, 1⟩ .schriftelijk = .vernietigbaar ∧
    art7_624_lid1_betaaldag april (some (Datum.nr ⟨2026, 4, 7⟩, .mondeling)) true = Datum.nr ⟨2026, 4, 8⟩ ∧ art7_624_lid1_betaaldag april (some (Datum.nr ⟨2026, 4, 6⟩, .schriftelijk)) true = Datum.nr ⟨2026, 5, 1⟩ ∧
    art7_624_lid1_betaaldag april (some (Datum.nr ⟨2026, 7, 1⟩, .schriftelijk)) false = Datum.nr ⟨2026, 7, 2⟩ ∧ april.beding (Datum.nr ⟨2026, 4, 7⟩) .mondeling = .vernietigbaar := by decide +kernel

/-- Art. 7:624 lid 4: de dag waarop loon dat van de administratie afhangt, uiterlijk moet worden voldaan: zodra het te bepalen is (`teBepalenOp`), en "ten minste eenmaal per jaar" na de vorige voldoening. `none`: het is geen loon van deze soort. -/
@[artikel "7:624" 4]
def art7_624_lid4_uiterlijk (l : Gegevensloon) (teBepalenOp : Option Dag) (vorige : Dag) : Option Dag := if l.valtEronder then some (teBepalenOp.elim (termijnEinde vorige 1) (min (termijnEinde vorige 1))) else none

/-- **Een winstdeling wacht op de jaarcijfers, maar nooit langer dan een jaar.** Staan de cijfers er in maart, dan moet in maart worden betaald. -/
theorem art7_624_lid4_jaar : let na (vorige : Datum) (b : Option Datum) := (art7_624_lid4_uiterlijk {} (b.map Datum.nr) vorige.nr).map Kalender.datumVan; let u := na ⟨2026, 5, 1⟩
    na ⟨2027, 2, 28⟩ none = some ⟨2028, 2, 29⟩ ∧ na ⟨2028, 2, 29⟩ none = some ⟨2029, 2, 28⟩ ∧
    u (some ⟨2027, 3, 10⟩) = some ⟨2027, 3, 10⟩ ∧ u (some ⟨2027, 5, 2⟩) = some ⟨2027, 5, 1⟩ ∧ u none = some ⟨2027, 5, 1⟩ ∧ art7_624_lid4_uiterlijk { uitAdministratie := false } (some 5) 1 = none := by decide +kernel

/-- Art. 7:624 lid 4 en 5: hoe staat een beding ervoor dat loon dat van de administratie afhangt, op dag `afgesproken` laat betalen? Later dan lid 4 toelaat is een afwijking; eerder betalen is dat niet. -/
@[artikel "7:624" 4, artikel "7:624" 5]
def art7_624_lid4_beding (l : Gegevensloon) (teBepalenOp : Option Dag) (vorige afgesproken : Dag) (bron : Afspraakbron) : Geldigheid :=
  if (art7_624_lid4_uiterlijk l teBepalenOp vorige).any (· < afgesproken) then Arbeidsdwang.werknemerVernietigt.beding bron true else .geldig

/-- De dag waarop dit loon met het beding moet worden betaald: de afgesproken dag, maar na vernietiging de dag van lid 4. -/
@[artikel "7:624" 4, artikel "7:624" 5]
def art7_624_lid4_betaaldag (l : Gegevensloon) (teBepalenOp : Option Dag) (vorige afgesproken : Dag) (bron : Afspraakbron) (vernietigd : Bool) : Dag :=
  if art7_624_lid4_beding l teBepalenOp vorige afgesproken bron == .vernietigbaar && vernietigd then (art7_624_lid4_uiterlijk l teBepalenOp vorige).getD afgesproken else afgesproken

/-- **Een winstdeling eens in de twee jaar kan de werknemer vernietigen, ook als zij in de cao staat**; dan is zij na een jaar verschuldigd, of eerder als het bedrag al vaststaat. Precies na een jaar mag wel. -/
theorem art7_624_lid5_tweeJaar (bron : Afspraakbron) : let v := Datum.nr ⟨2026, 5, 1⟩; let b (bekend : Option Datum) (dag : Datum) := art7_624_lid4_beding {} (bekend.map Datum.nr) v dag.nr bron
    let dag (bekend : Option Datum) (vernietigd : Bool) := Kalender.datumVan (art7_624_lid4_betaaldag {} (bekend.map Datum.nr) v (Datum.nr ⟨2028, 5, 1⟩) bron vernietigd)
    b none ⟨2028, 5, 1⟩ = .vernietigbaar ∧ b none ⟨2027, 5, 2⟩ = .vernietigbaar ∧ b none ⟨2027, 5, 1⟩ = .geldig ∧ b (some ⟨2027, 3, 10⟩) ⟨2027, 5, 1⟩ = .vernietigbaar ∧ b (some ⟨2027, 3, 10⟩) ⟨2027, 3, 1⟩ = .geldig ∧
    dag none false = ⟨2028, 5, 1⟩ ∧ dag none true = ⟨2027, 5, 1⟩ ∧ dag (some ⟨2027, 3, 10⟩) true = ⟨2027, 3, 10⟩ ∧ art7_624_lid4_beding { afhankelijk := false } none v (Datum.nr ⟨2028, 5, 1⟩) bron = .geldig := by cases bron <;> decide +kernel

/-! ## De wettelijke verhoging (art. 7:625) -/

/-- Op grond waarvan het loon op een bepaalde dag moest worden voldaan. -/
@[artikel "7:625" 1]
inductive Betaalgrond where
  /-- Art. 7:623. -/
  | tijdloon
  /-- Art. 7:624 lid 1, ook als op die dag een voorschot verschuldigd is (lezing 8). -/
  | resultaatloon
  /-- Art. 7:624 lid 4. -/
  | administratieloon
  deriving DecidableEq, Repr

/-- Art. 7:625 lid 1: "ingevolge de artikelen 623 en 624 lid 1". -/
@[artikel "7:625" 1]
def Betaalgrond.geeftVerhoging (g : Betaalgrond) : Bool := g == .tijdloon || g == .resultaatloon

/-- Loon dat op dag `betaaldag` voldaan had moeten zijn. -/
@[artikel "7:625" 1]
structure Loonachterstand where
  grond : Betaalgrond := .tijdloon
  betaaldag : Dag
  /-- Het in geld vastgestelde loon. -/
  loon : Nat
  /-- Wat de werkgever mag verrekenen (art. 7:632; de wet zegt 628). -/
  verrekend : Nat := 0
  /-- Waarop derden volgens art. 7:633 rechten doen gelden. -/
  derden : Nat := 0
  /-- Wat is betaald, met de dag, op volgorde. -/
  betalingen : List (Dag × Nat) := []
  /-- De late betaling is aan de werkgever toe te rekenen. -/
  toerekenbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:625 lid 1: het bedrag waarover de verhoging loopt: wat overblijft na verrekening en na de rechten van derden. -/
@[artikel "7:625" 1]
def Loonachterstand.verschuldigd (a : Loonachterstand) : Nat := a.loon - a.verrekend - a.derden

/-- Art. 7:625 lid 1: de hoeveelste werkdag na de betaaldag is het op dag `op`? Dag `op` telt mee als zij een werkdag is. -/
@[artikel "7:625" 1]
def werkdagNa (betaaldag op : Dag) : Nat := AlgemeneTermijnenwet.werkdagenTussen betaaldag (op + 1)

/-- Art. 7:625 lid 1: het percentage op de zoveelste werkdag: vijf per dag "voor de vierde tot en met de achtste werkdag", een voor elke volgende, en nooit meer dan de helft. -/
@[artikel "7:625" 1]
def verhogingspercentage (werkdag : Nat) : Nat := min 50 (5 * (min werkdag 8 - 3) + (werkdag - 8))

/-- De verhoging over `rest`, in honderdsten van een cent: elk deel tot de dag waarop het werd betaald, en wat openstaat tot dag `op`. -/
@[artikel "7:625" 1]
def verhogingOver (betaaldag op : Dag) : Nat → List (Dag × Nat) → Nat
  | rest, [] => rest * verhogingspercentage (werkdagNa betaaldag op)
  | rest, (d, b) :: later => min rest b * verhogingspercentage (werkdagNa betaaldag d) + verhogingOver betaaldag op (rest - b) later

/-- Art. 7:625 lid 1: de verhoging op dag `op`, in honderdsten van een cent, zodat niets wordt afgerond. -/
@[artikel "7:625" 1]
def Loonachterstand.verhoging (a : Loonachterstand) (op : Dag) : Nat :=
  if a.toerekenbaar && a.grond.geeftVerhoging then verhogingOver a.betaaldag op a.verschuldigd (a.betalingen.filter (·.1 ≤ op)) else 0

/-- Art. 7:625 lid 1, slot: de rechter "kan … de verhoging beperken" tot wat hem billijk voorkomt. `none`: hij doet dat niet. -/
@[artikel "7:625" 1]
def art7_625_naMatiging (verhoging : Nat) (billijk : Option Nat) : Nat := billijk.elim verhoging (min verhoging)

/-- **Drie werkdagen te laat kost niets, de vierde vijf procent, de achtste vijfentwintig, en na 33 werkdagen is het maximum van de helft bereikt.** -/
theorem art7_625_lid1_percentages : [0, 3, 4, 5, 8, 9, 32, 33, 34, 200].map verhogingspercentage = [0, 0, 5, 10, 25, 26, 49, 50, 50, 50] := by decide

/-- **Loon van woensdag 1 juli 2026 kan tot en met maandag 6 juli zonder verhoging worden betaald.** Dinsdag kost het vijf procent: over € 2.000 is dat € 100. Het weekend telt niet mee, en rond Pasen schuift het met Goede Vrijdag en tweede paasdag nog verder op. -/
theorem art7_625_lid1_weekend : let a : Loonachterstand := { betaaldag := Datum.nr ⟨2026, 7, 1⟩, loon := 200000 }
    a.verhoging (Datum.nr ⟨2026, 7, 6⟩) = 0 ∧ a.verhoging (Datum.nr ⟨2026, 7, 7⟩) = 10000 * 100 ∧ a.verhoging (Datum.nr ⟨2026, 7, 13⟩) = 50000 * 100 ∧ a.verhoging (Datum.nr ⟨2026, 7, 14⟩) = 52000 * 100 ∧
    ({ a with betaaldag := Datum.nr ⟨2026, 4, 1⟩ } : Loonachterstand).verhoging (Datum.nr ⟨2026, 4, 8⟩) = 0 ∧ ({ a with betaaldag := Datum.nr ⟨2026, 4, 1⟩ } : Loonachterstand).verhoging (Datum.nr ⟨2026, 4, 9⟩) = 10000 * 100 := by decide +kernel

/-- **Alleen over wat te laat is, en alleen als het de werkgever is aan te rekenen.** Is de helft op tijd betaald, dan gaat de verhoging over de andere helft. Wat later alsnog wordt betaald, telt tot de dag van die betaling. Een late winstdeling geeft geen verhoging. -/
theorem art7_625_lid1_voorZover : let a : Loonachterstand := { betaaldag := Datum.nr ⟨2026, 7, 1⟩, loon := 200000 }; let op := Datum.nr ⟨2026, 7, 13⟩
    ({ a with betalingen := [(a.betaaldag, 100000)] } : Loonachterstand).verhoging op = 25000 * 100 ∧ ({ a with betalingen := [(Datum.nr ⟨2026, 7, 7⟩, 100000)] } : Loonachterstand).verhoging op = 30000 * 100 ∧
    ({ a with betalingen := [(Datum.nr ⟨2026, 7, 14⟩, 200000)] } : Loonachterstand).verhoging op = 50000 * 100 ∧ ({ a with betalingen := [(Datum.nr ⟨2026, 7, 6⟩, 200000)] } : Loonachterstand).verhoging op = 0 ∧
    ({ a with toerekenbaar := false } : Loonachterstand).verhoging op = 0 ∧ ({ a with grond := .administratieloon } : Loonachterstand).verhoging op = 0 ∧ ({ a with grond := .resultaatloon } : Loonachterstand).verhoging op = 50000 * 100 := by decide +kernel

/-- **Nooit meer dan de helft van het verschuldigde**, hoe lang het ook duurt en in hoeveel delen ook wordt betaald. -/
theorem art7_625_lid1_helft (a : Loonachterstand) (op : Dag) : a.verhoging op ≤ 50 * a.verschuldigd := by
  have hp (n : Nat) : verhogingspercentage n ≤ 50 := Nat.min_le_left _ _
  have h (b o : Dag) (l : List (Dag × Nat)) : ∀ r, verhogingOver b o r l ≤ 50 * r := by
    induction l with
    | nil => intro r; rw [verhogingOver, Nat.mul_comm 50]; exact Nat.mul_le_mul_left _ (hp _)
    | cons x t ih =>
      intro r
      have h1 := Nat.mul_le_mul_left (min r x.2) (hp (werkdagNa b x.1))
      have h2 := ih (r - x.2)
      simp only [verhogingOver]
      omega
  unfold Loonachterstand.verhoging
  split
  · exact h _ _ _ _
  · exact Nat.zero_le _

/-- **De verrekening waarop art. 7:625 doelt, staat in art. 7:632.** Het artikel noemt "hetgeen door de werkgever overeenkomstig artikel 628 mag worden verrekend", maar art. 7:628 gaat over loon zonder arbeid en kent geen verrekening. Wat mag worden verrekend en wat derden toekomt, telt niet mee: van € 2.000 met
€ 300 verrekening en € 200 voor een beslaglegger blijft € 1.500 over, en daarover loopt de verhoging. -/
@[verkeerdeVerwijzing in "7:625" lid 1, staat "7:628", bedoeld "7:632"]
theorem art7_625_verrekening : let a : Loonachterstand := { betaaldag := Datum.nr ⟨2026, 7, 1⟩, loon := 200000, verrekend := 30000, derden := 20000 }
    a.verschuldigd = 150000 ∧ a.verhoging (Datum.nr ⟨2026, 7, 7⟩) = 7500 * 100 := by decide +kernel

/-- **De rechter kan de verhoging tot nul terugbrengen, maar niet verhogen.** Dat is ruimer dan bij loon in een verboden vorm, waar de schade van de werknemer de bodem is (art. 7:621 lid 2). -/
theorem art7_625_lid1_matiging (v b s : Nat) (h : s ≤ v) : art7_625_naMatiging v none = v ∧ art7_625_naMatiging v (some 0) = 0 ∧ art7_625_naMatiging v (some b) ≤ v ∧ art7_621_lid2_toewijzing v (some 0) s = s := by
  refine ⟨rfl, Nat.min_zero _, Nat.min_le_left _ _, ?_⟩
  simp [art7_621_lid2_toewijzing, Nat.min_eq_right h]

/-- **Een dag te laat is al te laat (art. 7:616), ook al volgt er pas na drie werkdagen een verhoging.** -/
theorem art7_625_naast_616 : let a : Loonachterstand := { betaaldag := Datum.nr ⟨2026, 7, 1⟩, loon := 200000 }
    art7_616_nagekomen a.betaaldag (some (a.betaaldag + 1)) = false ∧ a.verhoging (a.betaaldag + 1) = 0 ∧ art7_616_nagekomen a.betaaldag (some a.betaaldag) = true := by decide +kernel

/-- Art. 7:625 lid 2: "Van dit artikel kan niet ten nadele van de werknemer worden afgeweken". -/
@[artikel "7:625" 2]
def art7_625_dwang : Arbeidsdwang := .nooitTenNadele

/-- **De verhoging wegcontracteren kan niet, een hogere afspreken wel.** Ook een cao mag haar niet schrappen. -/
theorem art7_625_lid2_cao (b : Afspraakbron) : art7_625_dwang.beding b true = .vernietigbaar ∧ art7_625_dwang.beding b false = .geldig := by cases b <;> decide

/-! ## De loonstrook (art. 7:626) -/

/-- De bedragen van art. 7:626 lid 1, in centen. -/
@[artikel "7:626" 1]
structure Loonbedragen where
  loon : Nat
  /-- "de gespecificeerde bedragen waaruit dit is samengesteld" -/
  samenstelling : List (String × Nat)
  /-- "de gespecificeerde bedragen die op het loonbedrag zijn ingehouden" -/
  inhoudingen : List (String × Nat)
  /-- Het minimumuurloon voor een persoon van de leeftijd van de werknemer. -/
  minimumuurloon : Nat
  deriving DecidableEq, Repr

vereist WetMinimumloonEnMinimumvakantiebijslag art "8" voor Loonbedragen omdat "art. 7:626 lid 1: het uurloon waarop iemand van deze leeftijd recht heeft"

/-- Art. 7:626 lid 1: moet de werkgever bij deze voldoening een opgave geven? Alleen niet als "in geen van deze bedragen een wijziging" is ten opzichte van de vorige voldoening. `vorige := none`: dit is de eerste. -/
@[artikel "7:626" 1]
def art7_626_lid1_verplicht (vorige : Option Loonbedragen) (nu : Loonbedragen) : Bool := vorige != some nu

/-- Wat de opgave moet vermelden. -/
@[artikel "7:626" 1, artikel "7:626" 2]
inductive Loonstrookdeel where
  | loonbedrag | samenstelling | inhoudingen | minimumuurloon
  /-- Lid 2. -/
  | naamWerkgever | naamWerknemer | termijn | arbeidsduur | onbepaaldeTijdSchriftelijk | oproepovereenkomst
  deriving DecidableEq, Repr

/-- De gegevens op een loonstrook, en net zo de feiten waarmee zij moeten kloppen. -/
@[artikel "7:626" 1, artikel "7:626" 2]
structure Loonstrook where
  bedragen : Loonbedragen
  werkgever : String
  werknemer : String
  /-- "de termijn waarover het loon is berekend" -/
  termijn : Loontijdvak
  /-- De overeengekomen arbeidsduur, in minuten per week. -/
  arbeidsduur : Nat
  /-- "of er sprake is van een arbeidsovereenkomst voor onbepaalde tijd die schriftelijk is aangegaan" -/
  onbepaaldEnSchriftelijk : Bool
  /-- "of sprake is van een oproepovereenkomst als bedoeld in artikel 628a, lid 9 en 10" -/
  oproep : Bool
  deriving DecidableEq, Repr

/-- Art. 7:626 lid 2: wat de strook over de arbeidsovereenkomst moet zeggen: onbepaalde tijd én schriftelijk aangegaan. -/
@[artikel "7:626" 2]
def art7_626_lid2_vast (duur : Werkduur) (schriftelijkAangegaan : Bool) : Bool := duur == .onbepaald && schriftelijkAangegaan

/-- Hoe de opgave is gegeven. -/
@[artikel "7:626" 1, artikel "7:626" 3, artikel "7:626" 4]
inductive Opgavevorm where
  | mondeling
  | schriftelijk
  /-- Lid 3: `opTeSlaan` door de werknemer, `laterToegankelijk` voor hem. Lid 4: `ingestemd`: de werknemer stemde uitdrukkelijk in. -/
  | elektronisch (opTeSlaan laterToegankelijk ingestemd : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:626 lid 3 en 4: voldoet een elektronische opgave aan haar eigen eisen? Voor een andere vorm gelden die niet. -/
@[artikel "7:626" 3, artikel "7:626" 4]
def Opgavevorm.elektronischGoed : Opgavevorm → Bool
  | .mondeling | .schriftelijk => true
  | .elektronisch opTeSlaan laterToegankelijk ingestemd => opTeSlaan && laterToegankelijk && ingestemd

/-- Art. 7:626 lid 1, 3 en 4: is de vorm goed voor een verplichte opgave? Schriftelijk of elektronisch. -/
@[artikel "7:626" 1, artikel "7:626" 3, artikel "7:626" 4]
def Opgavevorm.voldoet (v : Opgavevorm) : Bool := v != .mondeling && v.elektronischGoed

/-- Staat dit deel goed op de strook? `vermeld`: het staat erop. -/
@[artikel "7:626" 1, artikel "7:626" 2]
def Loonstrook.klopt (strook feit : Loonstrook) (vermeld : Loonstrookdeel → Bool) (d : Loonstrookdeel) : Bool := vermeld d && match d with
  | .loonbedrag => strook.bedragen.loon == feit.bedragen.loon
  | .samenstelling => strook.bedragen.samenstelling == feit.bedragen.samenstelling
  | .inhoudingen => strook.bedragen.inhoudingen == feit.bedragen.inhoudingen
  | .minimumuurloon => strook.bedragen.minimumuurloon == feit.bedragen.minimumuurloon
  | .naamWerkgever => strook.werkgever == feit.werkgever
  | .naamWerknemer => strook.werknemer == feit.werknemer
  | .termijn => strook.termijn == feit.termijn
  | .arbeidsduur => strook.arbeidsduur == feit.arbeidsduur
  | .onbepaaldeTijdSchriftelijk => strook.onbepaaldEnSchriftelijk == feit.onbepaaldEnSchriftelijk
  | .oproepovereenkomst => strook.oproep == feit.oproep

/-- De tien delen. -/
@[artikel "7:626" 1, artikel "7:626" 2]
def Loonstrookdeel.alle : List Loonstrookdeel :=
  [.loonbedrag, .samenstelling, .inhoudingen, .minimumuurloon, .naamWerkgever, .naamWerknemer, .termijn, .arbeidsduur, .onbepaaldeTijdSchriftelijk, .oproepovereenkomst]

/-- Art. 7:626 lid 1 tot en met 4: heeft de werkgever bij deze voldoening aan zijn plicht voldaan? `gegeven := none`: hij gaf geen opgave. Een elektronische opgave moet ook aan lid 3 en 4 voldoen als zij niet verplicht was. -/
@[artikel "7:626" 1, artikel "7:626" 2, artikel "7:626" 3, artikel "7:626" 4]
def art7_626_voldaan (vorige : Option Loonbedragen) (feit : Loonstrook) (gegeven : Option (Loonstrook × (Loonstrookdeel → Bool) × Opgavevorm)) : Bool :=
  (!art7_626_lid1_verplicht vorige feit.bedragen || gegeven.any fun (strook, vermeld, vorm) => vorm.voldoet && Loonstrookdeel.alle.all (strook.klopt feit vermeld)) &&
    gegeven.all fun (_, _, vorm) => vorm.elektronischGoed

/-- De feiten bij een voorbeeldstrook. -/
def voorbeeldstrook : Loonstrook :=
  { bedragen := ⟨200000, [("basisloon", 200000)], [("loonheffing", 20000)], 1499⟩, werkgever := "Bakkerij", werknemer := "Noor", termijn := ⟨1, 30⟩, arbeidsduur := 1920, onbepaaldEnSchriftelijk := art7_626_lid2_vast .onbepaald true, oproep := false }

/-- **Verandert er niets aan de bedragen, dan hoeft er geen strook; gaat alleen het minimumloon omhoog, dan wel.** Ook bij de eerste betaling is hij nodig. -/
theorem art7_626_lid1_wijziging : let b := voorbeeldstrook.bedragen
    art7_626_lid1_verplicht none b = true ∧ art7_626_lid1_verplicht (some b) b = false ∧ art7_626_lid1_verplicht (some { b with minimumuurloon := 1471 }) b = true ∧ art7_626_lid1_verplicht (some { b with loon := 199999 }) b = true ∧
    art7_626_lid1_verplicht (some { b with samenstelling := [("basisloon", 190000), ("toeslag", 10000)] }) b = true ∧ art7_626_lid1_verplicht (some { b with inhoudingen := [] }) b = true := by decide

/-- **Wordt iemand oproepkracht of gaat hij korter werken voor hetzelfde loon, dan hoeft de werkgever dat niet op een strook te zetten**: de uitzondering van lid 1 kijkt alleen naar de bedragen, niet naar de gegevens van lid 2. -/
theorem art7_626_lid2_ongemerkt (f : Loonstrook) (duur : Nat) (oproep : Bool) : art7_626_voldaan (some f.bedragen) { f with arbeidsduur := duur, oproep := oproep } none = true := by
  simp [art7_626_voldaan, art7_626_lid1_verplicht]

/-- **Elk van de tien gegevens is nodig.** Laat de werkgever er een weg, dan schiet hij tekort. -/
theorem art7_626_lid1_lid2_alle : art7_626_voldaan none voorbeeldstrook (some (voorbeeldstrook, fun _ => true, .schriftelijk)) = true ∧
    (∀ d ∈ Loonstrookdeel.alle, art7_626_voldaan none voorbeeldstrook (some (voorbeeldstrook, (· != d), .schriftelijk)) = false) ∧ art7_626_voldaan none voorbeeldstrook none = false ∧ (∀ d : Loonstrookdeel, d ∈ Loonstrookdeel.alle) := by
  refine ⟨by decide, by decide, by decide, fun d => by cases d <;> decide⟩

/-- **Wat op de strook staat, moet ook kloppen.** Een vast contract is pas een contract "voor onbepaalde tijd die schriftelijk is aangegaan" als het op papier staat. -/
theorem art7_626_lid2_klopt : let f := voorbeeldstrook
    (∀ s ∈ [{ f with werkgever := "Slagerij" }, { f with werknemer := "Sem" }, { f with termijn := ⟨1, 31⟩ }, { f with arbeidsduur := 2400 }, { f with oproep := true }, { f with onbepaaldEnSchriftelijk := art7_626_lid2_vast .onbepaald false },
      { f with onbepaaldEnSchriftelijk := art7_626_lid2_vast .bepaald true }, { f with bedragen := { f.bedragen with loon := 1 } }, { f with bedragen := { f.bedragen with samenstelling := [] } }, { f with bedragen := { f.bedragen with inhoudingen := [] } },
      { f with bedragen := { f.bedragen with minimumuurloon := 1 } }], art7_626_voldaan none f (some (s, fun _ => true, .schriftelijk)) = false) := by decide

/-- **Een digitale loonstrook mag alleen als de werknemer ja zei, hem kan opslaan en er later nog bij kan.** Op papier is geen instemming nodig; alleen vertellen is niet genoeg. -/
theorem art7_626_lid3_lid4 (o t i : Bool) : (Opgavevorm.elektronisch o t i).voldoet = (o && t && i) ∧ Opgavevorm.schriftelijk.voldoet = true ∧ Opgavevorm.mondeling.voldoet = false := by cases o <;> cases t <;> cases i <;> decide

/-- **Ook een strook die niet had gehoeven, mag niet digitaal zonder instemming.** Is er niets gewijzigd, dan is niets sturen goed en papier ook, maar een digitale strook moet aan lid 3 en 4 voldoen. -/
theorem art7_626_lid3_onverplicht (o t i : Bool) : let v (g : Option Opgavevorm) := art7_626_voldaan (some voorbeeldstrook.bedragen) voorbeeldstrook (g.map fun x => (voorbeeldstrook, fun _ => true, x))
    v none = true ∧ v (some .schriftelijk) = true ∧ v (some (.elektronisch o t i)) = (o && t && i) := by cases o <;> cases t <;> cases i <;> decide

/-- Art. 7:626 lid 5: "Van dit artikel kan niet ten nadele van de werknemer worden afgeweken". -/
@[artikel "7:626" 5]
def art7_626_dwang : Arbeidsdwang := .nooitTenNadele

/-- **Afspreken dat er geen loonstrook komt, kan niet.** De werknemer kan zo'n beding vernietigen. Zolang de werkgever er geen beroep op deed, loopt er geen termijn; daarna heeft hij nog drie jaar, en als verweer kan het altijd. Elke maand een strook afspreken mag wel. -/
theorem art7_626_lid5_beding (b : Afspraakbron) : art7_626_dwang.beding b true = .vernietigbaar ∧ art7_626_dwang.beding b false = .geldig ∧ (art7_614_grond art7_626_dwang b true none).map (·.laatsteDag) = some none ∧
    let slaagt (w : Vernietigingsweg) (op : Datum) := (art7_614_grond art7_626_dwang b true (some (Datum.nr ⟨2026, 3, 1⟩))).map fun g => Vernietigingspoging.slaagt { weg := w, grond := g, op := op.nr }
    slaagt (.verklaring { partijen := true }) ⟨2029, 3, 1⟩ = some true ∧ slaagt (.verklaring { partijen := true }) ⟨2029, 3, 2⟩ = some false ∧ slaagt .verweer ⟨2035, 1, 1⟩ = some true := by cases b <;> decide +kernel

end Wetgeving.BurgerlijkWetboek
