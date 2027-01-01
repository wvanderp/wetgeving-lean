import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Agentuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoon
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOproep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Ketenregeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Ontslagtoestemming

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de opzegtermijn (art. 7:672)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

`Opzegtermijngeval.regelmatigEinde` geeft de laatste dag van het dienstverband als op een bepaalde dag volgens de regels wordt opgezegd. Daarmee rekenen ook art. 7:671b lid 9, 7:677 lid 3 en 5, 7:680a en 7:686a. Bedragen in centen;
loon over een deel van een maand in delen van een cent (`loonnoemer`).

**Lezingen.**
1. *Hoe de termijn loopt.* Hij begint op de dag na de opzegging en duurt een aantal maanden. De overeenkomst eindigt op de eerste dag daarna of op de laatste dag ervan waartegen mag worden opgezegd. Wie op 15 januari opzegt met een maand, zegt op tegen 28 februari.
   De Algemene termijnenwet schuift het einde niet op: het gaat om een tijd die in acht moet worden genomen, niet om een termijn waarbinnen iemand iets moet doen. Andere lezing: eindigt de termijn in een weekend, dan loopt hij door tot maandag.
2. *De volgorde (lid 1 en 6).* Eerst de termijn in maanden, dan gaat de proceduretijd eraf, dan wordt gekeken of nog een maand resteert, en pas dan schuift het einde naar het eind van de maand. Lid 6 verkort "de termijn van opzegging"; het eind van de maand hoort niet bij de termijn, maar bij de dag waartegen wordt opgezegd.
   Andere lezing: eerst het eind van de maand bepalen en daar de proceduretijd van aftrekken, en dan weer naar het eind van de maand.
3. *De proceduretijd (lid 6).* De dag van ontvangst van het volledige verzoek en de dag van dagtekening tellen allebei mee. De aftrek geldt alleen als de opzegging op de toestemming steunt: binnen de vier weken en om dezelfde grond. "een termijn van ten minste een maand": was de termijn al een maand of korter, dan gaat er niets af, en hij wordt ook niet langer.
4. *Vijf, tien en vijftien jaar (lid 2).* Die jaren moeten om zijn voor de dag van de opzegging. Wie op 1 januari 2021 begon, heeft op 1 januari 2026 vijf jaar, op 31 december 2025 nog niet. De duur telt vanaf de dag van ingang: een overeenkomst die nog niet is ingegaan, duurt nog niet.
   Alleen art. 7:667 lid 4 (een tijdelijk contract na een vast) en art. 7:668a lid 4 (de keten) noemen "het tijdstip van totstandkoming" van het eerste contract; dan telt de dag waarop dat is gesloten. Andere lezing: altijd de dag van totstandkoming. Getekend op 1 december 2020, begonnen op 1 februari 2021 en opgezegd op 1 januari 2026: volgens deze regel een maand, volgens de andere lezing twee.
   Is het contract volgens art. 7:668 lid 4 of 5 voortgezet, dan is het dezelfde overeenkomst en telt de ingang van de oorspronkelijke. Werd een contract dat art. 7:667 lid 4 beschermt, door de keten vast, dan blijft de termijn tellen vanaf de totstandkoming van het oude vaste contract.
   De stand op de dag van de opzegging beslist, en bij ontbinding die op de dag van de beslissing. Maakt de keten het contract pas daarna vast, terwijl de termijn al loopt, dan verandert dat de termijn en het einde niet. Andere lezing: dan telt alsnog het eerste contract van de keten.
5. *Herstel (lid 10).* De hele duur van de eerdere overeenkomst telt mee, en ook de tijd ertussen. Spraken partijen zelf een nieuw contract af, dan geldt lid 10 niet.
6. *Oproepkrachten (lid 5).* "Lid 1 is niet van toepassing" gaat over de opzegging door de werknemer, zoals de zin ervoor. De werkgever zegt ook dan op tegen het einde van de maand. Andere lezing: lid 1 geldt voor geen van beiden. Lid 8 laat alleen afwijken van de termijn van lid 4, dus niet van die van lid 5.
   "de omvang van de arbeid niet is vastgelegd" is wat art. 7:628a lid 9 onder a zegt: niet één aantal uren per maand, of per jaar met gelijk gespreid loon. Wie vaste uren heeft maar zonder werk geen loon krijgt (lid 9 onder b), heeft een oproepovereenkomst maar geen kortere opzegtermijn. Andere lezing: elke oproepovereenkomst valt eronder.
   De termijn is die van `Werktijdafspraak.oproeptermijn`, maar nooit meer dan vier dagen: lid 4 van art. 7:628a laat alleen verkorten toe. Een beding van minder dan 24 uur werkt tot de werknemer het vernietigt. Een deel van een dag telt als een hele dag.
7. *Verlengen (lid 7 en 8).* "schriftelijk" is elke schriftelijke afspraak, ook een cao. Een mondelinge verlenging is nietig (art. 3:39). De termijn van de werknemer wordt vergeleken met die van de werkgever zoals die op de dag van opzegging is, uit een afspraak of uit de wet. Andere lezing: die van de dag waarop de afspraak werd gemaakt.
8. *Een ongeldige verlenging (lid 8).* De grens beschermt de werknemer: hij kan het beding vernietigen (art. 3:40 lid 2), en dan geldt voor hem weer een maand. Andere lezing: het beding blijft en de werkgever krijgt het dubbele, of de termijn wordt ingekort tot zes maanden.
9. *Bij schriftelijke overeenkomst een andere dag (lid 1).* Een cao valt daar niet onder (zie `ArbeidAfwijken.lean`). Andere lezing: wel.
10. *Een contract voor bepaalde tijd.* Loopt de termijn langer door dan het contract, dan eindigt het van rechtswege op zijn laatste dag. Kan het niet tussentijds worden opgezegd, dan is de regelmatige opzegging pas die tegen de laatste dag.
   Is voor het einde opzegging nodig en loopt het contract midden in de maand af, bijvoorbeeld op 15 december, dan is opzeggen tegen die dag goed zolang het eind van de maand na de termijn ervoor ligt en het contract niet tussentijds opzegbaar is. Ligt het eind van de maand na de termijn later dan de laatste dag, dan loopt het contract door tot dat eind (`art7_672_lid1_opzegvereiste`).
   Andere lezing: met de laatste dag is bij overeenkomst "een andere dag" aangewezen, en dan eindigt het op 15 december als de termijn voor die dag om is.
   Is de tijd om en bleef tijdige opzegging uit, dan is het contract voor dezelfde tijd voortgezet, hoogstens een jaar (art. 7:668 lid 5 met lid 4). Dat past `Opzegduur.opDag` zelf toe, zo nodig vaker, en elke voortzetting telt als schakel in de keten van art. 7:668a. Alleen als partijen de gevolgen uitdrukkelijk hebben geregeld, gebeurt dat niet. Het contract loopt dan door zonder nieuwe einddag en is voor beiden op te zeggen met de gewone termijn; zo rekenen ook art. 7:671b lid 9, 7:675 en 7:677 lid 3.
11. *Loon over een termijn (lid 11 en 12).* Een hele kalendermaand is een maandloon; een deel van een maand gaat naar kalenderdagen.
12. *Matigen (lid 12).* De rechter kan verlagen, niet verhogen: was de vergoeding al lager dan de grens, dan blijft zij zoals zij is. "de opzegtermijn, bedoeld in lid 2" is ook bij een opzegging door de werknemer de termijn van de werkgever, en ook na de AOW-leeftijd die van lid 2.
13. *Wanneer lid 11 niet geldt.* Niet bij een terechte opzegging om een dringende reden (art. 7:677 lid 1) en niet bij een opzegging in de proeftijd tegen een dag die ook nog in de proeftijd ligt (art. 7:676 lid 1: "met onmiddellijke ingang"). Wie in de proeftijd opzegt tegen een dag erna, volgt de gewone regels; zie lezing 1 van `OntslagStaandeVoet.lean`. Bij een contract dat niet tussentijds kan worden opgezegd, geldt art. 7:677 lid 4.
   Is er op de dag van de opzegging geen overeenkomst meer, dan valt er niets op te zeggen: er is geen termijn en geen vergoeding. Was zij al beëindigd tegen een andere dag, dan telt het loon hoogstens tot die dag, want langer had zij niet behoren te duren. Een einde op precies de dag waartegen is opgezegd, geldt als dat van deze opzegging zelf; of het is ingevuld, maakt niets uit (`Opzeghandeling.metEinde_gelijk`). Dat een contract los daarvan al tegen diezelfde dag was beëindigd, kan hier niet worden ingevoerd; dan is er geen schade en geen vergoeding.
   Andere lezing: het loon telt door tot de dag van regelmatige opzegging, omdat de tekst alleen daarnaar verwijst.

**Invoer.** Is een contract volgens art. 7:668 lid 4 voortgezet, dan het contract na `Eindegeval.naVoortzetting`. De keten van art. 7:668a mag leeg blijven als het contract alleen is voortgezet: dan volgt zij uit het contract zelf, met de AOW-dag van de werknemer.
Gaat er een ander contract aan vooraf, of geldt iets uit art. 7:668a lid 5 tot en met 11 of 13 tot en met 15 (een cao of regeling, een bestuurder, een beroepsbegeleidende leerweg, een bijbaan voor de achttiende verjaardag, vervanging op een school), of is het een uitzendovereenkomst, dan moet de keten worden ingevuld; anders rekent deze regel met de gewone getallen. Was een overeenkomst al beëindigd, dan dat eerdere einde en niet dat van de opzegging die wordt beoordeeld. Het maandloon. Afspraken over de termijn in maanden; een cao met een termijn in weken past hier niet in. De dag waarop de werknemer de AOW-leeftijd bereikt.
In een faillissement geeft art. 40 van de Faillissementswet eigen regels; die staan hier niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Tegen welke dag (art. 7:672 lid 1) -/

/-- Tegen welke dagen kan worden opgezegd (art. 7:672 lid 1). -/
@[artikel "7:672" 1]
inductive Opzegdagsoort where
  /-- "tegen het einde van de maand" -/
  | eindeMaand
  /-- Een vaste dag van de maand; in een kortere maand de laatste dag. -/
  | dagVanMaand (n : Nat)
  | weekdag (w : Weekdag)
  | elkeDag
  deriving DecidableEq, Repr

/-- De eerste dag vanaf dag `d` waartegen kan worden opgezegd. -/
@[artikel "7:672" 1]
def Opzegdagsoort.eersteVanaf (s : Opzegdagsoort) (d : Dag) : Dag := match s with
  | .eindeMaand => kalendermaandEinde d
  | .dagVanMaand n =>
    let inMaand (x : Datum) : Dag := Datum.nr ⟨x.jaar, x.maand, min n (Kalender.maandLengte x.jaar x.maand)⟩
    let x := Kalender.datumVan d
    if d ≤ inMaand x then inMaand x else inMaand (Datum.plusMaanden ⟨x.jaar, x.maand, 1⟩ 1)
  | .weekdag w => (((List.range 7).map (d + ·)).find? (Kalender.weekdag · == w)).getD d
  | .elkeDag => d

/-- Waaruit een andere dag volgt (art. 7:672 lid 1). -/
@[artikel "7:672" 1]
inductive Opzegdagbron where
  | afspraak (b : Afspraakbron)
  /-- "door het gebruik" -/
  | gebruik
  deriving DecidableEq, Repr

/-- Een andere dag dan het einde van de maand. -/
@[artikel "7:672" 1]
structure Opzegdagafspraak where
  soort : Opzegdagsoort
  bron : Opzegdagbron := .afspraak .schriftelijk
  deriving DecidableEq, Repr

/-- Art. 7:672 lid 1: tegen welke dagen kan worden opgezegd? Alleen "bij schriftelijke overeenkomst of door het gebruik" is dat anders dan het einde van de maand. -/
@[artikel "7:672" 1]
def geldendeOpzegdag : Option Opzegdagafspraak → Opzegdagsoort
  | some a => if a.bron == .gebruik || a.bron == .afspraak .schriftelijk then a.soort else .eindeMaand
  | none => .eindeMaand

/-- **Opzeggen gaat tegen het einde van de maand, tenzij op papier of door het gebruik iets anders geldt.** Mondeling kan geen andere dag worden afgesproken. Staat de 31e in het contract, dan is het in april de 30e. -/
theorem art7_672_lid1_dagen : let e (s : Opzegdagsoort) (d : Datum) := Kalender.datumVan (s.eersteVanaf d.nr); let g (b : Opzegdagbron) := geldendeOpzegdag (some { soort := .dagVanMaand 15, bron := b })
    e .eindeMaand ⟨2026, 2, 1⟩ = ⟨2026, 2, 28⟩ ∧ e .eindeMaand ⟨2028, 2, 29⟩ = ⟨2028, 2, 29⟩ ∧ e (.dagVanMaand 15) ⟨2026, 12, 15⟩ = ⟨2026, 12, 15⟩ ∧ e (.dagVanMaand 15) ⟨2026, 12, 16⟩ = ⟨2027, 1, 15⟩ ∧
    e (.dagVanMaand 31) ⟨2026, 4, 2⟩ = ⟨2026, 4, 30⟩ ∧ e (.dagVanMaand 30) ⟨2026, 1, 31⟩ = ⟨2026, 2, 28⟩ ∧ e (.weekdag .zondag) ⟨2026, 9, 1⟩ = ⟨2026, 9, 6⟩ ∧ e (.weekdag .dinsdag) ⟨2026, 9, 1⟩ = ⟨2026, 9, 1⟩ ∧ e (.weekdag .maandag) ⟨2026, 9, 1⟩ = ⟨2026, 9, 7⟩ ∧ e .elkeDag ⟨2026, 9, 1⟩ = ⟨2026, 9, 1⟩ ∧
    g .gebruik = .dagVanMaand 15 ∧ g (.afspraak .schriftelijk) = .dagVanMaand 15 ∧ g (.afspraak .mondeling) = .eindeMaand ∧ g (.afspraak .cao) = .eindeMaand ∧ geldendeOpzegdag none = .eindeMaand := by decide +kernel

/-! ## Hoelang de arbeidsovereenkomst heeft geduurd (art. 7:672 lid 2 en 10) -/

/-- Waardoor de arbeidsovereenkomst na een einde weer doorloopt (art. 7:672 lid 10). -/
@[artikel "7:672" 10]
inductive Opzegherstel where
  /-- "herstel van de arbeidsovereenkomst ingevolge artikel 682" -/
  | volgens682
  /-- "of artikel 683" -/
  | volgens683
  /-- Partijen sloten zelf een nieuwe overeenkomst. -/
  | zelfAfgesproken
  deriving DecidableEq, Repr

/-- Een arbeidsovereenkomst met alles wat voor haar duur van belang is. -/
@[artikel "7:672" 2, artikel "7:672" 10]
structure Opzegduur where
  /-- De overeenkomst en de vaste contracten ervoor (art. 7:667 lid 4). -/
  einde : Eindegeval
  /-- De keten waarvan zij de laatste is (art. 7:668a), met dezelfde overeenkomst als `laatste`. -/
  keten : Option Ketengeval := none
  /-- Lid 10: eerdere overeenkomsten die zijn hersteld, met de dag vanaf wanneer hun duur telt. -/
  hersteld : List (Opzegherstel × Dag) := []
  /-- Art. 7:668 lid 5: "de gevolgen van de voortzetting" zijn "uitdrukkelijk … geregeld". -/
  gevolgenGeregeld : Bool := false
  /-- Art. 7:668a lid 12: de dag waarop de werknemer de AOW-leeftijd bereikt. Die van `Opzegtermijngeval.aow` wordt hier vanzelf ingevuld. -/
  aow : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:668 lid 5 met lid 4: het contract na hoogstens `n` voortzettingen, zolang de tijd voor dag `op` om is, opzegging nodig was en die niet tijdig is gedaan. Elke voortzetting is een nieuwe schakel in de keten (art. 7:668a), en de vorige schakel eindigde op haar eigen laatste dag. Is het contract daardoor vast geworden, dan houdt het op. -/
@[artikel "7:668" 4, artikel "7:668" 5, artikel "7:668a" 1]
def Opzegduur.voortgezet (op : Dag) : Nat → Opzegduur → Opzegduur
  | 0, o => o
  | n + 1, o => match o.einde.dienst.duur.laatste with
    | none => o
    | some e => if decide (op ≤ e) || !o.einde.opzeggingNodig || o.keten.any (·.omgezetOp.any (· ≤ e)) then o
      else match o.einde.naVoortzetting [] { gevolgenGeregeld := o.gevolgenGeregeld } with
        | none => o
        | some g =>
          let keten : Ketengeval := match o.keten with
            | none => { aowOp := o.aow, eerdere := [{ dienst := { o.einde.dienst with andersGeeindigd := none } }], laatste := { dienst := g.dienst } }
            | some k => { k with eerdere := k.eerdere ++ [{ k.laatste with dienst := { k.laatste.dienst with andersGeeindigd := none } }], laatste := { k.laatste with dienst := g.dienst } }
          Opzegduur.voortgezet op n { o with einde := g, keten := some keten }

/-- Is een contract al eerder voortgezet en is er geen keten ingevuld, dan vormen zijn tijdvakken de keten (art. 7:668a), met de AOW-dag voor lid 12. Een ingevulde keten zonder AOW-dag krijgt die ook. Andere bijzonderheden van art. 7:668a zijn hier niet bekend; dan moet de keten worden ingevuld. -/
@[artikel "7:668" 4, artikel "7:668a" 1, artikel "7:668a" 12]
def Opzegduur.metKeten (o : Opzegduur) : Opzegduur := { o with keten := (o.keten.map fun k => { k with aowOp := k.aowOp.or o.aow }).or (o.einde.oorsprong.map fun _ => { aowOp := o.aow, eerdere := o.einde.eerdereTijdvakken.map fun d => { dienst := d }, laatste := { dienst := o.einde.dienst } }) }

/-- Het contract zoals het op dag `op` na voortzetting is. Elke voortzetting duurt ten minste een dag. -/
@[artikel "7:668" 4, artikel "7:668" 5]
def Opzegduur.opDag (o : Opzegduur) (op : Dag) : Opzegduur := o.metKeten.voortgezet op (op - o.einde.dienst.duur.laatste.getD op)

/-- Is geen opzegging nodig of is de tijd nog niet om, dan valt er niets voort te zetten. Het contract is hier ook niet eerder voortgezet en er is geen keten ingevuld. -/
theorem Opzegduur.opDag_zelf (o : Opzegduur) (op : Dag) (h : o.einde.opzeggingNodig = false ∨ o.einde.dienst.duur.laatste.all (op ≤ ·) = true) (k : o.einde.oorsprong = none) (q : o.keten = none) : o.opDag op = o := by
  have m : o.metKeten = o := by
    obtain ⟨e, c, s, r, a⟩ := o
    simp only at k q
    simp [Opzegduur.metKeten, k, q]
  rw [Opzegduur.opDag, m]
  generalize op - o.einde.dienst.duur.laatste.getD op = n
  cases n with
  | zero => rfl
  | succ n =>
    unfold Opzegduur.voortgezet
    cases hl : o.einde.dienst.duur.laatste with
    | none => rfl
    | some e => rcases h with h | h <;> simp_all

/-- De overeenkomst zoals zij op dag `op` geldt: een tijdelijk contract kan volgens art. 7:668 lid 5 zijn voortgezet, en door art. 7:668a voor onbepaalde tijd zijn gaan gelden. Is de tijd om, was opzegging nodig en is het niet voortgezet, dan loopt het door en kunnen beide partijen het tussentijds opzeggen. -/
@[artikel "7:672" 2, artikel "7:668a" 1]
def Opzegduur.geval (o : Opzegduur) (op : Dag) : Eindegeval :=
  let p := o.opDag op
  let d := (p.keten.map (·.dienstOp op)).getD p.einde.dienst
  { p.einde with dienst := if p.einde.opzeggingNodig && d.duur.laatste.any (· < op) then { d with tussentijds := [.werkgever, .werknemer] } else d }

/-- Art. 7:672 lid 2 en 10 met 7:667 lid 4 en 7:668a lid 4: de dag vanaf wanneer de duur telt voor een opzegging op dag `op`. Dat is de dag van ingang, na een voortzetting die van de oorspronkelijke overeenkomst; alleen na een vast contract (7:667 lid 4) of in een keten (7:668a lid 4) de dag waarop het eerste contract is gesloten. De voorganger volgt uit het contract zoals partijen het sloten, ook als de keten het later vast maakte. -/
@[artikel "7:672" 2, artikel "7:672" 10, artikel "7:667" 4, artikel "7:668a" 4]
def Opzegduur.vanaf (o : Opzegduur) (op : Dag) : Dag :=
  let eigen := if o.einde.onbepaaldeVoorganger.isSome then o.einde.opzegtermijnVanaf else o.einde.gesloten.ingang
  let keten := ((o.opDag op).keten.filter fun k => k.omgezetOp.any (· ≤ op)).bind (·.opzegtermijnVanaf)
  (keten.toList ++ (o.hersteld.filter (·.1 != .zelfAfgesproken)).map (·.2)).foldl min eigen

/-- **Art. 7:672 lid 2**: de opzegtermijn van de werkgever in maanden. -/
@[artikel "7:672" 2]
def art7_672_lid2_maanden (vanaf op : Dag) : Nat :=
  if heeftGeduurd vanaf op 15 then 4 else if heeftGeduurd vanaf op 10 then 3 else if heeftGeduurd vanaf op 5 then 2 else 1

/-- **Elke vijf jaar dienst geeft een maand extra opzegtermijn, tot vier maanden na vijftien jaar.** De nieuwe termijn geldt vanaf de dag waarop de jaren vol zijn, niet de dag ervoor. Wie op 29 februari begon, heeft in een gewoon jaar op 1 maart vijf jaar. -/
theorem art7_672_lid2_grenzen : let m (op : Datum) := art7_672_lid2_maanden (Datum.nr ⟨2021, 1, 1⟩) op.nr; let s (op : Datum) := art7_672_lid2_maanden (Datum.nr ⟨2024, 2, 29⟩) op.nr
    m ⟨2021, 1, 1⟩ = 1 ∧ m ⟨2025, 12, 31⟩ = 1 ∧ m ⟨2026, 1, 1⟩ = 2 ∧ m ⟨2030, 12, 31⟩ = 2 ∧ m ⟨2031, 1, 1⟩ = 3 ∧ m ⟨2035, 12, 31⟩ = 3 ∧ m ⟨2036, 1, 1⟩ = 4 ∧ m ⟨2066, 1, 1⟩ = 4 ∧
    s ⟨2029, 2, 28⟩ = 1 ∧ s ⟨2029, 3, 1⟩ = 2 := by decide +kernel

/-- **Een reeks tijdelijke contracten die vast werd, telt vanaf het eerste contract**, en een tijdelijk contract na een vast contract vanaf het vaste. Voordat de keten een vast contract oplevert, telt alleen het laatste. -/
theorem art7_672_lid2_eersteContract : let k : Ketengeval := vierMaandcontracten 0; let d := k.laatste.dienst; let o : Opzegduur := { einde := { dienst := d }, keten := some k }; let april := Datum.nr ⟨2026, 4, 1⟩
    o.vanaf april = Datum.nr ⟨2026, 1, 1⟩ ∧ (o.geval april).dienst.bepaaldeTijd = false ∧ o.vanaf (april - 1) = april ∧ { o with keten := none }.vanaf april = april ∧
    ({ einde := voorbeeldVastDanTijdelijk .wederzijdsGoedvinden ⟨2026, 2, 1⟩ 0 [] } : Opzegduur).vanaf april = Datum.nr ⟨2016, 2, 10⟩ ∧
    art7_672_lid2_maanden (({ einde := voorbeeldVastDanTijdelijk .wederzijdsGoedvinden ⟨2026, 2, 1⟩ 0 [] } : Opzegduur).vanaf april) april = 3 ∧
    art7_672_lid2_maanden (({ einde := voorbeeldVastDanTijdelijk .ontbonden ⟨2026, 2, 1⟩ 0 [] } : Opzegduur).vanaf april) april = 1 := by decide +kernel

/-- **De jaren tellen vanaf de eerste dag van het dienstverband, niet vanaf de handtekening.** Getekend op 1 december 2020 en begonnen op 1 februari 2021: op 1 januari 2026 is de termijn nog een maand, op 1 februari twee. -/
theorem art7_672_lid2_vanafIngang : let o : Opzegduur := { einde := { dienst := { ingang := Datum.nr ⟨2021, 2, 1⟩, aangegaan := Datum.nr ⟨2020, 12, 1⟩ } } }; let m (op : Datum) := art7_672_lid2_maanden (o.vanaf op.nr) op.nr
    m ⟨2026, 1, 1⟩ = 1 ∧ m ⟨2026, 1, 31⟩ = 1 ∧ m ⟨2026, 2, 1⟩ = 2 ∧ art7_672_lid2_maanden o.einde.dienst.aangegaan (Datum.nr ⟨2026, 1, 1⟩) = 2 := by decide +kernel

/-- **Loopt een contract van vijf jaar stilzwijgend door, dan tellen die vijf jaar mee.** De opzegtermijn is dan twee maanden. Was het een nieuw contract, dan begon de teller opnieuw. -/
theorem art7_672_lid2_naVoortzetting : let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2021, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 12, 31⟩) } }; let door := (g.naVoortzetting [] {}).getD g; let op := Datum.nr ⟨2026, 2, 1⟩
    door.dienst.ingang = Datum.nr ⟨2026, 1, 1⟩ ∧ ({ einde := door } : Opzegduur).vanaf op = Datum.nr ⟨2021, 1, 1⟩ ∧ art7_672_lid2_maanden (({ einde := door } : Opzegduur).vanaf op) op = 2 ∧
    art7_672_lid2_maanden (({ einde := { door with oorsprong := none } } : Opzegduur).vanaf op) op = 1 := by decide +kernel

/-- **Wordt een beschermd tijdelijk contract door de keten vast, dan verliest de werknemer zijn oude jaren niet.** Na een vast contract uit 2016 liep het tijdelijke contract drie keer door, en de vierde periode is vast. De termijn blijft drie maanden. Had de rechter het oude contract ontbonden, dan telde alleen de keten en was het een maand. -/
theorem art7_672_lid2_beschermdEnKeten : let eerst (e : OnbepaaldEinde) := voorbeeldVastDanTijdelijk e ⟨2026, 2, 1⟩ 0 []; let door (g : Eindegeval) := (g.naVoortzetting [] {}).getD voorbeeldJaarcontract; let op := Datum.nr ⟨2028, 12, 1⟩
    let o (e : OnbepaaldEinde) : Opzegduur := let een := eerst e; let twee := door een; let drie := door twee; let vier := door drie
      { einde := vier, keten := some (ketenVan [{ dienst := een.dienst }, { dienst := twee.dienst }, { dienst := drie.dienst }] { dienst := vier.dienst }) }
    ((o .wederzijdsGoedvinden).geval op).dienst.bepaaldeTijd = false ∧ (o .wederzijdsGoedvinden).vanaf op = Datum.nr ⟨2016, 2, 10⟩ ∧ art7_672_lid2_maanden ((o .wederzijdsGoedvinden).vanaf op) op = 3 ∧
    (o .ontbonden).vanaf op = Datum.nr ⟨2026, 2, 1⟩ ∧ art7_672_lid2_maanden ((o .ontbonden).vanaf op) op = 1 := by decide +kernel

/-- **Herstelt de rechter een arbeidsovereenkomst, dan begint de teller niet opnieuw.** Komt iemand terug op een nieuw contract dat partijen zelf sloten, dan wel. -/
theorem art7_672_lid10_herstel (oud nieuw op : Dag) (h : oud ≤ nieuw) : let v (w : Opzegherstel) := ({ einde := { dienst := { ingang := nieuw } }, hersteld := [(w, oud)] } : Opzegduur).vanaf op
    v .volgens682 = oud ∧ v .volgens683 = oud ∧ v .zelfAfgesproken = nieuw := by
  have hm : min nieuw oud = oud := Nat.min_eq_right h
  have a : (Opzegherstel.volgens682 != .zelfAfgesproken) = true := rfl
  have b : (Opzegherstel.volgens683 != .zelfAfgesproken) = true := rfl
  have z (w : Opzegherstel) := Opzegduur.opDag_zelf { einde := { dienst := { ingang := nieuw } }, hersteld := [(w, oud)] } op (.inr rfl) rfl rfl
  simp [Opzegduur.vanaf, z, Eindegeval.gesloten, Eindegeval.onbepaaldeVoorganger, Arbeidscontract.bepaaldeTijd, hm, a, b, List.filter, Option.filter]

/-! ## Andere termijnen afspreken (art. 7:672 lid 3, 4, 7, 8 en 9) -/

/-- Art. 7:672 lid 2 en 3: de wettelijke termijn van de werkgever in maanden. `aow`: de dag waarop de werknemer de AOW-leeftijd bereikt of bereikte. -/
@[artikel "7:672" 2, artikel "7:672" 3]
def werkgeversopzegtermijn (vanaf op : Dag) (aow : Option Dag) : Nat := if aow.any (· ≤ op) then 1 else art7_672_lid2_maanden vanaf op

vereist AlgemeneOuderdomswet art "7a" lid 1 voor werkgeversopzegtermijn omdat "art. 7:672 lid 3: de pensioengerechtigde leeftijd"

/-- Art. 7:672 lid 4: de wettelijke termijn van de werknemer in maanden. -/
@[artikel "7:672" 4]
def werknemersopzegtermijn : Nat := 1

/-- Een afspraak over de opzegtermijn van één van de partijen. -/
@[artikel "7:672" 7, artikel "7:672" 8]
structure Opzegtermijnafspraak where
  bron : Afspraakbron := .schriftelijk
  maanden : Nat
  /-- De werknemer heeft haar vernietigd. -/
  vernietigd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:672 lid 7: geldt een andere termijn voor de werkgever? Korter kan "slechts … bij collectieve arbeidsovereenkomst of bij regeling", langer kan "schriftelijk". -/
@[artikel "7:672" 7]
def Opzegtermijnafspraak.geldigheidWerkgever (a : Opzegtermijnafspraak) (wettelijk : Nat) : Geldigheid :=
  if a.maanden ≤ wettelijk then (Arbeidsdwang.tenNadeleAlleen collectieveBronnen none).beding a.bron (decide (a.maanden < wettelijk))
  else if a.bron == .mondeling then (Gebrek.vorm none).gevolg .meerzijdig else .geldig

/-- Art. 7:672 lid 8 en 9: geldt een andere termijn voor de werknemer? Langer dan een maand mag tot zes maanden, en alleen als de termijn van de werkgever (`werkgever`) ten minste het dubbele is, of, als die in een cao of regeling staat (`collectief`), ten minste even lang. -/
@[artikel "7:672" 8, artikel "7:672" 9]
def Opzegtermijnafspraak.geldigheidWerknemer (a : Opzegtermijnafspraak) (werkgever : Nat) (collectief : Bool) : Geldigheid :=
  if a.bron == .mondeling && a.maanden != werknemersopzegtermijn then (Gebrek.vorm none).gevolg .meerzijdig
  else halfdwingend (decide (werknemersopzegtermijn < a.maanden)) (decide (a.maanden ≤ 6) && (decide (2 * a.maanden ≤ werkgever) || (collectief && decide (a.maanden ≤ werkgever))))

/-- De afspraken over de opzegtermijn. -/
@[artikel "7:672" 7, artikel "7:672" 8, artikel "7:672" 9]
structure Opzegafspraken where
  werkgever : Option Opzegtermijnafspraak := none
  werknemer : Option Opzegtermijnafspraak := none
  deriving DecidableEq, Repr

/-- De afspraak over de termijn van de werkgever, als zij werkt. -/
@[artikel "7:672" 7]
def Opzegafspraken.vanWerkgever (a : Opzegafspraken) (wettelijk : Nat) : Option Opzegtermijnafspraak := a.werkgever.filter fun x => ketenafspraakWerkt (x.geldigheidWerkgever wettelijk) x.vernietigd

/-- Art. 7:672 lid 2, 3, 4 en 7 tot en met 9: de termijn in maanden die geldt voor wie opzegt. `wettelijk`: de wettelijke termijn van de werkgever. -/
@[artikel "7:672" 7, artikel "7:672" 8, artikel "7:672" 9]
def Opzegafspraken.maanden (a : Opzegafspraken) (wettelijk : Nat) (door : Arbeidspartij) : Nat :=
  let werkgever := ((a.vanWerkgever wettelijk).map (·.maanden)).getD wettelijk
  match door with
  | .werkgever => werkgever
  | .werknemer => ((a.werknemer.filter fun x => ketenafspraakWerkt (x.geldigheidWerknemer werkgever ((a.vanWerkgever wettelijk).any (collectieveBronnen.contains ·.bron))) x.vernietigd).map (·.maanden)).getD werknemersopzegtermijn

/-- **Zonder afspraken heeft de werkgever de termijn van lid 2, of een maand na de AOW-leeftijd, en de werknemer altijd een maand.** -/
theorem art7_672_lid3_lid4 (vanaf op : Dag) : let m (aow : Option Dag) (p : Arbeidspartij) := Opzegafspraken.maanden {} (werkgeversopzegtermijn vanaf op aow) p
    m none .werkgever = art7_672_lid2_maanden vanaf op ∧ m (some op) .werkgever = 1 ∧ m (some (op + 1)) .werkgever = art7_672_lid2_maanden vanaf op ∧ m none .werknemer = 1 ∧ m (some op) .werknemer = 1 := by
  have h : ¬ op + 1 ≤ op := Nat.not_succ_le_self op
  simp [Opzegafspraken.maanden, Opzegafspraken.vanWerkgever, werkgeversopzegtermijn, werknemersopzegtermijn, h]

/-- **De werkgever kan zijn opzegtermijn alleen in een cao verkorten, maar op papier altijd verlengen.** Een kortere termijn in het contract kan de werknemer vernietigen; een mondelinge verlenging is nietig. -/
theorem art7_672_lid7 : let g (b : Afspraakbron) (n : Nat) := Opzegtermijnafspraak.geldigheidWerkgever { bron := b, maanden := n } 3; let m (b : Afspraakbron) (n : Nat) := Opzegafspraken.maanden { werkgever := some { bron := b, maanden := n, vernietigd := true } } 3 .werkgever
    g .cao 1 = .geldig ∧ g .bestuursorgaan 1 = .geldig ∧ g .schriftelijk 2 = .vernietigbaar ∧ g .mondeling 2 = .vernietigbaar ∧ g .mondeling 3 = .geldig ∧ g .schriftelijk 4 = .geldig ∧ g .cao 4 = .geldig ∧ g .mondeling 4 = .nietig ∧
    m .cao 1 = 1 ∧ m .schriftelijk 2 = 3 ∧ m .schriftelijk 12 = 12 ∧ m .mondeling 4 = 3 ∧ Opzegafspraken.maanden { werkgever := some { maanden := 2 } } 3 .werkgever = 2 := by decide

/-- **Een langere opzegtermijn voor de werknemer mag tot zes maanden en alleen als de werkgever het dubbele heeft.** Dat dubbele kan ook uit de wet komen: na vijftien jaar dienst is twee maanden voor de werknemer goed. Is het beding ongeldig, dan kan hij het vernietigen en zegt hij op met een maand. Korter mag op papier altijd. -/
theorem art7_672_lid8 : let g (w : Nat) (n : Nat) := Opzegtermijnafspraak.geldigheidWerknemer { maanden := n } w false
    let m (wettelijk : Nat) (wg : Option Nat) (b : Afspraakbron) (n : Nat) (v : Bool) := Opzegafspraken.maanden { werkgever := wg.map fun w => { maanden := w }, werknemer := some { bron := b, maanden := n, vernietigd := v } } wettelijk .werknemer
    g 12 6 = .geldig ∧ g 14 7 = .vernietigbaar ∧ g 11 6 = .vernietigbaar ∧ g 4 2 = .geldig ∧ g 3 2 = .vernietigbaar ∧ g 1 1 = .geldig ∧ g 1 0 = .geldig ∧
    m 1 (some 6) .schriftelijk 3 true = 3 ∧ m 1 (some 5) .schriftelijk 3 true = 1 ∧ m 1 (some 5) .schriftelijk 3 false = 3 ∧ m 4 none .schriftelijk 2 true = 2 ∧ m 3 none .schriftelijk 2 true = 1 ∧ m 1 (some 4) .mondeling 2 false = 1 ∧
    m 1 none .schriftelijk 0 true = 0 ∧ m 1 none .mondeling 0 false = 1 ∧ m 1 (some 14) .schriftelijk 7 true = 1 := by decide

/-- **In een cao hoeft de termijn van de werkgever niet het dubbele te zijn, maar korter dan die van de werknemer mag niet.** Die ruimte is er alleen als de termijn van de werkgever zelf in de cao staat. Boven zes maanden voor de werknemer helpt ook een cao niet. -/
theorem art7_672_lid9 : let m (bw : Afspraakbron) (w n : Nat) := Opzegafspraken.maanden { werkgever := some { bron := bw, maanden := w }, werknemer := some { maanden := n, vernietigd := true } } 1 .werknemer
    m .cao 3 3 = 3 ∧ m .bestuursorgaan 3 3 = 3 ∧ m .cao 2 3 = 1 ∧ m .schriftelijk 3 3 = 1 ∧ m .cao 7 7 = 1 ∧ Opzegafspraken.maanden { werknemer := some { bron := .cao, maanden := 3, vernietigd := true } } 4 .werknemer = 1 := by decide

/-! ## Oproepkrachten (art. 7:672 lid 5) -/

/-- Art. 7:672 lid 5: de opzegtermijn van de werknemer in hele dagen, als de omvang van de arbeid niet is vastgelegd; `none`: die is vastgelegd (art. 7:628a lid 9 onder a), en lid 5 geldt niet. De oproeptermijn van art. 7:628a lid 2 en 4, of altijd vier dagen voor een functie die volgens lid 11 is aangewezen. -/
@[artikel "7:672" 5, artikel "7:628a" 2, artikel "7:628a" 4, artikel "7:628a" 11]
def Werktijdafspraak.opzegdagen (w : Werktijdafspraak) : Option Nat :=
  if w.uren.vast then none else if w.seizoen.any (·.uitgezonderd) then some 4 else some ((min (4 * 1440) w.oproeptermijn + 1439) / 1440)

/-- **Een oproepkracht kan met vier dagen weg, en met een cao soms al na een dag.** Een verkorting die niet mag, kan hij vernietigen, en een langere oproeptermijn bindt hem bij het opzeggen niet. Voor een aangewezen seizoensfunctie blijft het vier dagen, maar voor werk van tien maanden per jaar telt die aanwijzing niet. Wie vaste uren heeft, moet de gewone termijn aanhouden. -/
theorem art7_672_lid5_termijn : let d (uren : Nat) (b : Afspraakbron) (s : Option Seizoensfunctie) := Werktijdafspraak.opzegdagen { termijnbeding := some (uren * 60, b), termijnVernietigd := true, seizoen := s }; let strand : Seizoensfunctie := { maandenPerJaar := 8 }
    Werktijdafspraak.opzegdagen {} = some 4 ∧ d 24 .cao none = some 1 ∧ d 25 .bestuursorgaan none = some 2 ∧ d 23 .cao none = some 4 ∧ d 24 .schriftelijk none = some 4 ∧ d 240 .cao none = some 4 ∧ d 24 .cao (some strand) = some 4 ∧ d 24 .cao (some { strand with maandenPerJaar := 10 }) = some 1 ∧
    Werktijdafspraak.opzegdagen { termijnbeding := some (24 * 60, .schriftelijk) } = some 1 ∧ Werktijdafspraak.opzegdagen { termijnbeding := some (24 * 60 + 1, .cao) } = some 2 ∧ Werktijdafspraak.opzegdagen { uren := .eenAantal (.dagen 7) false } = none ∧ Werktijdafspraak.opzegdagen { uren := .eenAantal (.maanden 12) false } = some 4 := by decide

/-- **Wie vaste uren heeft maar geen loon krijgt als er geen werk is, heeft een oproepovereenkomst, maar geen opzegtermijn van vier dagen.** Art. 7:672 lid 5 noemt alleen de omvang die niet is vastgelegd. -/
theorem art7_672_lid5_nietElkeOproep : let w : Werktijdafspraak := { uren := .eenAantal (.dagen 7) false, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) }
    w.oproep (Datum.nr ⟨2026, 6, 30⟩) = true ∧ w.opzegdagen = none := by decide +kernel

/-! ## Het einde bij regelmatige opzegging (art. 7:672 lid 1 tot en met 10) -/

/-- Art. 7:672 lid 6 en 7:671b lid 9 onder a: "de duur van de periode die aanvangt op" dag `van` "en eindigt op" dag `tot`, in dagen. -/
@[artikel "7:672" 6, artikel "7:671b" 9]
def proceduredagen (van tot : Dag) : Nat := tot + 1 - van

/-- Art. 7:672 lid 6 en 7:671b lid 9 onder a: de laatste dag van de termijn die op dag `vol` zou eindigen, na aftrek van `dagen`, "met dien verstande dat een termijn van ten minste een maand resteert". -/
@[artikel "7:672" 6, artikel "7:671b" 9]
def termijnNaAftrek (op vol : Dag) (dagen : Nat) : Dag := min vol (max (termijnEindeMaanden op 1) (vol - dagen))

/-- Een opzegging waarvoor een termijn moet worden berekend. -/
@[artikel "7:672" 1, artikel "7:672" 2, artikel "7:672" 3, artikel "7:672" 4, artikel "7:672" 5, artikel "7:672" 6]
structure Opzegtermijngeval where
  /-- De dag van de opzegging. -/
  op : Dag
  door : Arbeidspartij
  duur : Opzegduur
  /-- Lid 3: de dag waarop de werknemer de AOW-leeftijd bereikt of bereikte. -/
  aow : Option Dag := none
  /-- Lid 5: wat over de werktijd is afgesproken (art. 7:628a); `none`: vaste uren. -/
  oproep : Option Werktijdafspraak := none
  afspraken : Opzegafspraken := {}
  /-- Lid 1: een andere dag dan het einde van de maand. -/
  dag : Option Opzegdagafspraak := none
  /-- Lid 6: de toestemming van het UWV of de commissie. -/
  toestemming : Option Toestemmingsbeslissing := none
  /-- Lid 6: de grond waarop de werkgever opzegt; `none`: hij steunt niet op een grond van art. 7:669 lid 3. Zonder grond gaat er niets van de termijn af. -/
  grond : Option RedelijkeOntslaggrond := none
  deriving DecidableEq, Repr

/-- De duur, met de AOW-dag van de werknemer erbij: die beslist ook hoe lang een keten mag zijn (art. 7:668a lid 12). -/
@[artikel "7:668a" 12, artikel "7:672" 3]
def Opzegtermijngeval.duurMetAow (g : Opzegtermijngeval) : Opzegduur := { g.duur with aow := g.aow.or g.duur.aow }

/-- De wettelijke termijn van de werkgever op de dag van deze opzegging. -/
@[artikel "7:672" 2, artikel "7:672" 3]
def Opzegtermijngeval.wettelijk (g : Opzegtermijngeval) : Nat := werkgeversopzegtermijn (g.duurMetAow.vanaf g.op) g.op g.aow

/-- Art. 7:672 lid 5: zegt een werknemer op van wie de arbeidsomvang niet vastligt? Dan zijn termijn in dagen. -/
@[artikel "7:672" 5]
def Opzegtermijngeval.oproepkracht (g : Opzegtermijngeval) : Option Nat := if g.door == .werknemer then g.oproep.bind (·.opzegdagen) else none

/-- Art. 7:672 lid 2 tot en met 5 en 7 tot en met 9: de laatste dag van de termijn, voor de aftrek van lid 6. -/
@[artikel "7:672" 2, artikel "7:672" 3, artikel "7:672" 4, artikel "7:672" 5]
def Opzegtermijngeval.termijnTot (g : Opzegtermijngeval) : Dag := match g.oproepkracht with
  | some dagen => g.op + dagen
  | none => termijnEindeMaanden g.op (g.afspraken.maanden g.wettelijk g.door)

/-- Art. 7:672 lid 6: hoeveel dagen gaan er van de termijn van de werkgever af? Alleen als de toestemming is verleend en de opzegging erop steunt. -/
@[artikel "7:672" 6]
def Opzegtermijngeval.aftrek (g : Opzegtermijngeval) : Nat := match g.door, g.toestemming with
  | .werkgever, some b => if b.draagt g.op g.grond then proceduredagen b.verzoek.volledigOntvangen b.dagtekening else 0
  | _, _ => 0

/-- De laatste dag van het dienstverband bij opzegging op dag `g.op` met de juiste termijn, als daarvan `aftrek` dagen af gaan. `none`: de overeenkomst kan niet tussentijds worden opgezegd en haar einde is nog niet bekend. -/
@[artikel "7:672" 1, artikel "7:672" 5, artikel "7:672" 6, artikel "7:671b" 9]
def Opzegtermijngeval.regelmatigEindeNa (g : Opzegtermijngeval) (aftrek : Nat) : Option Dag :=
  let termijn := termijnNaAftrek g.op g.termijnTot aftrek
  let dag := if g.oproepkracht.isSome then termijn else (geldendeOpzegdag g.dag).eersteVanaf termijn
  let e := g.duurMetAow.geval g.op
  if e.dienst.opzegbaarTegen dag then some (min dag ((if e.opzeggingNodig then none else e.dienst.duur.laatste).getD dag)) else e.dienst.duur.laatste

/-- **Art. 7:672**: de laatste dag van het dienstverband als op dag `g.op` regelmatig wordt opgezegd. Hiermee rekenen ook art. 7:671b lid 9, 7:677 lid 3 en 5, 7:680a en 7:686a. -/
@[artikel "7:672" 1, artikel "7:672" 2, artikel "7:672" 6, artikel "7:672" 11]
def Opzegtermijngeval.regelmatigEinde (g : Opzegtermijngeval) : Option Dag := g.regelmatigEindeNa g.aftrek

/-- Een vast contract vanaf dag `ingang`, opgezegd op dag `op`. -/
def voorbeeldOpzegging (door : Arbeidspartij) (ingang op : Datum) : Opzegtermijngeval := { op := op.nr, door := door, duur := { einde := { dienst := { ingang := ingang.nr } } } }

/-- **Eerst de maand, dan het einde van de maand.** Wie op 15 januari opzegt met een maand, is op 28 februari vrij; wie op 31 januari opzegt ook. Op 1 februari opzeggen kost een maand extra. Na tien jaar dienst heeft de werkgever drie maanden nodig en de werknemer nog steeds een. -/
theorem art7_672_regelmatigEinde : let e (p : Arbeidspartij) (op : Datum) := (voorbeeldOpzegging p ⟨2016, 1, 1⟩ op).regelmatigEinde.map Kalender.datumVan
    e .werknemer ⟨2026, 1, 15⟩ = some ⟨2026, 2, 28⟩ ∧ e .werknemer ⟨2026, 1, 31⟩ = some ⟨2026, 2, 28⟩ ∧ e .werknemer ⟨2026, 2, 1⟩ = some ⟨2026, 3, 31⟩ ∧ e .werknemer ⟨2026, 2, 28⟩ = some ⟨2026, 3, 31⟩ ∧
    e .werkgever ⟨2026, 1, 15⟩ = some ⟨2026, 4, 30⟩ ∧ e .werkgever ⟨2025, 12, 31⟩ = some ⟨2026, 2, 28⟩ ∧ e .werkgever ⟨2026, 1, 31⟩ = some ⟨2026, 4, 30⟩ := by decide +kernel

/-- **Na de AOW-leeftijd kan de werkgever met een maand opzeggen, een andere opzegdag geldt ook voor hem, en een oproepkracht hoeft niet tot het einde van de maand te wachten.** Zegt de werkgever een oproepkracht op, dan gelden de gewone termijn en het einde van de maand. Een langere termijn op papier helpt de werkgever van een oproepkracht niet. -/
theorem art7_672_lid1_lid3_lid5 : let g (p : Arbeidspartij) := voorbeeldOpzegging p ⟨2016, 1, 1⟩ ⟨2026, 1, 15⟩; let e (g : Opzegtermijngeval) := g.regelmatigEinde.map Kalender.datumVan
    e { g .werkgever with aow := some (Datum.nr ⟨2026, 1, 15⟩) } = some ⟨2026, 2, 28⟩ ∧ e { g .werkgever with aow := some (Datum.nr ⟨2026, 1, 16⟩) } = some ⟨2026, 4, 30⟩ ∧ e { g .werkgever with dag := some { soort := .dagVanMaand 15 } } = some ⟨2026, 4, 15⟩ ∧
    e { g .werknemer with oproep := some {} } = some ⟨2026, 1, 19⟩ ∧ e { g .werknemer with oproep := some { uren := .eenAantal (.dagen 7) false } } = some ⟨2026, 2, 28⟩ ∧ e { g .werkgever with oproep := some {} } = some ⟨2026, 4, 30⟩ ∧
    e { g .werknemer with oproep := some {}, afspraken := { werkgever := some { maanden := 4 }, werknemer := some { maanden := 2 } } } = some ⟨2026, 1, 19⟩ ∧ e { g .werknemer with afspraken := { werkgever := some { maanden := 4 }, werknemer := some { maanden := 2 } } } = some ⟨2026, 3, 31⟩ := by decide +kernel

/-- **De tijd die de procedure bij het UWV kostte, gaat van de termijn af, maar er blijft minstens een maand over.** Een termijn van een maand of korter wordt niet langer of korter. -/
theorem art7_672_lid6_minstensEenMaand (op vol : Dag) (n : Nat) : (termijnEindeMaanden op 1 ≤ vol → termijnEindeMaanden op 1 ≤ termijnNaAftrek op vol n) ∧ termijnNaAftrek op vol n ≤ vol ∧ termijnNaAftrek op vol 0 = vol ∧
    (vol ≤ termijnEindeMaanden op 1 → termijnNaAftrek op vol n = vol) ∧ (termijnEindeMaanden op 1 + n ≤ vol → termijnNaAftrek op vol n = vol - n) := by
  simp only [termijnNaAftrek]
  generalize termijnEindeMaanden op 1 = m
  refine ⟨fun h => ?_, Nat.min_le_left .., ?_, fun h => ?_, fun h => ?_⟩
  · exact Nat.le_min.2 ⟨h, Nat.le_max_left ..⟩
  · exact Nat.min_eq_left (Nat.le_max_right ..)
  · exact Nat.min_eq_left (Nat.le_trans h (Nat.le_max_left ..))
  · have a : m ≤ vol - n := Nat.le_sub_of_add_le h
    rw [Nat.max_eq_right a]; exact Nat.min_eq_right (Nat.sub_le ..)

/-- Een opzegging door de werkgever op dag `op` na vijftien jaar dienst, met toestemming op een volledig verzoek van dag `volledig`, gedagtekend op dag `besloten`. -/
def voorbeeldMetToestemming (volledig besloten op : Datum) : Opzegtermijngeval :=
  { voorbeeldOpzegging .werkgever ⟨2011, 1, 1⟩ op with toestemming := some { verzoek := { voorbeeldVerzoek with volledigOntvangen := volledig.nr }, dagtekening := besloten.nr }, grond := some .a }

/-- **De proceduretijd gaat eraf voordat naar het einde van de maand wordt gekeken.** Bij opzegging op 2 september 2026 met vier maanden loopt de termijn tot en met 2 januari 2027. Het UWV deed er van 10 juli tot en met 1 september over, 54 dagen; dan eindigt hij op 9 november en de overeenkomst op 30 november. Duurde de procedure erg lang, dan blijft een maand over en wordt het 31 oktober.
Een kort traject van één of twee dagen scheelt net wel of net geen maand: beide dagen van de periode tellen mee. -/
theorem art7_672_lid6_volgorde : let e (g : Opzegtermijngeval) := g.regelmatigEinde.map Kalender.datumVan; let g := voorbeeldMetToestemming ⟨2026, 7, 10⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩
    g.aftrek = 54 ∧ e g = some ⟨2026, 11, 30⟩ ∧ e { g with toestemming := none } = some ⟨2027, 1, 31⟩ ∧ e (voorbeeldMetToestemming ⟨2026, 1, 1⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩) = some ⟨2026, 10, 31⟩ ∧
    e (voorbeeldMetToestemming ⟨2026, 9, 1⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩) = some ⟨2027, 1, 31⟩ ∧ e (voorbeeldMetToestemming ⟨2026, 8, 31⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩) = some ⟨2026, 12, 31⟩ := by decide +kernel

/-- **Zonder geldige toestemming gaat er niets af**: niet als zij is geweigerd, niet als de vier weken voorbij zijn, en niet als de werknemer zelf opzegt. -/
theorem art7_672_lid6_alleenVerleend : let g := voorbeeldMetToestemming ⟨2026, 7, 10⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 29⟩
    g.aftrek = 54 ∧ { g with op := g.op + 1 }.aftrek = 0 ∧ { g with toestemming := g.toestemming.map fun (b : Toestemmingsbeslissing) => { b with verleend := false } }.aftrek = 0 ∧ { g with door := .werknemer }.aftrek = 0 := by decide +kernel

/-- **Wie toestemming heeft voor een reorganisatie en om iets anders opzegt, krijgt geen kortere termijn.** De opzegging steunt dan niet op die toestemming. -/
theorem art7_672_lid6_zelfdeGrond (grond : RedelijkeOntslaggrond) (h : grond ≠ .a) : let g := voorbeeldMetToestemming ⟨2026, 7, 10⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩
    g.aftrek = 54 ∧ { g with grond := some grond }.aftrek = 0 ∧ { g with grond := none }.aftrek = 0 := by
  cases grond <;> first | exact absurd rfl h | decide +kernel

/-- **Een tijdelijk contract loopt door opzeggen nooit langer door dan zijn laatste dag.** Kan het tussentijds worden opgezegd, dan telt de gewone termijn; kan dat niet, dan is het de laatste dag. Loopt het tot het einde van een project, dan is er zonder zo'n afspraak geen dag te noemen. Is een vast contract ingeruild voor een tijdelijk contract, dan kan het wel langer doorlopen. -/
theorem art7_672_bepaaldeTijd : let d (t : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 15⟩), tussentijds := t }; let beide : List Arbeidspartij := [.werkgever, .werknemer]
    let e (d : Arbeidscontract) (op : Datum) := ({ op := op.nr, door := .werkgever, duur := { einde := { dienst := d } } } : Opzegtermijngeval).regelmatigEinde.map Kalender.datumVan
    e (d beide) ⟨2026, 6, 10⟩ = some ⟨2026, 7, 31⟩ ∧ e (d beide) ⟨2026, 11, 20⟩ = some ⟨2026, 12, 15⟩ ∧ e (d []) ⟨2026, 6, 10⟩ = some ⟨2026, 12, 15⟩ ∧ e { d [] with duur := .nietKalender true none } ⟨2026, 6, 10⟩ = none ∧
    e { d beide with duur := .nietKalender true none } ⟨2026, 6, 10⟩ = some ⟨2026, 7, 31⟩ ∧
    ({ op := Datum.nr ⟨2026, 11, 20⟩, door := .werkgever, duur := { einde := voorbeeldVastDanTijdelijk .wederzijdsGoedvinden ⟨2026, 2, 1⟩ 0 [] } } : Opzegtermijngeval).regelmatigEinde = some (Datum.nr ⟨2027, 2, 28⟩) := by decide +kernel

/-- **Loopt een contract met opzegvereiste af op 15 december, dan is opzeggen op tijd tegen die dag genoeg; wie pas in november opzegt, zit tot het eind van het jaar vast.** -/
theorem art7_672_lid1_opzegvereiste : let d : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 15⟩) }
    let e (op : Datum) := ({ op := op.nr, door := .werkgever, duur := { einde := { dienst := d, vereiste := { schriftelijkBepaald := true } } } } : Opzegtermijngeval).regelmatigEinde.map Kalender.datumVan
    e ⟨2026, 6, 10⟩ = some ⟨2026, 12, 15⟩ ∧ e ⟨2026, 10, 31⟩ = some ⟨2026, 12, 15⟩ ∧ e ⟨2026, 11, 1⟩ = some ⟨2026, 12, 31⟩ ∧ e ⟨2026, 11, 20⟩ = some ⟨2026, 12, 31⟩ := by decide +kernel

/-- **De dag van de opzegging beslist of de keten al iets heeft veranderd.** Een contract dat op 1 november 2026 door de 36 maanden vast wordt, telt bij een opzegging op 31 oktober nog alleen zelf mee, en een dag later vanaf het eerste contract. -/
theorem art7_672_lid2_dagVanOpzegging : let een := schakelVan ⟨2023, 11, 1⟩ ⟨2025, 10, 31⟩; let twee := schakelVan ⟨2025, 11, 1⟩ ⟨2027, 10, 31⟩; let o : Opzegduur := { einde := { dienst := twee.dienst }, keten := some (ketenVan [een] twee) }; let op := Datum.nr ⟨2026, 10, 31⟩
    o.vanaf op = Datum.nr ⟨2025, 11, 1⟩ ∧ (o.geval op).dienst.bepaaldeTijd = true ∧ o.vanaf (op + 1) = Datum.nr ⟨2023, 11, 1⟩ ∧ (o.geval (op + 1)).dienst.bepaaldeTijd = false := by decide +kernel

/-! ## Te vroeg opzeggen (art. 7:672 lid 11 en 12) -/

/-- Het "in geld vastgestelde loon": wat van het loon volgens art. 7:617 lid 1 in geld is, in centen per maand. -/
@[artikel "7:672" 11, artikel "7:672" 12, artikel "7:617" 1]
def inGeldVastgesteld (loon : List (Loonvorm × Nat)) : Nat := ((loon.filter (·.1 == .geld)).map (·.2)).sum

/-- In hoeveel delen een cent hier wordt verdeeld, zodat een dag van elke maand een heel getal is: 28 × 29 × 15 × 31. -/
@[artikel "7:672" 11]
def loonnoemer : Nat := 377580

/-- Dag `van` tot en met dag `tot` in maanden, in delen van `loonnoemer`: elke dag telt als een deel van haar eigen maand. -/
@[artikel "7:672" 11]
def maanddelen (van tot : Dag) : Nat := ((List.range (tot + 1 - van)).map fun k => let x := Kalender.datumVan (van + k); loonnoemer / Kalender.maandLengte x.jaar x.maand).sum

/-- Het loon van dag `van` tot en met dag `tot`, in delen van een cent, bij dit maandloon in centen. -/
@[artikel "7:672" 11, artikel "7:671b" 10, artikel "7:671c" 3]
def geldloonOver (maandloon : Nat) (van tot : Dag) : Nat := maandloon * maanddelen van tot

/-- **Een hele maand is een maandloon, hoeveel dagen die ook heeft, en een halve april de helft.** De auto van de zaak en kost en inwoning tellen niet mee. -/
theorem geldloonOver_maanden : let d (m t : Nat) := Datum.nr ⟨2026, m, t⟩
    maanddelen (d 2 1) (d 2 28) = loonnoemer ∧ maanddelen (Datum.nr ⟨2028, 2, 1⟩) (Datum.nr ⟨2028, 2, 29⟩) = loonnoemer ∧ maanddelen (d 3 1) (d 4 30) = 2 * loonnoemer ∧ 2 * maanddelen (d 4 16) (d 4 30) = loonnoemer ∧ maanddelen (d 5 1) (d 4 30) = 0 ∧
    inGeldVastgesteld [(.geld, 300000), (.diensten .kost true, 50000), (.geld, 20000), (.ander, 60000)] = 320000 := by decide +kernel

/-- Een opzegging tegen een bepaalde dag. -/
@[artikel "7:672" 11]
structure Opzeghandeling where
  geval : Opzegtermijngeval
  /-- De dag waartegen wordt opgezegd: de laatste dag van het dienstverband. -/
  tegen : Dag
  /-- Een opzegging om een dringende reden (art. 7:677 lid 1). -/
  staandeVoet : Option OpzeggingOpStaandeVoet := none
  /-- De laatste dag van de proeftijd (art. 7:676 lid 1). -/
  proeftijdTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Het contract zonder een einde op dag `tegen`. -/
@[artikel "7:672" 11]
def Arbeidscontract.zonderEindeOp (d : Arbeidscontract) (tegen : Dag) : Arbeidscontract := if d.andersGeeindigd == some tegen then { d with andersGeeindigd := none } else d

/-- Het contract en de keten zonder een einde op dag `tegen`. -/
@[artikel "7:672" 11]
def Opzegduur.zonderEindeOp (o : Opzegduur) (tegen : Dag) : Opzegduur := { o with
  einde := { o.einde with dienst := o.einde.dienst.zonderEindeOp tegen, opgezegdOp := if o.einde.dienst.andersGeeindigd == some tegen then none else o.einde.opgezegdOp }
  keten := o.keten.map fun k => { k with laatste := { k.laatste with dienst := k.laatste.dienst.zonderEindeOp tegen } } }

/-- De overeenkomst zoals zij voor deze opzegging was: zonder het einde dat de opzegging zelf teweegbrengt. -/
@[artikel "7:672" 11, artikel "7:677" 3, artikel "7:677" 4]
def Opzeghandeling.ervoor (h : Opzeghandeling) : Opzegtermijngeval := { h.geval with duur := h.geval.duur.zonderEindeOp h.tegen }

/-- Is er op de dag van de opzegging geen overeenkomst meer? -/
@[artikel "7:672" 11, artikel "7:667" 1]
def Opzeghandeling.zonderOvereenkomst (h : Opzeghandeling) : Bool := ((h.ervoor.duurMetAow.geval h.geval.op).geeindigdVoor h.geval.op).isSome

/-- Hoeft de opzegger geen termijn in acht te nemen? Om een dringende reden "onverwijld", in de proeftijd "met onmiddellijke ingang" (ook de dag waartegen hij opzegt, ligt dan in de proeftijd), en ook niet als er geen overeenkomst meer is om op te zeggen. -/
@[artikel "7:677" 1, artikel "7:676" 1, artikel "7:672" 11]
def Opzeghandeling.zonderTermijn (h : Opzeghandeling) : Bool := h.staandeVoet.any (·.terecht) || (tijdensProeftijd h.proeftijdTot h.geval.op && tijdensProeftijd h.proeftijdTot h.tegen) || h.zonderOvereenkomst

/-- Art. 7:672 lid 11: tot en met welke dag had de overeenkomst nog "behoren voort te duren"? Niet langer dan tot een dag waartegen zij al was beëindigd. `none`: er is niet te vroeg opgezegd, of lid 11 geldt niet. -/
@[artikel "7:672" 11]
def Opzeghandeling.teVroegVoor (h : Opzeghandeling) : Option Dag :=
  let d := (h.ervoor.duurMetAow.geval h.geval.op).dienst
  if h.zonderTermijn || !d.opzegbaarTegen h.tegen then none else (h.ervoor.regelmatigEinde.map (d.tenLaatste h.tegen)).filter (h.tegen < ·)

/-- **Art. 7:672 lid 11**: de vergoeding die de opzegger aan de ander verschuldigd is, in delen van een cent. -/
@[artikel "7:672" 11]
def Opzeghandeling.vergoeding (h : Opzeghandeling) (maandloon : Nat) : Nat := match h.teVroegVoor with
  | some e => geldloonOver maandloon (h.tegen + 1) e
  | none => 0

/-- Wat na matiging overblijft: wat de rechter billijk vindt, maar niet minder dan de grens van de wet en nooit meer dan de vergoeding zelf. -/
@[artikel "7:672" 12]
def gematigdTot (vergoeding bodem billijk : Nat) : Nat := min vergoeding (max bodem billijk)

/-- Art. 7:672 lid 12: de grens: het loon "over de opzegtermijn, bedoeld in lid 2, noch minder dan … voor drie maanden", in delen van een cent. -/
@[artikel "7:672" 12]
def Opzeghandeling.bodem (h : Opzeghandeling) (maandloon : Nat) : Nat := maandloon * loonnoemer * max 3 (art7_672_lid2_maanden (h.ervoor.duurMetAow.vanaf h.geval.op) h.geval.op)

/-- Art. 7:672 lid 11 en 12: wat de opzegger betaalt. `billijk`: wat de kantonrechter met het oog op de omstandigheden billijk vindt; `none`: hij matigt niet. -/
@[artikel "7:672" 11, artikel "7:672" 12]
def Opzeghandeling.teBetalen (h : Opzeghandeling) (maandloon : Nat) (billijk : Option Nat) : Nat := (billijk.map (gematigdTot (h.vergoeding maandloon) (h.bodem maandloon))).getD (h.vergoeding maandloon)

/-- **Wie te vroeg vertrekt of ontslaat, betaalt het loon tot de juiste dag.** De werkgever had tot en met 30 april moeten wachten en zegt op tegen 28 februari: twee maanden loon. Een werknemer die per direct weggaat, betaalt ook. Wie op tijd opzegt, een geldige dringende reden heeft of in de proeftijd opzegt tegen een dag in de proeftijd, betaalt niets; tegen een dag erna wel.
Kan een tijdelijk contract niet tussentijds worden opgezegd, dan geldt niet dit lid maar art. 7:677 lid 4. -/
theorem art7_672_lid11 : let g (p : Arbeidspartij) := voorbeeldOpzegging p ⟨2016, 1, 1⟩ ⟨2026, 1, 15⟩; let v (h : Opzeghandeling) := h.vergoeding 300000; let feb := Datum.nr ⟨2026, 2, 28⟩; let apr := Datum.nr ⟨2026, 4, 30⟩
    v { geval := g .werkgever, tegen := feb } = 600000 * loonnoemer ∧ v { geval := g .werkgever, tegen := apr } = 0 ∧ ({ geval := g .werkgever, tegen := apr } : Opzeghandeling).teVroegVoor = none ∧ v { geval := g .werkgever, tegen := apr + 1 } = 0 ∧ v { geval := g .werkgever, tegen := apr - 1 } = 10000 * loonnoemer ∧
    v { geval := g .werknemer, tegen := feb } = 0 ∧ v { geval := g .werknemer, tegen := Datum.nr ⟨2026, 1, 31⟩ } = 300000 * loonnoemer ∧ v { geval := g .werkgever, tegen := feb, staandeVoet := some ⟨true, true, true⟩ } = 0 ∧
    v { geval := g .werkgever, tegen := feb, staandeVoet := some ⟨false, true, true⟩ } = 600000 * loonnoemer ∧ v { geval := g .werkgever, tegen := Datum.nr ⟨2026, 1, 15⟩, proeftijdTot := some (Datum.nr ⟨2026, 1, 15⟩) } = 0 ∧ v { geval := g .werkgever, tegen := feb, proeftijdTot := some feb } = 0 ∧ v { geval := g .werkgever, tegen := feb, proeftijdTot := some (feb - 1) } = 600000 * loonnoemer ∧ v { geval := g .werkgever, tegen := feb, proeftijdTot := some (Datum.nr ⟨2026, 1, 14⟩) } = 600000 * loonnoemer ∧
    v { geval := { g .werkgever with duur := { einde := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet apr } } } }, tegen := feb } = 0 := by decide +kernel

/-- **Is het contract al voorbij, dan kost een opzegging niets.** Eindigde het op 14 januari, dan is er op 15 januari niets meer op te zeggen. Op de laatste dag zelf kan het nog. Een verstreken jaarcontract dat nog moest worden opgezegd, is voor een jaar voortgezet: dan is er wel een overeenkomst, maar geldt niet dit lid maar art. 7:677 lid 4. Hadden partijen de gevolgen geregeld, dan telt de termijn. -/
theorem art7_672_lid11_geenOvereenkomst (m : Nat) (h : Opzeghandeling) (k : h.zonderOvereenkomst = true) : h.zonderTermijn = true ∧ h.vergoeding m = 0 ∧ (∀ b, h.teBetalen m b = 0) ∧
    (let op := Datum.nr ⟨2026, 1, 15⟩; let z (d : Arbeidscontract) (nodig : Bool) (geregeld : Bool := false) := ({ geval := { op := op, door := .werkgever, duur := { einde := { dienst := d, vereiste := { schriftelijkBepaald := nodig } }, gevolgenGeregeld := geregeld } }, tegen := op } : Opzeghandeling); let vast (e : Dag) : Arbeidscontract := { ingang := 1, andersGeeindigd := some e }; let jaar : Arbeidscontract := { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 12, 31⟩) }
      (z (vast (op - 1)) false).zonderOvereenkomst = true ∧ (z (vast op) false).zonderOvereenkomst = false ∧ (z jaar false).zonderOvereenkomst = true ∧ (z jaar true).zonderOvereenkomst = false ∧ (z jaar true).teVroegVoor = none ∧ (z jaar true true).teVroegVoor = some (Datum.nr ⟨2026, 2, 28⟩)) := by
  have t : h.zonderTermijn = true := by simp [Opzeghandeling.zonderTermijn, k]
  have v : h.vergoeding m = 0 := by simp [Opzeghandeling.vergoeding, Opzeghandeling.teVroegVoor, t]
  refine ⟨t, v, fun b => ?_, by decide +kernel⟩
  cases b <;> simp [Opzeghandeling.teBetalen, v, gematigdTot]

/-- Dezelfde opzegging, met haar eigen einde al ingevuld. -/
@[artikel "7:672" 11]
def Opzeghandeling.metEinde (h : Opzeghandeling) : Opzeghandeling := { h with geval := { h.geval with duur := { h.geval.duur with
  einde := { h.geval.duur.einde with dienst := { h.geval.duur.einde.dienst with andersGeeindigd := some h.tegen }, opgezegdOp := some h.geval.op }
  keten := h.geval.duur.keten.map fun k => { k with laatste := { k.laatste with dienst := { k.laatste.dienst with andersGeeindigd := some h.tegen } } } } } }

/-- **Of de gebruiker het einde van de opzegging zelf al invult, maakt voor de vergoeding niets uit.** Dat geldt voor elk contract dat nog niet was beëindigd. -/
theorem Opzeghandeling.metEinde_gelijk (h : Opzeghandeling) (a : h.geval.duur.einde.dienst.andersGeeindigd = none) (b : h.geval.duur.einde.opgezegdOp = none) (k : ∀ x, h.geval.duur.keten = some x → x.laatste.dienst.andersGeeindigd = none) :
    h.metEinde.ervoor = h.ervoor ∧ (∀ m, h.metEinde.vergoeding m = h.vergoeding m) ∧ ∀ m r, h.metEinde.teBetalen m r = h.teBetalen m r := by
  have c (d : Arbeidscontract) (t : Dag) (q : d.andersGeeindigd = none) : ({ d with andersGeeindigd := some t } : Arbeidscontract).zonderEindeOp t = d.zonderEindeOp t := by
    obtain ⟨i, ag, du, tu, an, w⟩ := d
    simp only at q
    subst q
    simp [Arbeidscontract.zonderEindeOp]
  have e : h.metEinde.ervoor = h.ervoor := by
    simp only [Opzeghandeling.ervoor, Opzeghandeling.metEinde, Opzegduur.zonderEindeOp, c _ _ a, a, b]
    cases q : h.geval.duur.keten with
    | none => simp
    | some x => simp [c _ _ (k x q)]
  have t : h.metEinde.teVroegVoor = h.teVroegVoor := by
    simp only [Opzeghandeling.teVroegVoor, Opzeghandeling.zonderTermijn, Opzeghandeling.zonderOvereenkomst, e]; rfl
  have v (m : Nat) : h.metEinde.vergoeding m = h.vergoeding m := by simp only [Opzeghandeling.vergoeding, t]; rfl
  refine ⟨e, v, fun m r => ?_⟩
  simp only [Opzeghandeling.teBetalen, v, Opzeghandeling.bodem, e]; rfl

/-- **Niemand hoeft uit te rekenen of een verstreken contract is voortgezet.** Een jaarcontract over 2024 met opzegvereiste is in maart 2026 twee keer voortgezet en loopt tot en met 31 december. In 2027 is het vast geworden, en de opzegtermijn telt vanaf 2024. Zijn de gevolgen geregeld, dan gebeurt dat niet. -/
theorem Opzegduur.opDag_voortgezet : let o (r : Bool) : Opzegduur := { einde := { dienst := { ingang := Datum.nr ⟨2024, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2024, 12, 31⟩) }, vereiste := { schriftelijkBepaald := true } }, gevolgenGeregeld := r }
    let d (r : Bool) (op : Datum) := ((o r).geval op.nr).dienst.duur
    d false ⟨2024, 12, 31⟩ = .totEnMet (Datum.nr ⟨2024, 12, 31⟩) ∧ d false ⟨2025, 1, 1⟩ = .totEnMet (Datum.nr ⟨2025, 12, 31⟩) ∧ d false ⟨2026, 3, 15⟩ = .totEnMet (Datum.nr ⟨2026, 12, 31⟩) ∧ d false ⟨2027, 1, 15⟩ = .onbepaald ∧ d false ⟨2030, 1, 15⟩ = .onbepaald ∧
    (o false).vanaf (Datum.nr ⟨2030, 1, 15⟩) = Datum.nr ⟨2024, 1, 1⟩ ∧ d true ⟨2026, 3, 15⟩ = .totEnMet (Datum.nr ⟨2024, 12, 31⟩) ∧ ((o false).opDag (Datum.nr ⟨2030, 1, 15⟩)).keten.map (·.eerdere.length) = some 3 := by decide +kernel

/-- **Een late opzegging breekt de keten niet.** Het jaarcontract over 2024 is niet op tijd opgezegd en liep telkens een jaar door. Wordt het op 15 januari 2027 opgezegd tegen 28 februari, dan is het op 1 februari toch al vast, sinds 1 januari. Een tijdige opzegging in 2024 voorkomt dat. -/
theorem Opzegduur.opDag_lateOpzegging : let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2024, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2024, 12, 31⟩) }, vereiste := { schriftelijkBepaald := true } }; let op := Datum.nr ⟨2027, 2, 1⟩
    let o (verklaard : Datum) : Opzegduur := { einde := g.beeindigd (.tegen (Datum.nr ⟨2027, 2, 28⟩)) (some verklaard.nr) }; let laat := o ⟨2027, 1, 15⟩; let k : Ketengeval := { laatste := { dienst := laat.einde.dienst } }
    (laat.geval op).dienst.duur = .onbepaald ∧ (laat.opDag op).keten.bind (·.omgezetOp) = some (Datum.nr ⟨2027, 1, 1⟩) ∧ (laat.geval op).vaststaandEinde = some (Datum.nr ⟨2027, 2, 28⟩) ∧ ({ laat with keten := some k }.opDag op).keten.bind (·.omgezetOp) = some (Datum.nr ⟨2027, 1, 1⟩) ∧
    ((o ⟨2024, 12, 1⟩).geval op).dienst.duur = .totEnMet (Datum.nr ⟨2024, 12, 31⟩) := by decide +kernel

/-- **Ook wie een al voortgezet contract invoert, hoeft de keten niet uit te schrijven**, zolang er geen ander contract aan voorafging en er geen uitzondering van art. 7:668a geldt. Het jaarcontract over 2024 liep drie keer door. In het vierde tijdvak is het vast; in het derde nog niet, maar na afloop daarvan wel. -/
theorem Opzegduur.metKeten_oorsprong : let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2024, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2024, 12, 31⟩) }, vereiste := { schriftelijkBepaald := true } }; let door (g : Eindegeval) := (g.naVoortzetting [] {}).getD g
    let d (g : Eindegeval) (op : Datum) := (({ einde := g } : Opzegduur).geval op.nr).dienst.duur; let drie := door (door g)
    d drie ⟨2026, 3, 1⟩ = .totEnMet (Datum.nr ⟨2026, 12, 31⟩) ∧ d (door drie) ⟨2027, 3, 1⟩ = .onbepaald ∧ d drie ⟨2027, 3, 1⟩ = .onbepaald ∧ (({ einde := door drie } : Opzegduur).metKeten.keten.map (·.eerdere.length)) = some 3 := by decide +kernel

/-- **Wie na zijn AOW-leeftijd is aangenomen, zit niet na drie jaar aan een vast contract.** Het contract liep van 2023 tot en met 2025 en is een jaar voortgezet. Voor wie de AOW-leeftijd al had, mag de keten 48 maanden duren: het blijft tijdelijk tot en met 31 december 2026. Voor een ander is het op 1 januari 2026 vast.
Beslissend is of hij die leeftijd op die dag heeft. Het maakt niet uit of de gebruiker de voortzetting invult, of dat zij volgt uit een vereiste opzegging die uitbleef, en ook niet of hij de keten invult maar daarin de AOW-dag vergeet. -/
theorem Opzegduur.metKeten_aow : let d (j m t : Nat) := Datum.nr ⟨j, m, t⟩; let eerst (nodig : Bool) : Eindegeval := { dienst := { ingang := d 2023 1 1, duur := .totEnMet (d 2025 12 31) }, vereiste := { schriftelijkBepaald := nodig } }; let door := ((eerst false).naVoortzetting [] {}).getD (eerst false)
    let keten : Ketengeval := { eerdere := [{ dienst := (eerst false).dienst }], laatste := { dienst := door.dienst } }
    let v (e : Eindegeval) (k : Option Ketengeval) (aow : Option Dag) := let g : Opzegtermijngeval := { op := d 2026 3 15, door := .werknemer, duur := { einde := e, keten := k }, aow := aow }; (g.duurMetAow.geval g.op).dienst.duur
    let tijdelijk : Dienstduur := .totEnMet (d 2026 12 31); let aow := some (d 2022 6 1)
    v door none aow = tijdelijk ∧ v (eerst true) none aow = tijdelijk ∧ v door (some keten) aow = tijdelijk ∧ v door none none = .onbepaald ∧ v (eerst true) none none = .onbepaald ∧ v door (some keten) none = .onbepaald ∧
    v door none (some (d 2026 1 1)) = tijdelijk ∧ v door none (some (d 2026 1 2)) = .onbepaald ∧ v door (some { keten with aowOp := some (d 2026 1 2) }) aow = .onbepaald := by decide +kernel

/-- **Een project waarvan het einde nog niet bekend is, loopt gewoon; het is niet zomaar opzegbaar.** Ook niet als voor het einde opzegging nodig is. Is een contract met een einddatum verstreken terwijl de gevolgen waren geregeld, dan kunnen beiden het wel opzeggen. Werd een contract juist op zijn laatste dag vast, dan blijft dat de dag waarop het vast werd. -/
theorem Opzegduur.geval_grenzen : let d (j m t : Nat) := Datum.nr ⟨j, m, t⟩; let o (van : Dag) (duur : Dienstduur) : Opzegduur := { einde := { dienst := { ingang := van, duur := duur }, vereiste := { schriftelijkBepaald := true } }, gevolgenGeregeld := true }; let op := d 2027 3 1
    ((o (d 2026 1 1) (.nietKalender true none)).geval op).dienst.tussentijds = [] ∧ ((o (d 2026 1 1) (.totEnMet (d 2026 12 31))).geval op).dienst.tussentijds = [.werkgever, .werknemer] ∧ ((o (d 2026 1 1) (.totEnMet op)).geval op).dienst.tussentijds = [] ∧
    (let tweede := { o (d 2025 1 1) (.totEnMet (d 2027 1 1)) with gevolgenGeregeld := false };
      ({ tweede with keten := some { eerdere := [schakelVan ⟨2024, 1, 1⟩ ⟨2024, 12, 31⟩], laatste := { dienst := tweede.einde.dienst } } }.opDag op).keten.bind (·.omgezetOp) = some (d 2027 1 1)) := by decide +kernel

/-- **Was een werknemer al ontslagen tegen 31 maart en stuurt zijn werkgever hem eind februari weg, dan krijgt hij één maand loon en geen twee.** Zonder dat eerdere ontslag liep de termijn tot en met 30 april. Was het contract al beëindigd tegen een dag voor eind februari, dan kost het niets. Is het einde van eind februari dat van deze opzegging zelf, dan telt de hele termijn. -/
theorem art7_672_lid11_alBeeindigd : let g := voorbeeldOpzegging .werkgever ⟨2016, 1, 1⟩ ⟨2026, 1, 15⟩; let feb := Datum.nr ⟨2026, 2, 28⟩
    let v (e : Option Datum) := ({ geval := { g with duur := { einde := { dienst := { ingang := Datum.nr ⟨2016, 1, 1⟩, andersGeeindigd := e.map (·.nr) } } } }, tegen := feb } : Opzeghandeling).vergoeding 300000
    v none = 600000 * loonnoemer ∧ v (some ⟨2026, 3, 31⟩) = 300000 * loonnoemer ∧ v (some ⟨2026, 5, 31⟩) = 600000 * loonnoemer ∧ v (some ⟨2026, 2, 27⟩) = 0 ∧ v (some ⟨2026, 1, 15⟩) = 0 ∧ v (some ⟨2026, 1, 14⟩) = 0 ∧ v (some ⟨2026, 2, 28⟩) = 600000 * loonnoemer := by decide +kernel

/-- **De rechter kan de vergoeding verlagen tot drie maanden loon, na vijftien jaar dienst tot vier.** Was zij al lager, dan verandert er niets. -/
theorem art7_672_lid12 (h : Opzeghandeling) (m b : Nat) : h.teBetalen m none = h.vergoeding m ∧ h.teBetalen m (some b) ≤ h.vergoeding m ∧ (h.bodem m ≤ h.vergoeding m → h.bodem m ≤ h.teBetalen m (some b)) ∧
    (h.vergoeding m ≤ h.bodem m → h.teBetalen m (some b) = h.vergoeding m) ∧ 3 * (m * loonnoemer) ≤ h.bodem m := by
  refine ⟨rfl, Nat.min_le_left .., fun k => Nat.le_min.2 ⟨k, Nat.le_max_left ..⟩, fun k => Nat.min_eq_left (Nat.le_trans k (Nat.le_max_left ..)), ?_⟩
  rw [Opzeghandeling.bodem, Nat.mul_comm 3]
  exact Nat.mul_le_mul_left _ (Nat.le_max_left ..)

/-- **Is een termijn van zes maanden afgesproken en gaat de ander per direct weg, dan kan de rechter zes maanden loon terugbrengen tot drie maanden**, niet tot een. Na vijftien jaar dienst is de grens vier maanden, ook als de werknemer zelf opzegt en ook na zijn AOW-leeftijd. -/
theorem art7_672_lid12_bodem : let h (ingang : Datum) : Opzeghandeling := { geval := { voorbeeldOpzegging .werknemer ingang ⟨2026, 1, 15⟩ with afspraken := { werkgever := some { maanden := 12 }, werknemer := some { maanden := 6 } }, aow := some 0 }, tegen := Datum.nr ⟨2026, 1, 31⟩ }
    let b (ingang : Datum) (billijk : Nat) := (h ingang).teBetalen 1 (some (billijk * loonnoemer))
    (h ⟨2024, 1, 1⟩).vergoeding 1 = 6 * loonnoemer ∧ b ⟨2024, 1, 1⟩ 1 = 3 * loonnoemer ∧ b ⟨2024, 1, 1⟩ 5 = 5 * loonnoemer ∧ b ⟨2024, 1, 1⟩ 7 = 6 * loonnoemer ∧ b ⟨2011, 1, 1⟩ 1 = 4 * loonnoemer ∧ b ⟨2016, 1, 1⟩ 1 = 3 * loonnoemer := by decide +kernel

end Wetgeving.BurgerlijkWetboek
