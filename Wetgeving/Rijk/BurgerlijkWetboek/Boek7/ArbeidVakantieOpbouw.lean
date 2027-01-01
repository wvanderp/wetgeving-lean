import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidZiekteloon

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 3: hoeveel vakantie een werknemer opbouwt (art. 7:634–7:637 en 7:645)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Vakantie staat in minuten, als breuk (`Rat`): er wordt nergens afgerond. Het opnemen, vervallen en uitbetalen staat in `ArbeidVakantieOpnemen.lean`.

**Lezingen.**
1. *Jaar (7:634 lid 1).* Het kalenderjaar, want art. 7:640a en 7:642 rekenen vanaf "het kalenderjaar waarin de aanspraak is verworven". Andere lezing: het dienstjaar.
2. *Evenredig (7:634 lid 2).* Naar kalenderdagen van dat jaar, 365 of 366. Andere lezing: naar gewerkte uren of weken.
3. *Uren per jaar (7:634 lid 1).* De "overeenkomstige tijd" is vier tweeënvijftigste van het aantal uren per jaar. Andere lezing: eerst de vakantie zelf van de jaaruren aftrekken, of delen door 52 weken en een dag.
4. *Tijdvakken van een maand (7:634 lid 3).* Maanden vanaf de eerste dag van de arbeidsovereenkomst; een gebroken maand aan het eind telt niet, en een maand hoort bij het jaar waarin zij eindigt. Andere lezing: een gebroken maand telt als een hele. De cao kan dat zelf regelen.
5. *Meer redenen tegelijk.* Wie half werkt en half ziek is, bouwt over allebei op, maar samen nooit over meer dan de overeengekomen arbeidsduur. Bij zwangerschap, bevalling, adoptie en pleegzorg telt altijd "de volledige overeengekomen arbeidsduur".
6. *Onderricht (7:635 lid 4).* De tijd van het onderricht telt ook als zij buiten de overeengekomen arbeidsduur valt, want lid 4 noemt die duur niet. Andere lezing: alleen binnen de arbeidsduur.
7. *Verboden bedingen (7:645).* Een beding dat de werknemer minder geeft dan mag, is vernietigbaar (art. 3:40 lid 2). De berekening gaat ervan uit dat hij het vernietigt; tot wanneer dat kan, zegt art. 7:614. Andere lezing: nietig.
8. *Het minimum zelf (7:634 lid 1).* Hoeveel dagen er boven het minimum zijn, spreken partijen vrij af. De evenredigheid van lid 2 geldt ook voor die dagen.
9. *Eerder laten vervallen wat boven het minimum gaat (7:642 met 7:645).* Art. 7:642 geeft voor alle vakantie vijf jaar. Een afspraak dat de extra dagen eerder vervallen, wijkt daar ten nadele van de werknemer van af en is vernietigbaar. Andere lezing: art. 7:642 gaat alleen over verjaring, zodat partijen een vervaltermijn voor die dagen vrij kunnen afspreken.
10. *Zwangerschap buiten het verlof (7:635 lid 1 onder d).* Kan zij alleen door zwangerschap of bevalling niet werken, dan zijn dat "de omstandigheden, bedoeld in de leden 2 en 3", en bouwt zij volgens onderdeel d niets op over tijd zonder loon. Een ziekte die door de zwangerschap komt, behandelen wij als ziekte, zoals in `Ziekteperiode`.
   Andere lezing: ook zo'n ziekte is een gevolg van die omstandigheden.

**Invoer.** De Wet arbeid en zorg heeft geen map. Of er een recht op uitkering of verlof volgens die wet is, is dus een feit. Hetzelfde geldt voor de plicht om onderricht mogelijk te maken (Leerplichtwet 1969).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat mag worden afgeweken (art. 7:645) -/

/-- Een aanspraak op vakantie bestaat uit "het in artikel 634 bedoelde minimum" en wat daarboven gaat. -/
@[artikel "7:634" 1, artikel "7:635" 5]
inductive Vakantiedeel where
  | wettelijk
  | bovenwettelijk
  deriving DecidableEq, Repr

/-- De regels van art. 7:634 tot en met 7:643 waarvan iemand zou willen afwijken. De leden die zelf een afwijking toelaten, staan in `Vakantieregel.afwijkingIn`. -/
@[artikel "7:645"]
inductive Vakantieregel where
  /-- 634 lid 1. -/
  | minimum
  /-- 634 lid 2. -/
  | evenredig
  /-- 635 lid 1. -/
  | zonderLoon
  /-- 635 lid 2. -/
  | zwangerschap
  /-- 635 lid 3. -/
  | adoptie
  /-- 635 lid 4. -/
  | onderricht
  /-- 636 lid 1. -/
  | verzuimMetInstemming
  /-- 636 lid 2. -/
  | verlofNooitVakantie
  /-- 637 lid 1. -/
  | ziekteMetInstemming
  /-- 638 lid 1. -/
  | gelegenheid
  /-- 638 lid 2, eerste zin. -/
  | tijdstippen
  /-- 638 lid 2, tweede zin: de twee weken. -/
  | reactietermijn
  /-- 638 lid 3. -/
  | tweeWeken
  /-- 638 lid 4. -/
  | voorbereiding
  /-- 638 lid 5. -/
  | wijzigen
  /-- 638 lid 6. -/
  | resterend
  /-- 638 lid 8, eerste zin. -/
  | ziekTijdensVakantie
  /-- 639 lid 1. -/
  | loon
  /-- 640 lid 1. -/
  | afkoop
  /-- 640a. -/
  | verval
  /-- 641 lid 1. -/
  | uitkering
  /-- 641 lid 2. -/
  | verklaring
  /-- 641 lid 3. -/
  | nieuweWerkgever
  /-- 642. -/
  | verjaring
  /-- 643 lid 1. -/
  | politiekVerlof
  /-- 643 lid 2. -/
  | rechter
  /-- 643 lid 3. -/
  | bestuurders
  deriving DecidableEq, Repr

/-- Alle regels, in de volgorde van de wet. -/
def Vakantieregel.alle : List Vakantieregel := [.minimum, .evenredig, .zonderLoon, .zwangerschap, .adoptie, .onderricht, .verzuimMetInstemming, .verlofNooitVakantie, .ziekteMetInstemming, .gelegenheid, .tijdstippen, .reactietermijn, .tweeWeken,
  .voorbereiding, .wijzigen, .resterend, .ziekTijdensVakantie, .loon, .afkoop, .verval, .uitkering, .verklaring, .nieuweWerkgever, .verjaring, .politiekVerlof, .rechter, .bestuurders]

/-- Het artikel en lid waar de regel staat; lid 0: het artikel heeft geen leden. -/
@[artikel "7:645"]
def Vakantieregel.plaats : Vakantieregel → String × Nat
  | .minimum => ("634", 1) | .evenredig => ("634", 2)
  | .zonderLoon => ("635", 1) | .zwangerschap => ("635", 2) | .adoptie => ("635", 3) | .onderricht => ("635", 4)
  | .verzuimMetInstemming => ("636", 1) | .verlofNooitVakantie => ("636", 2)
  | .ziekteMetInstemming => ("637", 1)
  | .gelegenheid => ("638", 1) | .tijdstippen | .reactietermijn => ("638", 2) | .tweeWeken => ("638", 3) | .voorbereiding => ("638", 4) | .wijzigen => ("638", 5) | .resterend => ("638", 6) | .ziekTijdensVakantie => ("638", 8)
  | .loon => ("639", 1) | .afkoop => ("640", 1) | .verval => ("640a", 0)
  | .uitkering => ("641", 1) | .verklaring => ("641", 2) | .nieuweWerkgever => ("641", 3)
  | .verjaring => ("642", 0) | .politiekVerlof => ("643", 1) | .rechter => ("643", 2) | .bestuurders => ("643", 3)

/-- Waar de wet een afwijking ten nadele van de werknemer "bij die artikelen" toelaat, en in welke bronnen. Veel afwijkingen gelden alleen voor wat boven het minimum gaat. -/
@[artikel "7:634" 3, artikel "7:635" 5, artikel "7:637" 2, artikel "7:638" 2, artikel "7:638" 7, artikel "7:638" 8, artikel "7:639" 2, artikel "7:640" 2, artikel "7:641" 4, artikel "7:645"]
def Vakantieregel.afwijkingIn : Vakantieregel → Vakantiedeel → Option ((String × Nat) × List Afspraakbron)
  | .evenredig, _ => some (("634", 3), collectieveBronnen)
  | .zonderLoon, .bovenwettelijk | .zwangerschap, .bovenwettelijk | .adoptie, .bovenwettelijk | .onderricht, .bovenwettelijk => some (("635", 5), [.schriftelijk])
  | .ziekteMetInstemming, .bovenwettelijk => some (("637", 2), [.schriftelijk])
  | .tijdstippen, _ => some (("638", 2), .schriftelijk :: collectieveBronnen)
  | .reactietermijn, .bovenwettelijk => some (("638", 7), [.schriftelijk])
  | .ziekTijdensVakantie, .bovenwettelijk => some (("638", 8), [.schriftelijk])
  | .loon, _ => some (("639", 2), collectieveBronnen)
  | .afkoop, .bovenwettelijk => some (("640", 2), [.schriftelijk])
  | .nieuweWerkgever, .bovenwettelijk => some (("641", 4), [.schriftelijk])
  | _, _ => none

/-- Art. 7:645: hoe dwingend elke regel is. Hoeveel vakantie er boven het minimum komt, regelt art. 7:634 lid 1 niet; daar zijn partijen vrij. Een vervaltermijn voor die vakantie die korter is dan de vijf jaar van art. 7:642, is een afwijking ten nadele (lezing 9). -/
@[artikel "7:645"]
def art7_645_dwang (r : Vakantieregel) (d : Vakantiedeel) : Arbeidsdwang := match r, d with
  | .minimum, .bovenwettelijk => .regelend
  | _, _ => (r.afwijkingIn d).elim .nooitTenNadele fun a => .tenNadeleAlleen a.2 none

/-- **De tabel noemt elk lid van art. 7:634 tot en met 7:643**, als regel of als plaats van een afwijking. Art. 7:638 lid 2 en lid 8 zijn allebei tegelijk. Buiten de tabel blijven 637 lid 3 (de grens bij twee afwijkingen samen) en 643 lid 4 (een uitzondering door een andere wet). -/
theorem art7_645_volledig (r : Vakantieregel) : Vakantieregel.alle.count r = 1 ∧
    let tabel := Vakantieregel.alle.map Vakantieregel.plaats ++ (Vakantieregel.alle.filterMap fun r => (Vakantieregel.afwijkingIn r .bovenwettelijk).map Prod.fst) ++ [("637", 3), ("643", 4)]
    let wet := [("634", 3), ("635", 5), ("636", 2), ("637", 3), ("638", 8), ("639", 2), ("640", 2), ("641", 4), ("643", 4)].flatMap (fun (a, n) => (List.range n).map fun i => (a, i + 1)) ++ [("640a", 0), ("642", 0)]
    tabel.all wet.contains = true ∧ wet.all tabel.contains = true ∧ (Vakantieregel.afwijkingIn .tijdstippen .wettelijk).map Prod.fst = some Vakantieregel.tijdstippen.plaats ∧ Vakantieregel.tijdstippen.plaats = Vakantieregel.reactietermijn.plaats := by
  refine ⟨by cases r <;> decide, by decide +kernel, by decide +kernel, rfl, rfl⟩

/-- **Voor het minimum laat de wet maar drie afwijkingen ten nadele van de werknemer toe**: een schriftelijke afspraak, cao of regeling over de tijdstippen, en bij cao of regeling van een bestuursorgaan de telling per maand en de betaling via een fonds. Een mondeling beding ten nadele is dan vernietigbaar. Een beding dat niet
ten nadele van de werknemer is, is bij elke regel geldig. -/
theorem art7_645_minimum (r : Vakantieregel) : ((art7_645_dwang r .wettelijk).beding .schriftelijk true = .geldig ↔ r = .tijdstippen) ∧ ((art7_645_dwang r .wettelijk).beding .cao true = .geldig ↔ r = .evenredig ∨ r = .tijdstippen ∨ r = .loon) ∧
    (art7_645_dwang r .wettelijk).beding .bestuursorgaan true = (art7_645_dwang r .wettelijk).beding .cao true ∧ (art7_645_dwang r .wettelijk).beding .mondeling true = .vernietigbaar ∧
    ∀ b d, (art7_645_dwang r d).beding b false = .geldig := by
  refine ⟨by cases r <;> decide, by cases r <;> decide, by cases r <;> decide, by cases r <;> decide, fun b d => by cases r <;> cases d <;> cases b <;> decide⟩

/-- **Boven het minimum kan er op papier veel, maar niet alles**: dat verzuim vooraf als vakantie geldt (art. 7:636) kan niet, en de werkgever kan ook het loon tijdens die vakantie, de uitkering bij het einde, het wijzigen met overleg en de vijf jaar van art. 7:642 niet wegschrijven. -/
theorem art7_645_bovenwettelijk : (Vakantieregel.alle.filter fun r => (art7_645_dwang r .bovenwettelijk).beding .schriftelijk true == .geldig) =
    [.minimum, .zonderLoon, .zwangerschap, .adoptie, .onderricht, .ziekteMetInstemming, .tijdstippen, .reactietermijn, .ziekTijdensVakantie, .afkoop, .nieuweWerkgever] := by decide

/-- **Een verboden beding kan de werknemer vernietigen tot drie jaar nadat de werkgever zich erop beroept** (art. 7:614). Is de afwijking toegelaten, dan valt er niets te vernietigen. -/
theorem art7_645_vernietigen (beroep : Option Dag) : art7_614_grond (art7_645_dwang .zonderLoon .wettelijk) .schriftelijk true beroep = some (.andereNaBeroep beroep) ∧ art7_614_grond (art7_645_dwang .zonderLoon .bovenwettelijk) .schriftelijk true beroep = none := ⟨rfl, rfl⟩

/-! ## Hoeveel over een heel jaar (art. 7:634 lid 1) -/

/-- De overeengekomen arbeidsduur, in minuten. -/
@[artikel "7:634" 1]
inductive Arbeidsduur where
  | perWeek (minuten : Nat)
  /-- "in uren per jaar … uitgedrukt" -/
  | perJaar (minuten : Nat)
  deriving DecidableEq, Repr

/-- De arbeidsduur per week, in minuten; bij uren per jaar een tweeënvijftigste (lezing 3). -/
@[artikel "7:634" 1]
def Arbeidsduur.week : Arbeidsduur → Rat
  | .perWeek m => m
  | .perJaar m => (m : Rat) / 52

/-- Art. 7:634 lid 1: het minimum over een heel jaar: "vier maal de overeengekomen arbeidsduur per week", of "een overeenkomstige tijd". -/
@[artikel "7:634" 1]
def art7_634_lid1_minimum (a : Arbeidsduur) : Rat := 4 * a.week

/-- **Wie veertig uur per week werkt, heeft ten minste 160 uur vakantie per jaar**: vier weken. Bij 24 uur zijn het 96 uur. -/
theorem art7_634_lid1_vierWeken : art7_634_lid1_minimum (.perWeek (40 * 60)) = 160 * 60 ∧ art7_634_lid1_minimum (.perWeek (24 * 60)) = 96 * 60 ∧ art7_634_lid1_minimum (.perJaar (1872 * 60)) = 144 * 60 ∧ art7_634_lid1_minimum (.perJaar 100) = 100 / 13 := by decide +kernel

/-- **Het maakt niet uit of 36 uur per week is afgesproken of 52 keer zo veel per jaar.** -/
theorem art7_634_lid1_gelijk (m : Nat) : art7_634_lid1_minimum (.perJaar (52 * m)) = art7_634_lid1_minimum (.perWeek m) := by
  simp only [art7_634_lid1_minimum, Arbeidsduur.week, Rat.natCast_mul]
  grind

/-! ## Geen loon, toch vakantie (art. 7:635 lid 1 tot en met 4) -/

/-- Waarom de werknemer over een tijd geen recht heeft "op in geld vastgesteld loon". -/
@[artikel "7:635" 1, artikel "7:635" 2, artikel "7:635" 3, artikel "7:635" 4]
inductive Geenloonreden where
  /-- Lid 1 onder a: "als dienstplichtige … opgeroepen ter vervulling van zijn militaire dienst of vervangende dienst". -/
  | dienstplicht (oefeningOfOpleiding : Bool)
  /-- Lid 1 onder b: vakantie zonder loon als bedoeld in art. 7:641 lid 3, bij een nieuwe werkgever. -/
  | vakantieUitVorigeBaan
  /-- Lid 1 onder c: een bijeenkomst. `vakvereniging`: "georganiseerd door een vakvereniging"; `lidDaarvan`: "waarvan hij lid is". -/
  | bijeenkomst (toestemming vakvereniging lidDaarvan : Bool)
  /-- Lid 1 onder d: "niet in staat … om de overeengekomen arbeid te verrichten", zoals bij ziekte als het loon is gestopt. `doorVerlofLid2Of3`: dat komt door "de omstandigheden, bedoeld in de leden 2 en 3". -/
  | nietInStaat (tegenZijnWil doorVerlofLid2Of3 : Bool)
  /-- Lid 1 onder e: verlof als bedoeld in art. 7:643. -/
  | politiekVerlof
  /-- Lid 1 onder f: verlof als bedoeld in hoofdstuk 5, afdeling 2, van de Wet arbeid en zorg: langdurend zorgverlof. -/
  | langdurendZorgverlof
  /-- Lid 1 onder g: verlof met een uitkering op grond van art. 4:2b van de Wet arbeid en zorg. `uitkering`: hij geniet die uitkering. -/
  | aanvullendGeboorteverlof (uitkering : Bool)
  /-- Lid 1 onder g: ouderschapsverlof, met een uitkering op grond van art. 6:3 van de Wet arbeid en zorg. -/
  | ouderschapsverlof (uitkering : Bool)
  /-- Lid 2: zwangerschap of bevalling. `uitkering`: zij heeft in deze tijd recht op een uitkering als bedoeld in hoofdstuk 3, afdeling 2, van de Wet arbeid en zorg. -/
  | zwangerschapOfBevalling (uitkering : Bool)
  /-- Lid 3: adoptieverlof of verlof voor het opnemen van een pleegkind; `uitkering` als bij lid 2. -/
  | adoptieOfPleegkind (uitkering : Bool)
  /-- Lid 4: een jeugdige werknemer volgt onderricht. `krachtensWet`: de werkgever moet hem daartoe krachtens de wet in de gelegenheid stellen. -/
  | onderricht (krachtensWet : Bool)
  /-- Elke andere reden, zoals gewoon onbetaald verlof of een staking. -/
  | ander
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 7:635 lid 1 dat over deze reden gaat; `none`: geen onderdeel van lid 1. -/
@[artikel "7:635" 1, artikel "7:635" 5]
def Geenloonreden.onderdeel : Geenloonreden → Option Char
  | .dienstplicht _ => some 'a'
  | .vakantieUitVorigeBaan => some 'b'
  | .bijeenkomst .. => some 'c'
  | .nietInStaat .. => some 'd'
  | .politiekVerlof => some 'e'
  | .langdurendZorgverlof => some 'f'
  | .aanvullendGeboorteverlof _ | .ouderschapsverlof _ => some 'g'
  | .zwangerschapOfBevalling _ | .adoptieOfPleegkind _ | .onderricht _ | .ander => none

/-- De regel van art. 7:635 waaronder de reden valt; `none`: over deze tijd wordt geen vakantie opgebouwd. -/
@[artikel "7:635" 1, artikel "7:635" 2, artikel "7:635" 3, artikel "7:635" 4]
def Geenloonreden.regel : Geenloonreden → Option Vakantieregel
  | .dienstplicht oefening => if oefening then none else some .zonderLoon
  | .vakantieUitVorigeBaan | .politiekVerlof | .langdurendZorgverlof => some .zonderLoon
  | .bijeenkomst toestemming vakvereniging lid => if toestemming && vakvereniging && lid then some .zonderLoon else none
  | .nietInStaat tegenWil verlof => if tegenWil && !verlof then some .zonderLoon else none
  | .aanvullendGeboorteverlof u | .ouderschapsverlof u => if u then some .zonderLoon else none
  | .zwangerschapOfBevalling u => if u then some .zwangerschap else none
  | .adoptieOfPleegkind u => if u then some .adoptie else none
  | .onderricht w => if w then some .onderricht else none
  | .ander => none

/-- Is dit "een van de redenen, bedoeld in artikel 635, leden 2 en 3": zwangerschap, bevalling, adoptie of het opnemen van een pleegkind? Dat staat los van de vraag of er een uitkering is en dus vakantie wordt opgebouwd. -/
@[artikel "7:635" 2, artikel "7:635" 3, artikel "7:636" 2]
def Geenloonreden.vanLid2Of3 : Geenloonreden → Bool
  | .zwangerschapOfBevalling _ | .adoptieOfPleegkind _ => true
  | .nietInStaat _ doorVerlof => doorVerlof
  | _ => false

/-- **Elke reden heeft haar eigen eisen.** Een dienstplichtige bouwt op, maar niet tijdens oefening of opleiding. Een vakbondsdag telt alleen met toestemming, bij een vakvereniging, en als hij daar lid van is. Onbetaald ouderschapsverlof telt niet, de weken met een uitkering wel. Wie onbetaald verlof neemt, bouwt niets op. -/
theorem art7_635_lid1_redenen : ([.dienstplicht false, .vakantieUitVorigeBaan, .bijeenkomst true true true, .nietInStaat true false, .politiekVerlof, .langdurendZorgverlof, .aanvullendGeboorteverlof true, .ouderschapsverlof true] : List Geenloonreden).all (·.regel == some .zonderLoon) = true ∧
    ([.dienstplicht true, .bijeenkomst false true true, .bijeenkomst true false true, .bijeenkomst true true false, .nietInStaat false false, .nietInStaat true true, .aanvullendGeboorteverlof false, .ouderschapsverlof false,
      .zwangerschapOfBevalling false, .adoptieOfPleegkind false, .onderricht false, .ander] : List Geenloonreden).all (·.regel == none) = true ∧
    (Geenloonreden.zwangerschapOfBevalling true).regel = some .zwangerschap ∧ (Geenloonreden.adoptieOfPleegkind true).regel = some .adoptie ∧ (Geenloonreden.onderricht true).regel = some .onderricht := by decide

/-! ## Afspraken over de opbouw (art. 7:635 lid 5) -/

/-- Een afspraak dat de werknemer over een of meer leden van art. 7:635 geen vakantie opbouwt. -/
@[artikel "7:635" 5]
structure Opbouwafspraak where
  bron : Afspraakbron := .schriftelijk
  /-- Welke regels van lid 1 tot en met 4 niet gelden. -/
  zonder : List Vakantieregel
  /-- De onderdelen van lid 1 waar de afspraak over gaat; `none`: heel lid 1. -/
  onderdelen : Option (List Char) := none
  deriving DecidableEq, Repr

/-- Art. 7:635 lid 5: neemt een van de afspraken de opbouw volgens regel `r` weg voor deze reden? Alleen voor het deel boven het minimum, en alleen schriftelijk. -/
@[artikel "7:635" 5, artikel "7:645"]
def opbouwUitgesloten (afspraken : List Opbouwafspraak) (d : Vakantiedeel) (reden : Geenloonreden) (r : Vakantieregel) : Bool :=
  afspraken.any fun a => a.zonder.contains r && (r != .zonderLoon || a.onderdelen.all fun l => reden.onderdeel.any l.contains) && (art7_645_dwang r d).beding a.bron true == .geldig

/-- Telt deze reden voor dit deel van de aanspraak mee? -/
@[artikel "7:635" 1, artikel "7:635" 2, artikel "7:635" 3, artikel "7:635" 4, artikel "7:635" 5]
def Geenloonreden.telt (r : Geenloonreden) (afspraken : List Opbouwafspraak) (d : Vakantiedeel) : Bool := r.regel.any fun regel => !opbouwUitgesloten afspraken d r regel

/-- Een afspraak van art. 7:635 raakt nooit het minimum. -/
theorem Geenloonreden.telt_wettelijk (r : Geenloonreden) (a : List Opbouwafspraak) : r.telt a .wettelijk = r.regel.isSome := by
  have h (regel : Vakantieregel) (hr : r.regel = some regel) (b : Afspraakbron) : ((art7_645_dwang regel .wettelijk).beding b true == .geldig) = false := by
    have hv : regel = .zonderLoon ∨ regel = .zwangerschap ∨ regel = .adoptie ∨ regel = .onderricht := by
      cases r <;> simp only [Geenloonreden.regel] at hr <;> (try split at hr) <;> simp_all
    rcases hv with rfl | rfl | rfl | rfl <;> cases b <;> decide
  unfold telt
  cases hr : r.regel with
  | none => rfl
  | some regel =>
    have : opbouwUitgesloten a .wettelijk r regel = false := by
      simp only [opbouwUitgesloten, List.any_eq_false]
      intro x _; simp [h regel hr x.bron]
    simp [this]

/-! ## De opbouw over een tijdvak -/

/-- Een tijdvak van de arbeidsovereenkomst waarin de arbeidsduur, de afgesproken vakantie en het loon gelijk blijven. De tijdvakken overlappen niet. -/
@[artikel "7:634" 1, artikel "7:634" 2]
structure Opbouwtijdvak where
  van : Dag
  /-- De laatste dag. -/
  totEnMet : Dag
  duur : Arbeidsduur
  /-- Hoeveel vakantie er per heel jaar boven het minimum is afgesproken, in minuten. -/
  bovenwettelijk : Nat := 0
  /-- Over welk deel van de overeengekomen arbeidsduur hij recht op loon heeft. -/
  metLoon : Rat := 1
  /-- De redenen waarom hij over de rest geen recht op loon heeft, elk met haar deel van de arbeidsduur. -/
  zonderLoon : List (Geenloonreden × Rat) := []
  deriving DecidableEq, Repr

/-- De aanspraak over een heel jaar met volledige opbouw. -/
@[artikel "7:634" 1]
def Opbouwtijdvak.perJaar (t : Opbouwtijdvak) : Vakantiedeel → Rat
  | .wettelijk => art7_634_lid1_minimum t.duur
  | .bovenwettelijk => t.bovenwettelijk

/-- Art. 7:634 lid 1 en 7:635: over welk deel van de arbeidsduur vakantie wordt opgebouwd (lezing 5 en 6). -/
@[artikel "7:634" 1, artikel "7:634" 2, artikel "7:635" 1, artikel "7:635" 2, artikel "7:635" 3, artikel "7:635" 4]
def Opbouwtijdvak.deel (t : Opbouwtijdvak) (afspraken : List Opbouwafspraak) (d : Vakantiedeel) : Rat :=
  let tellen := t.zonderLoon.filter (·.1.telt afspraken d)
  let som (r : Vakantieregel) := ((tellen.filter (·.1.regel == some r)).map (·.2)).sum
  (if tellen.any fun r => r.1.regel == some .zwangerschap || r.1.regel == some .adoptie then 1 else min 1 (t.metLoon + som .zonderLoon)) + som .onderricht

/-- Hoeveel dagen van het tijdvak van `van` tot en met `totEnMet` vallen. -/
def Opbouwtijdvak.dagen (t : Opbouwtijdvak) (van totEnMet : Dag) : Nat := min t.totEnMet totEnMet + 1 - max t.van van

/-- **Ziek, half aan het werk, met verlof: samen nooit meer dan de volle opbouw.** Wie half werkt en voor de andere helft onbetaald vrij heeft, bouwt de helft op; is hij voor die helft ziek zonder loon, dan alles. Bij zwangerschapsverlof telt de volle arbeidsduur, ook als er daarnaast loon of onbetaald verlof is. Verplicht onderricht telt op. -/
theorem art7_635_deel (d : Vakantiedeel) : let t (l : Rat) (z : List (Geenloonreden × Rat)) := ({ van := 1, totEnMet := 10, duur := .perWeek 2400, metLoon := l, zonderLoon := z } : Opbouwtijdvak).deel [] d
    t 1 [] = 1 ∧ t (1/2) [(.ander, 1/2)] = 1/2 ∧ t (1/2) [(.nietInStaat true false, 1/2)] = 1 ∧ t (1/2) [(.nietInStaat true false, 1/4), (.politiekVerlof, 1/8), (.ander, 1/8)] = 7/8 ∧ t 1 [(.nietInStaat true false, 1/2)] = 1 ∧ t 0 [(.ander, 1)] = 0 ∧
    t 0 [(.zwangerschapOfBevalling true, 1/2), (.ander, 1/2)] = 1 ∧ t (1/4) [(.adoptieOfPleegkind true, 1/2)] = 1 ∧ t 0 [(.zwangerschapOfBevalling false, 1)] = 0 ∧ t (4/5) [(.onderricht true, 1/5)] = 1 ∧ t 1 [(.onderricht true, 1/5)] = 6/5 ∧
    t (4/5) [(.onderricht false, 1/5)] = 4/5 := by cases d <;> decide +kernel

/-! ## De opbouw in een jaar (art. 7:634 lid 2 en 3) -/

/-- Alles wat de opbouw van een werknemer bij één werkgever bepaalt. -/
@[artikel "7:634" 1, artikel "7:634" 2, artikel "7:634" 3]
structure Vakantieopbouw where
  dienst : Dienstverband
  tijdvakken : List Opbouwtijdvak
  afspraken : List Opbouwafspraak := []
  /-- Lid 3: de bron waarin staat dat de aanspraak "wordt berekend over tijdvakken van een maand". -/
  perMaand : Option Afspraakbron := none
  deriving DecidableEq, Repr

/-- De som van `per` over alle dagen van `van` tot en met `totEnMet` binnen de arbeidsovereenkomst. -/
@[artikel "7:634" 2]
def Vakantieopbouw.over (o : Vakantieopbouw) (per : Opbouwtijdvak → Rat) (van totEnMet : Dag) : Rat :=
  let eind := min totEnMet (o.dienst.totEnMet.getD totEnMet)
  (o.tijdvakken.map fun t => (t.dagen (max van o.dienst.van) eind : Rat) * per t).sum

/-- De laatste dag van de arbeidsovereenkomst na `n` maanden. Ook een overeenkomst die op de 31e begint, krijgt hele maanden. -/
@[artikel "7:634" 3]
def maandeindeDienst (begin_ : Dag) (n : Nat) : Dag := termijnEindeMaanden (begin_ - 1) n

/-- Art. 7:634 lid 3: mag op dag `op` per maand worden gerekend? Alleen bij cao of regeling van een bestuursorgaan, en voor een werknemer "wier arbeidsovereenkomst eindigt nadat deze ten minste een maand heeft geduurd". -/
@[artikel "7:634" 3, artikel "7:645"]
def Vakantieopbouw.maandtelling (o : Vakantieopbouw) (d : Vakantiedeel) (op : Dag) : Bool :=
  o.perMaand.any (fun b => (art7_645_dwang .evenredig d).beding b true == .geldig) && o.dienst.totEnMet.any fun e => decide (e ≤ op) && decide (maandeindeDienst o.dienst.van 1 ≤ e)

/-- Art. 7:634 lid 2 en 3: wat er tot en met dag `op` over kalenderjaar `jaar` is, als `per` de aanspraak over een heel jaar is. Evenredig naar dagen (lid 2), of per hele maand van de overeenkomst, die een twaalfde geeft (lid 3). -/
@[artikel "7:634" 1, artikel "7:634" 2, artikel "7:634" 3]
def Vakantieopbouw.jaardeel (o : Vakantieopbouw) (per : Opbouwtijdvak → Rat) (d : Vakantiedeel) (jaar : Nat) (op : Dag) : Rat :=
  let eerste := Kalender.beginJaar jaar
  let laatste := eerste + Kalender.jaarLengte jaar - 1
  if o.maandtelling d op then
    let verschil := 12 * (jaar - Kalender.jaarVan o.dienst.van)
    ((List.range 25).map fun i =>
      let n := verschil - 12 + i
      let van := maandeindeDienst o.dienst.van n + 1
      let eind := maandeindeDienst o.dienst.van (n + 1)
      if eerste ≤ eind && eind ≤ laatste && o.dienst.totEnMet.any (eind ≤ ·) then o.over per van eind / ((eind + 1 - van : Nat) * 12 : Nat) else 0).sum
  else o.over per eerste (min laatste op) / Kalender.jaarLengte jaar

/-- Art. 7:634 en 7:635: hoeveel vakantie is op dag `op` over kalenderjaar `jaar` opgebouwd, in minuten? -/
@[artikel "7:634" 1, artikel "7:634" 2, artikel "7:634" 3]
def Vakantieopbouw.verworven (o : Vakantieopbouw) (d : Vakantiedeel) (jaar : Nat) (op : Dag) : Rat := o.jaardeel (fun t => t.deel o.afspraken d * t.perJaar d) d jaar op

/-- Hoeveel vakantie "voor dat jaar boven het in artikel 634 bedoelde minimum is overeengekomen", los van wat hij door verzuim misloopt. Bij een deel van een jaar met dezelfde telling als de opbouw: naar dagen of naar maanden. -/
@[artikel "7:637" 2, artikel "7:638" 8]
def Vakantieopbouw.overeengekomenBoven (o : Vakantieopbouw) (jaar : Nat) : Rat :=
  let oudjaar := Kalender.beginJaar jaar + Kalender.jaarLengte jaar - 1
  o.jaardeel (·.perJaar .bovenwettelijk) .bovenwettelijk jaar (max oudjaar (o.dienst.totEnMet.getD oudjaar))

/-- Een voltijder (40 uur per week, 40 uur vakantie boven het minimum) die van `van` tot en met `tot` in dienst is. -/
def voltijdvakantie (van tot : Datum) : Vakantieopbouw := { dienst := { van := van.nr, totEnMet := some tot.nr }, tijdvakken := [{ van := van.nr, totEnMet := tot.nr, duur := .perWeek 2400, bovenwettelijk := 2400 }] }

/-- **Een half jaar werken geeft een half jaar vakantie, op de dag nauwkeurig.** Over een heel jaar is het 160 uur, ook in een schrikkeljaar. Van 1 juli tot en met 31 december 2026 (184 dagen) is het 184/365 daarvan, en halverwege het jaar is alleen opgebouwd wat tot die dag telt. Voor en na de overeenkomst komt er niets bij. -/
theorem art7_634_lid2_evenredig : let heel := voltijdvakantie ⟨2026, 1, 1⟩ ⟨2028, 12, 31⟩; let half := voltijdvakantie ⟨2026, 7, 1⟩ ⟨2026, 12, 31⟩; let later := Datum.nr ⟨2030, 1, 1⟩
    heel.verworven .wettelijk 2026 later = 9600 ∧ heel.verworven .wettelijk 2028 later = 9600 ∧ heel.verworven .bovenwettelijk 2027 later = 2400 ∧ half.verworven .wettelijk 2026 later = 184 * 9600 / 365 ∧ half.verworven .bovenwettelijk 2026 later = 184 * 2400 / 365 ∧
    heel.verworven .wettelijk 2026 (Datum.nr ⟨2026, 1, 1⟩) = 9600 / 365 ∧ heel.verworven .wettelijk 2026 (Datum.nr ⟨2026, 6, 30⟩) + half.verworven .wettelijk 2026 later = 9600 ∧ heel.verworven .wettelijk 2025 later = 0 ∧ heel.verworven .wettelijk 2029 later = 0 ∧
    half.overeengekomenBoven 2026 = 184 * 2400 / 365 ∧ heel.overeengekomenBoven 2027 = 2400 ∧ { heel with dienst := { van := heel.dienst.van } }.overeengekomenBoven 2027 = 2400 := by decide +kernel

/-- **Wie halverwege het jaar van 40 naar 20 uur gaat, houdt wat hij met 40 uur opbouwde.** Elk tijdvak telt met zijn eigen arbeidsduur. -/
theorem art7_634_lid2_minderUren : let o : Vakantieopbouw := { dienst := { van := Datum.nr ⟨2026, 1, 1⟩ }, tijdvakken := [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := Datum.nr ⟨2026, 6, 30⟩, duur := .perWeek 2400 }, { van := Datum.nr ⟨2026, 7, 1⟩, totEnMet := Datum.nr ⟨2026, 12, 31⟩, duur := .perWeek 1200 }] }
    o.verworven .wettelijk 2026 (Datum.nr ⟨2026, 12, 31⟩) = (181 * 9600 + 184 * 4800) / 365 := by decide +kernel

/-- **Bij cao kan per hele maand worden gerekend, maar pas als de overeenkomst is geëindigd na ten minste een maand.** Van 15 maart tot en met 20 juni 2026 zijn er drie hele maanden: drie twaalfde. Met een gewone schriftelijke afspraak blijft het bij dagen, en zolang het dienstverband loopt ook. Het aantal extra dagen dat voor het jaar is overeengekomen, telt op dezelfde manier. Precies een maand is genoeg, een dag minder niet. -/
theorem art7_634_lid3_maanden : let o := voltijdvakantie ⟨2026, 3, 15⟩ ⟨2026, 6, 20⟩; let later := Datum.nr ⟨2026, 12, 31⟩; let m (b : Afspraakbron) := { o with perMaand := some b }
    (m .cao).verworven .wettelijk 2026 later = 2400 ∧ (m .bestuursorgaan).verworven .wettelijk 2026 later = 2400 ∧ (m .schriftelijk).verworven .wettelijk 2026 later = 98 * 9600 / 365 ∧ (m .mondeling).verworven .wettelijk 2026 later = 98 * 9600 / 365 ∧
    (m .cao).verworven .wettelijk 2026 (Datum.nr ⟨2026, 6, 19⟩) = 97 * 9600 / 365 ∧ (m .cao).verworven .wettelijk 2026 (Datum.nr ⟨2026, 6, 20⟩) = 2400 ∧ { m .cao with dienst := { van := o.dienst.van } }.verworven .wettelijk 2026 later = 98 * 9600 / 365 ∧
    { voltijdvakantie ⟨2026, 3, 15⟩ ⟨2026, 4, 14⟩ with perMaand := some .cao }.verworven .wettelijk 2026 later = 800 ∧ { voltijdvakantie ⟨2026, 3, 15⟩ ⟨2026, 4, 13⟩ with perMaand := some .cao }.verworven .wettelijk 2026 later = 30 * 9600 / 365 ∧
    (m .cao).overeengekomenBoven 2026 = 600 ∧ (m .schriftelijk).overeengekomenBoven 2026 = 98 * 2400 / 365 := by decide +kernel

/-- **Maanden die op de 31e beginnen of over het jaar heen lopen, gaan niet verloren.** Van 31 januari tot en met 28 februari is een hele maand. Vijftien maanden vanaf 15 maart 2026 geven er negen in 2026 en zes in 2027. Een maand die op oudjaar eindigt hoort bij het oude jaar, een die op nieuwjaarsdag eindigt bij het nieuwe. Ook na vijftien jaar dienst klopt de telling. Is in een maand maar de helft van de dagen opgebouwd, dan telt die maand half. -/
theorem art7_634_lid3_grenzen : let later := Datum.nr ⟨2027, 12, 31⟩; let c (o : Vakantieopbouw) := { o with perMaand := some .cao }; let o := c (voltijdvakantie ⟨2026, 3, 15⟩ ⟨2027, 6, 14⟩)
    maandeindeDienst (Datum.nr ⟨2026, 1, 31⟩) 1 = Datum.nr ⟨2026, 2, 28⟩ ∧ (c (voltijdvakantie ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩)).verworven .wettelijk 2026 later = 800 ∧ o.verworven .wettelijk 2026 later = 9 * 800 ∧ o.verworven .wettelijk 2027 later = 6 * 800 ∧ o.overeengekomenBoven 2026 = 9 * 200 ∧
    (c (voltijdvakantie ⟨2026, 12, 1⟩ ⟨2026, 12, 31⟩)).verworven .wettelijk 2026 later = 800 ∧ (c (voltijdvakantie ⟨2026, 12, 2⟩ ⟨2027, 1, 1⟩)).verworven .wettelijk 2026 later = 0 ∧ (c (voltijdvakantie ⟨2026, 12, 2⟩ ⟨2027, 1, 1⟩)).verworven .wettelijk 2027 later = 800 ∧
    (c (voltijdvakantie ⟨2026, 3, 15⟩ ⟨2042, 6, 14⟩)).verworven .wettelijk 2041 (Datum.nr ⟨2042, 12, 31⟩) = 9600 ∧
    (c { voltijdvakantie ⟨2026, 4, 1⟩ ⟨2026, 4, 30⟩ with tijdvakken := [{ van := Datum.nr ⟨2026, 4, 1⟩, totEnMet := Datum.nr ⟨2026, 4, 15⟩, duur := .perWeek 2400 }] }).verworven .wettelijk 2026 later = 400 := by decide +kernel

/-! ## Het minimum staat vast, de rest niet (art. 7:635 lid 5) -/

theorem Opbouwtijdvak.deel_wettelijk (t : Opbouwtijdvak) (a b : List Opbouwafspraak) : t.deel a .wettelijk = t.deel b .wettelijk := by
  simp only [Opbouwtijdvak.deel, Geenloonreden.telt_wettelijk]

/-- **Wat er ook over de opbouw is afgesproken, het wettelijke minimum blijft gelijk**, voor elke werknemer, elk jaar en elke dag. -/
theorem art7_635_lid5_minimumBlijft (o : Vakantieopbouw) (a : List Opbouwafspraak) (jaar : Nat) (op : Dag) : { o with afspraken := a }.verworven .wettelijk jaar op = o.verworven .wettelijk jaar op := by
  have h : (fun t : Opbouwtijdvak => t.deel a .wettelijk * t.perJaar .wettelijk) = fun t => t.deel o.afspraken .wettelijk * t.perJaar .wettelijk := by
    funext t; rw [Opbouwtijdvak.deel_wettelijk t a o.afspraken]
  show o.jaardeel (fun t => t.deel a .wettelijk * t.perJaar .wettelijk) .wettelijk jaar op = _
  rw [h]; rfl

/-- Een voltijder die in 2026 het hele jaar ziek is zonder recht op loon, met een afspraak over de opbouw. -/
def ziekheeljaar (a : List Opbouwafspraak) : Vakantieopbouw :=
  { voltijdvakantie ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ with afspraken := a, tijdvakken := [{ van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := Datum.nr ⟨2026, 12, 31⟩, duur := .perWeek 2400, bovenwettelijk := 2400, metLoon := 0, zonderLoon := [(.nietInStaat true false, 1)] }] }

/-- **Op papier kan worden afgesproken dat een zieke geen extra dagen opbouwt.** De vier weken houdt hij. Mondeling, of in een cao, kan het niet. Een afspraak over zwangerschap helpt de werkgever bij ziekte niet. Wat voor het jaar was overeengekomen, blijft hetzelfde getal. -/
theorem art7_635_lid5_ziek : let w (a : List Opbouwafspraak) := ((ziekheeljaar a).verworven .wettelijk 2026 (Datum.nr ⟨2026, 12, 31⟩), (ziekheeljaar a).verworven .bovenwettelijk 2026 (Datum.nr ⟨2026, 12, 31⟩))
    w [] = (9600, 2400) ∧ w [{ zonder := [.zonderLoon] }] = (9600, 0) ∧ w [{ zonder := [.zonderLoon], bron := .mondeling }] = (9600, 2400) ∧ w [{ zonder := [.zonderLoon], bron := .cao }] = (9600, 2400) ∧ w [{ zonder := [.zwangerschap] }] = (9600, 2400) ∧
    (ziekheeljaar [{ zonder := [.zonderLoon] }]).overeengekomenBoven 2026 = 2400 := by decide +kernel

/-- **Een afspraak over ziekte raakt het politiek verlof niet.** Zij kan over heel lid 1 gaan of over een paar onderdelen, en dan houdt elke andere reden haar volle opbouw. Een afspraak over lid 2 kent geen onderdelen. -/
theorem art7_635_lid5_onderdelen : let a : Opbouwafspraak := { zonder := [.zonderLoon], onderdelen := some ['d'] }; let t (r : Geenloonreden) (a : Opbouwafspraak) := r.telt [a] .bovenwettelijk
    let redenen : List Geenloonreden := [.dienstplicht false, .vakantieUitVorigeBaan, .bijeenkomst true true true, .nietInStaat true false, .politiekVerlof, .langdurendZorgverlof, .aanvullendGeboorteverlof true, .ouderschapsverlof true]
    redenen.map (fun r => r.onderdeel) = ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'g'].map some ∧ redenen.filter (fun r => !t r a) = [.nietInStaat true false] ∧ redenen.all (fun r => !t r { a with onderdelen := none }) = true ∧
    t (.zwangerschapOfBevalling true) { zonder := [.zwangerschap], onderdelen := some ['d'] } = false ∧ t (.zwangerschapOfBevalling true) a = true ∧ t (.onderricht true) a = true := by decide

/-! ## Ziekte: met en zonder loon (art. 7:629 en 7:635 lid 1 onder d en lid 2) -/

/-- Welk deel van zijn werk de werknemer op dag `op` mist: het grootste van de perioden die dan lopen. `alleenZiekte`: zonder wat alleen door zwangerschap of bevalling komt. `zonder`: oorzaken die niet meetellen. -/
@[artikel "7:629" 1]
def Ziekteverzuim.ziekdeel (z : Ziekteverzuim) (op : Dag) (alleenZiekte : Bool := false) (zonder : List Nat := []) : Rat := ((z.perioden.filter fun p => p.bevat op && !(alleenZiekte && p.zonderZiekte) && !zonder.contains p.oorzaak).map fun p => (p.gemist.1 : Rat) / p.gemist.2).foldl max 0

/-- Dag `op` van een werknemer die ziek is of was, voor de opbouw. Tijdens zwangerschaps- of bevallingsverlof geldt art. 7:635 lid 2; `uitkering`: zij heeft dan recht op de uitkering van de Wet arbeid en zorg. Over wat hij mist zonder recht op loon, geldt lid 1 onder d, voor zover hij "tegen zijn wil" niet kan werken. `eigenWil`: de oorzaken waarvoor dat niet zo is, zoals een ziekte die hij met opzet veroorzaakte.
Over de rest heeft hij loon: omdat art. 7:629 dat geeft (`gemistOp`), of omdat hij gewoon werkt.
Wat zij buiten het verlof alleen door zwangerschap of bevalling mist, valt niet onder lid 1 onder d (lezing 10). -/
@[artikel "7:635" 1, artikel "7:635" 2, artikel "7:629" 1, artikel "7:629" 4]
def Ziekteverzuim.opbouwdag (z : Ziekteverzuim) (duur : Arbeidsduur) (bovenwettelijk : Nat) (eigenWil : List Nat) (uitkering : Bool) (op : Dag) : Opbouwtijdvak :=
  let t : Opbouwtijdvak := { van := op, totEnMet := op, duur, bovenwettelijk }
  if z.verlof.any fun v => decide (v.van ≤ op) && decide (op ≤ v.totEnMet) then { t with metLoon := 0, zonderLoon := [(.zwangerschapOfBevalling uitkering, 1)] }
  else if z.ziek op then
    let metLoon : Rat := if z.recht op then ((z.gemistOp op).1 : Rat) / (z.gemistOp op).2 else 0
    let rest (alleenZiekte : Bool) (zonder : List Nat) := max 0 (z.ziekdeel op alleenZiekte zonder - metLoon)
    { t with metLoon := 1 - rest false [], zonderLoon := [(.nietInStaat true false, rest true eigenWil), (.nietInStaat true true, rest false eigenWil - rest true eigenWil), (.nietInStaat false false, rest false [] - rest false eigenWil)] } else t

/-- **Gewone ziekte en verlof kosten geen vakantie, met of zonder loon.** Dat geldt voor elke werknemer die door gewone ziekte tegen zijn wil niet kan werken en voor verlof met een uitkering, op elke dag, voor het minimum en voor de extra dagen. -/
theorem art7_635_ziekteVol (z : Ziekteverzuim) (a : Arbeidsduur) (n : Nat) (op : Dag) (d : Vakantiedeel) (gewoon : ∀ p ∈ z.perioden, p.zonderZiekte = false) : let t := z.opbouwdag a n [] true op
    t.deel [] d = 1 ∧ t.deel [] d * t.perJaar d = (if d = .wettelijk then art7_634_lid1_minimum a else (n : Rat)) := by
  have k : ∀ (b : Nat) (l : Rat) (v : List (Geenloonreden × Rat)), ({ van := op, totEnMet := op, duur := a, bovenwettelijk := b, metLoon := l, zonderLoon := v } : Opbouwtijdvak).deel [] d = ({ van := 0, totEnMet := 0, duur := .perWeek 0, metLoon := l, zonderLoon := v } : Opbouwtijdvak).deel [] d := fun _ _ _ => rfl
  have gelijk : z.ziekdeel op true = z.ziekdeel op := by
    have : z.perioden.filter (fun p => p.bevat op && !(true && p.zonderZiekte) && !([] : List Nat).contains p.oorzaak) = z.perioden.filter fun p => p.bevat op && !(false && p.zonderZiekte) && !([] : List Nat).contains p.oorzaak := List.filter_congr fun p hp => by simp [gewoon p hp]
    simp only [Ziekteverzuim.ziekdeel, this]
  have half (q r r' : Rat) : ({ van := 0, totEnMet := 0, duur := .perWeek 0, metLoon := 1 - q, zonderLoon := [(.nietInStaat true false, q), (.nietInStaat true true, r), (.nietInStaat false false, r')] } : Opbouwtijdvak).deel [] d = 1 := by
    have e0 : (Geenloonreden.nietInStaat true true).telt [] d = false := by cases d <;> decide
    have e0' : (Geenloonreden.nietInStaat false false).telt [] d = false := by cases d <;> decide
    have e : (Geenloonreden.nietInStaat true false).telt [] d = true := by cases d <;> decide
    have e1 : ((Geenloonreden.nietInStaat true false).regel == some Vakantieregel.zwangerschap || (Geenloonreden.nietInStaat true false).regel == some Vakantieregel.adoptie) = false := by decide
    have e2 : ((Geenloonreden.nietInStaat true false).regel == some Vakantieregel.zonderLoon) = true := by decide
    have e3 : ((Geenloonreden.nietInStaat true false).regel == some Vakantieregel.onderricht) = false := by decide
    simp [Opbouwtijdvak.deel, e, e0, e0', e1, e2, e3]
    grind
  have vol : (z.opbouwdag a n [] true op).deel [] d = 1 := by
    unfold Ziekteverzuim.opbouwdag
    simp only
    split
    · rw [k]; cases d <;> decide +kernel
    · split
      · rw [k, gelijk]; exact half _ _ _
      · rw [k]; cases d <;> decide +kernel
  refine ⟨vol, ?_⟩
  rw [vol, Rat.one_mul]
  unfold Ziekteverzuim.opbouwdag
  cases d <;> simp only [Opbouwtijdvak.perJaar] <;> split <;> (try split) <;> simp_all

/-- **Na 104 weken stopt het loon, maar niet de opbouw.** Is hij niet tegen zijn wil ziek, dan bouwt hij over het deel dat hij ziek is niets op. Voor de eerste ziektedag is hij niet ziek en heeft hij loon. Verlof zonder uitkering geeft geen opbouw, en valt ook niet terug op de regel voor ziekte. -/
theorem art7_635_lid1_naHetLoon (d : Vakantiedeel) : let z := voorbeeldverzuim; let half := { z with perioden := [{ van := 1, totEnMet := 2000, gemist := (1, 2) }] }; let verlof := { z with verlof := [⟨10, 20⟩] }
    let f (z : Ziekteverzuim) (wil uitkering : Bool) (op : Dag) := (z.opbouwdag (.perWeek 2400) 0 (if wil then [] else [1]) uitkering op).deel [] d
    z.recht 728 = true ∧ z.recht 729 = false ∧ f z true true 729 = 1 ∧ f z false true 728 = 1 ∧ f z false true 729 = 0 ∧ f half false true 729 = 1 / 2 ∧ f half true true 729 = 1 ∧ f z false true 0 = 1 ∧ (z.opbouwdag (.perWeek 2400) 0 [] true 0).zonderLoon = [] ∧
    (verlof.opbouwdag (.perWeek 2400) 0 [] true 10).zonderLoon = [(.zwangerschapOfBevalling true, 1)] ∧ f verlof true false 10 = 0 ∧ f verlof true false 20 = 0 ∧ f verlof true false 21 = 1 ∧ f verlof true false 9 = 1 := by cases d <;> decide +kernel

/-- **Wie door eigen opzet helemaal niet kan werken, krijgt door een tweede oorzaak geen volle dag opbouw.** Zij is ziek door opzet en mist ook de helft door haar zwangerschap: over die helft houdt zij loon en bouwt zij op, over de andere helft niet. Wie daarnaast half door zijn rug uitvalt, houdt die helft opbouw ook na 104 weken, als het loon stopt. -/
theorem art7_635_lid1_tweeOorzaken (d : Vakantiedeel) : let opzet : Ziekteperiode := { van := 1, totEnMet := 2000, oorzaak := 2 }; let zwanger : Ziekteperiode := { van := 1, totEnMet := 2000, gemist := (1, 2), zonderZiekte := true }
    let t (l : List Ziekteperiode) := ({ voorbeeldverzuim with perioden := l, verlies := [{ grond := .opzet, oorzaak := 2 }] } : Ziekteverzuim).opbouwdag (.perWeek 2400) 0 [2] true 10
    (t [opzet]).deel [] d = 0 ∧ (t [opzet, zwanger]).metLoon = 1 / 2 ∧ (t [opzet, zwanger]).deel [] d = 1 / 2 ∧ (t [zwanger]).deel [] d = 1 ∧
    (∀ op ∈ [728, 729], (({ voorbeeldverzuim with perioden := [{ van := 1, totEnMet := 2000, gemist := (1, 2) }, opzet], verlies := [{ grond := .opzet, oorzaak := 2 }] } : Ziekteverzuim).opbouwdag (.perWeek 2400) 0 [2] true op).deel [] d = 1 / 2) := by cases d <;> decide +kernel

/-- **Mist zij buiten het verlof haar werk alleen door haar zwangerschap, dan valt dat niet onder onderdeel d.** Zolang zij loon krijgt, bouwt zij gewoon op; stopt dat na 104 weken, dan niet meer. Is zij daarnaast voor de helft ziek, dan telt die helft wel. -/
theorem art7_635_lid1_zwangerschapBuitenVerlof (d : Vakantiedeel) : let p : Ziekteperiode := { van := 1, totEnMet := 2000, zonderZiekte := true }; let f (l : List Ziekteperiode) (op : Dag) := (({ voorbeeldverzuim with perioden := l } : Ziekteverzuim).opbouwdag (.perWeek 2400) 0 [] true op).deel [] d
    f [p] 728 = 1 ∧ f [p] 729 = 0 ∧ f [{ p with zonderZiekte := false }] 729 = 1 ∧ f [p, { van := 1, totEnMet := 2000, gemist := (1, 2) }] 729 = 1 / 2 ∧ f [{ p with gemist := (1, 2) }] 729 = 1 / 2 ∧
    (({ voorbeeldverzuim with perioden := [p, { van := 1, totEnMet := 2000, gemist := (1, 2) }] } : Ziekteverzuim).opbouwdag (.perWeek 2400) 0 [] true 729).zonderLoon = [(.nietInStaat true false, 1 / 2), (.nietInStaat true true, 1 / 2), (.nietInStaat false false, 0)] := by cases d <;> decide +kernel

end Wetgeving.BurgerlijkWetboek
