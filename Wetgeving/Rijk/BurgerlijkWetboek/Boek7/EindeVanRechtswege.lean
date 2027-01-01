import Basis.Terugrekenen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidBedingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagBegrippen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: einde van rechtswege, aanzeggen en stilzwijgend voortzetten (art. 7:667 en 7:668)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen.

**Lezingen.**
1. *Opzegging die de keten doorbreekt (7:667 lid 4).* Alleen een opzegging in een geval van art. 7:671 lid 1 onder a tot en met h of op grond van art. 40 Faillissementswet. Een opzegging met schriftelijke instemming staat in de aanhef van dat lid en telt niet mee, en een opzegging door de werknemer buiten faillissement ook niet.
2. *Het tijdstip van totstandkoming (7:667 lid 4).* De dag waarop de overeenkomst is gesloten. Andere lezing: de dag waarop het dienstverband inging.
3. *Uiterlijk een maand voordat (7:668 lid 1).* Tussen de aanzegging en het einde moet een hele maand liggen. De overeenkomst eindigt aan het einde van haar laatste dag: bij een contract tot en met 30 juni is 31 mei de uiterste dag. Andere lezing: een maand terug vanaf de laatste dag zelf, dus 30 mei.
   Deze telwijze is soms een dag strenger dan die andere lezing, doordat een korte maand ertussen zit: bij 30 mei is 29 april de uiterste dag en niet 30 april, en bij 28, 29 en 30 maart 2026 is het 27 februari en niet 28 februari (`art7_668_lid1_strenger`).
   De Algemene termijnenwet geldt niet voor terugrekenen.
4. *De dag waarop de verplichting is ontstaan (7:668 lid 3, ook voor art. 7:686a lid 4 onder e).* Die uiterste dag.
5. *Vanaf een maand na die dag (7:668 lid 3).* De eerste dag nadat de maand om is. Meestal is dat de dag na het einde van de overeenkomst. Doordat maanden niet even lang zijn, valt die dag soms op of kort voor de laatste dag: bij een contract tot en met 28 maart 2026 op 28 maart. De regel volgt de woorden. Andere lezing: altijd de dag na het einde.
6. *Naar rato (7:668 lid 3).* Het deel van de maand dat de aanzegging te laat was, in kalenderdagen: bij een contract tot en met 30 juni is elke dag een dertigste. Andere lezing: naar werkdagen.
7. *In het geheel niet en niet tijdig (7:668 lid 3 en 4).* Wie pas informeert als de overeenkomst al voorbij is, heeft het in het geheel niet gedaan. Wie te laat maar voor het einde informeert, is zijn verplichting niet tijdig nagekomen, maar wel nagekomen; lid 4 onder a geldt dan niet. Andere lezing: te laat is voor lid 4 ook niet nagekomen.
8. *Onderdeel a of b niet nagekomen (7:668 lid 4).* Eén van beide is genoeg. Wie aanzegt dat hij niet verdergaat en het contract dan toch laat doorlopen, heeft niets over de voorwaarden gezegd, en dan geldt lid 4 dus ook. Zo ook wie eerst voorwaarden aanzegde en daarna schreef dat hij niet doorgaat: zijn laatste woord voor het einde telt, ook als het na de uiterste dag van lid 1 kwam. Andere lezing: wie eenmaal voorwaarden heeft genoemd, heeft onderdeel b nagekomen.
9. *Dezelfde tijd (7:668 lid 4).* Duurde de overeenkomst een heel aantal maanden, dan hetzelfde aantal maanden; anders hetzelfde aantal dagen.
10. *Lid 4 onder b geldt tevens (7:668 lid 5).* De twee voorwaarden van lid 5 komen in de plaats van "zonder tegenspraak". Andere lezing: ook dan moeten partijen zonder tegenspraak doorgaan.
   Tijdig is de opzegging die is gedaan voordat de tijd was verstreken, ook als de overeenkomst daardoor pas later eindigt. Is opgezegd tegen 31 januari, dan loopt het contract van 31 december tot die dag door en is het niet voor een jaar voortgezet. Een opzegging van na die dag is niet tijdig: het contract is dan al voortgezet, en de opzegging geldt voor het voortgezette contract. Andere lezing: de opzegging is alleen tijdig als de termijn voor het einde van de tijd om was.
11. *Niet langer verschuldigd (7:668 lid 3).* De hele vergoeding vervalt zodra de werkgever failliet is, surseance heeft of in de schuldsanering zit, ook als zij al eerder verschuldigd was. Alleen een toestand die nog duurde op de dag vanaf wanneer de vergoeding verschuldigd zou zijn, of die later begon, telt. Was zij voor die dag voorbij, dan doet zij niets.
   Eindigt zij daarna, dan herleeft de vergoeding niet: "niet langer". Dat geldt voor alle drie gelijk. Andere lezing: de schuldsanering moet "van toepassing" zijn op de dag waarop wordt betaald, en daarna is de vergoeding weer verschuldigd. Een faillissement dat in hoger beroep is vernietigd, hoort niet in de invoer.
12. *Is opgevolgd door (7:667 lid 4).* Alleen de overeenkomst voor bepaalde tijd die het vaste contract zelf opvolgde, heeft opzegging nodig: de tekst spreekt van "een arbeidsovereenkomst voor bepaalde tijd" en daarna van "die opvolgende arbeidsovereenkomst". Zat er nog een contract van dezelfde partijen of een opvolgende werkgever tussen, dan volgt het laatste contract dat tussenliggende op en niet het vaste. Het zit er alleen tussen als het zelf het vaste opvolgde en door dit contract is opgevolgd; een contract dat nog loopt als dit begint, telt dus niet. Werk bij een vreemde werkgever zit er niet tussen, want dat volgt niet op.
   Andere lezing: elk tijdelijk contract dat binnen zes maanden na het vaste ingaat, of elk contract in de keten daarna, houdt de bescherming.
13. *Bij voortzetting (7:668 lid 1 onder b).* Of de werkgever voortzet, volgt uit wat hij het laatst op tijd heeft aangezegd. Zegde hij niet op tijd iets aan, dan schoot hij al tekort onder a. Trok hij een aanzegging met voorwaarden in en schreef hij later weer dat hij voortzet, dan moet hij de voorwaarden opnieuw noemen; dezelfde maatstaf geldt voor lid 4 (`voorwaardenAangezegd`). Andere lezing: de eerdere voorwaarden herleven dan.
14. *Voortgezet is dezelfde overeenkomst (7:667 lid 4 met 7:668 lid 4 en 5).* Wat "geacht [wordt] … te zijn voortgezet", is geen nieuw contract dat het vorige opvolgt. Was opzegging nodig omdat het op een vast contract volgde, dan blijft dat zo na elke voortzetting, en de opzegtermijn telt vanaf hetzelfde tijdstip (`Eindegeval.naVoortzetting`). Andere lezing: de voortzetting is een nieuwe overeenkomst en loopt na haar tijd vanzelf af.
   Voor het tellen van de contracten in art. 7:668a is elke voortzetting wel een volgende schakel (`art7_668a_en_7_668`); anders kon een werkgever een kort contract zonder einde laten doorlopen.
15. *Een ander einde op de laatste dag (7:667 lid 1).* Eindigt de overeenkomst op de laatste dag onmiddellijk, zoals door ontslag op staande voet of ontbinding, dan eindigt zij niet van rechtswege. Wordt zij opgezegd of met wederzijds goedvinden beëindigd *tegen* de laatste dag, dan is de afgesproken tijd wel verstreken: er verandert niets, en de aanzegplicht blijft. `Arbeidscontract.beeindigd` maakt dat onderscheid.
   Beslissend is of het einde van tevoren vaststond. Ontbindt de rechter in november met ingang van de laatste dag in december, dan duurt het contract gewoon de afgesproken tijd uit en geldt hetzelfde als bij een opzegging tegen die dag. Alleen wat op de laatste dag zelf wordt verklaard en meteen werkt, is een ander einde (`Dienstbeeindiging.van`). Andere lezing: een ontbinding is altijd een ander einde.
   Is geen opzegging nodig, dan eindigt het contract op zijn laatste dag, ook als iemand tegen een latere dag opzegt. Is opzegging wel nodig, dan eindigt het door de opzegging, op de dag waartegen is opgezegd. Een einde dat al vaststond, schuift nooit op naar later.
   Andere lezing: wie al tegen de laatste dag heeft opgezegd, hoeft niet meer aan te zeggen, want de werknemer weet dan genoeg.
16. *De voorwaarden na de tijd (7:668 lid 4).* Heeft de werkgever voorwaarden aangezegd en daar voor het einde niet op teruggekomen (lezing 7 en 8), en werkt de werknemer zonder tegenspraak door, dan gelden de aangezegde voorwaarden. Protesteert hij, dan volgt uit een brief van de werkgever alleen nog niets. Ook bij een contract waarvoor lid 1 niet geldt, en als de gevolgen uitdrukkelijk zijn geregeld of is opgezegd, zegt dit artikel niets, en beslist wat partijen afspraken.

**Invoer.** Loopt een contract waarvoor geen opzegging nodig is door zonder goede aanzegging (7:668 lid 4), voer dan in de andere regels het contract na `Eindegeval.naVoortzetting` in; dat partijen doorgaan, is een feit dat zij niet kunnen afleiden. Alleen de voortzetting van lid 5 passen zij zelf toe (`Opzegduur.opDag`).
Wat volgens de wet of het gebruik over opzeggen geldt (7:667 lid 2 onder b). Het loon van 7:668 lid 3 en 6 volgt uit een algemene maatregel van bestuur die nog niet in Lean staat.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenEerder)

/-! ## Is opzegging nodig? (art. 7:667 lid 1, 2 en 6) -/

/-- Waarom ook bij een overeenkomst voor bepaalde tijd "voorafgaande opzegging" nodig kan zijn (art. 7:667 lid 2). -/
@[artikel "7:667" 2]
structure Opzegvereiste where
  /-- a: "indien zulks bij schriftelijk aangegane overeenkomst is bepaald". -/
  schriftelijkBepaald : Bool := false
  /-- b: "volgens de wet of het gebruik" behoort opzegging plaats te vinden. -/
  wetOfGebruik : Bool := false
  /-- b: daarvan is "bij schriftelijk aangegane overeenkomst" afgeweken. -/
  schriftelijkAfgeweken : Bool := false
  /-- b: afwijken is hier "geoorloofd". -/
  afwijkenGeoorloofd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:667 lid 2: is opzegging nodig, hoewel de tijd is verstreken? -/
@[artikel "7:667" 2]
def Opzegvereiste.nodig (v : Opzegvereiste) : Bool := v.schriftelijkBepaald || (v.wetOfGebruik && !(v.schriftelijkAfgeweken && v.afwijkenGeoorloofd))

/-- **Schrijft het gebruik opzegging voor, dan helpt alleen een geoorloofde afspraak op papier.** Staat in het contract zelf dat moet worden opgezegd, dan is dat altijd nodig. -/
theorem art7_667_lid2_gevallen (w a g : Bool) : Opzegvereiste.nodig {} = false ∧ Opzegvereiste.nodig ⟨true, w, a, g⟩ = true ∧ Opzegvereiste.nodig ⟨false, true, false, g⟩ = true ∧
    Opzegvereiste.nodig ⟨false, true, true, false⟩ = true ∧ Opzegvereiste.nodig ⟨false, true, true, true⟩ = false ∧ Opzegvereiste.nodig ⟨false, false, a, g⟩ = false := by
  cases w <;> cases a <;> cases g <;> decide

/-! ## Een beding dat de overeenkomst laat eindigen (art. 7:667 lid 7 en 8) -/

/-- Waarom de arbeidsovereenkomst volgens een beding van rechtswege eindigt. -/
@[artikel "7:667" 4, artikel "7:667" 7, artikel "7:667" 8]
inductive Eindigingsbeding where
  /-- Lid 7: "het in het huwelijk treden van de werknemer". -/
  | huwelijk
  /-- Lid 7: "het aangaan van een geregistreerd partnerschap door de werknemer". -/
  | geregistreerdPartnerschap
  /-- Lid 8. -/
  | zwangerschap
  /-- Lid 8. -/
  | bevalling
  /-- Lid 4: "het bereiken van de pensioengerechtigde leeftijd van de werknemer". -/
  | pensioenleeftijd
  /-- Iets waarover art. 7:667 zwijgt. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:667 lid 7 en 8: hoe dwingend het is. Elk zo'n beding "is nietig", waar het ook in staat. -/
@[artikel "7:667" 7, artikel "7:667" 8]
def Eindigingsbeding.dwang : Eindigingsbeding → Arbeidsdwang
  | .huwelijk | .geregistreerdPartnerschap | .zwangerschap | .bevalling => .dwingend (some .nietig)
  | .pensioenleeftijd | .anders => .regelend

/-- Art. 7:667 lid 7 en 8: eindigt de overeenkomst op dag `op`, nu gebeurt wat het beding noemt? Bij een ander beding zegt art. 7:667 niet dat het ongeldig is; of een andere regel dat wel doet, staat hier niet. -/
@[artikel "7:667" 7, artikel "7:667" 8]
def Eindigingsbeding.eindeOp (b : Eindigingsbeding) (bron : Afspraakbron) (op : Dag) : Option Dag := if b.dwang.beding bron true == .nietig then none else some op

/-- **Trouwen of een kind krijgen kost niemand zijn baan, ook niet als het in de cao staat.** Een pensioenbeding verbiedt art. 7:667 niet. -/
theorem art7_667_lid7_lid8 (bron : Afspraakbron) (op : Dag) : (∀ b ∈ [Eindigingsbeding.huwelijk, .geregistreerdPartnerschap, .zwangerschap, .bevalling], b.eindeOp bron op = none) ∧
    Eindigingsbeding.pensioenleeftijd.eindeOp bron op = some op := by
  cases bron <;> simp [Eindigingsbeding.eindeOp, Eindigingsbeding.dwang, Arbeidsdwang.beding]

/-! ## Bepaalde tijd na onbepaalde tijd (art. 7:667 lid 4 en 5) -/

/-- Hoe een overeenkomst voor onbepaalde tijd is geëindigd (art. 7:667 lid 4). -/
@[artikel "7:667" 4]
inductive OnbepaaldEinde where
  /-- Door de werkgever opgezegd in een geval van art. 7:671 lid 1 onder a tot en met h. -/
  | opgezegd (route : OpzegrouteZonderInstemming)
  /-- Door de werkgever opgezegd met schriftelijke instemming van de werknemer (art. 7:671 lid 1, aanhef). -/
  | opgezegdMetInstemming
  /-- Door de werknemer opgezegd, buiten art. 40 Faillissementswet. -/
  | opgezegdDoorWerknemer
  /-- Opgezegd op grond van art. 40 Faillissementswet, door de curator of door de werknemer. -/
  | opgezegdInFaillissement
  /-- "door ontbinding door de rechter" -/
  | ontbonden
  | wederzijdsGoedvinden
  /-- "op grond van een daartoe strekkend beding" -/
  | beding (b : Eindigingsbeding)
  deriving DecidableEq, Repr

vereist Faillissementswet art "40" voor OnbepaaldEinde omdat "art. 7:667 lid 4: opzegging in faillissement"

/-- Art. 7:667 lid 4, eerste en derde zin: laat deze manier van eindigen toe dat het volgende contract voor bepaalde tijd vanzelf afloopt? -/
@[artikel "7:667" 4]
def OnbepaaldEinde.bevrijdt : OnbepaaldEinde → Bool
  | .opgezegd _ | .opgezegdInFaillissement | .ontbonden | .beding .pensioenleeftijd => true
  | .opgezegdMetInstemming | .opgezegdDoorWerknemer | .wederzijdsGoedvinden | .beding _ => false

/-- Een overeenkomst, met wat ervoor kwam. -/
@[artikel "7:667" 1, artikel "7:667" 2, artikel "7:667" 4, artikel "7:667" 5]
structure Eindegeval where
  dienst : Arbeidscontract
  vereiste : Opzegvereiste := {}
  /-- De eerdere overeenkomsten voor onbepaalde tijd van dezelfde werknemer, en hoe zij eindigden. Ook een overeenkomst die volgens art. 7:668a als zodanig geldt, hoort hierbij. -/
  eerder : List (Arbeidscontract × OnbepaaldEinde) := []
  /-- Andere overeenkomsten van de werknemer, zoals tijdelijke contracten die tussen het vaste contract en dit contract zaten (lid 4: "is opgevolgd door"). -/
  andere : List Arbeidscontract := []
  /-- Lid 5: werkgevers die elkaars opvolger zijn. -/
  opvolgers : List (Nat × Nat) := []
  /-- Is `dienst` volgens art. 7:668 lid 4 of 5 de voortzetting van een eerdere overeenkomst, dan die overeenkomst; bij meer voortzettingen de eerste (lezing 14). -/
  oorsprong : Option Arbeidscontract := none
  /-- De dag waarop het einde in `dienst.andersGeeindigd` is opgezegd of verklaard; `none`: onbekend, en dan geldt het als tijdig (art. 7:668 lid 5). -/
  opgezegdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- De overeenkomst zoals partijen haar sloten, van voor een voortzetting volgens art. 7:668 lid 4 of 5. -/
@[artikel "7:667" 4, artikel "7:668" 4]
def Eindegeval.gesloten (g : Eindegeval) : Arbeidscontract := g.oorsprong.getD g.dienst

/-- Art. 7:667 lid 4 en 5: is het contract `vast` door dit contract zelf opgevolgd? Niet als er een ander contract tussen zat, dat het vaste opvolgde en zelf door dit contract is opgevolgd. -/
@[artikel "7:667" 4, artikel "7:667" 5]
def Eindegeval.volgtZelfOp (g : Eindegeval) (vast : Arbeidscontract) : Bool :=
  let m : Opvolgmaat := { opvolgers := g.opvolgers }
  m.volgtOp vast g.gesloten && !(g.andere ++ g.eerder.map (·.1)).any fun t => m.volgtOp vast t && m.volgtOp t g.gesloten

/-- Art. 7:667 lid 4 en 5: de overeenkomst voor onbepaalde tijd die door dit contract voor bepaalde tijd is opgevolgd, als daarom opzegging nodig is. -/
@[artikel "7:667" 4, artikel "7:667" 5]
def Eindegeval.onbepaaldeVoorganger (g : Eindegeval) : Option Arbeidscontract :=
  if g.dienst.bepaaldeTijd then (g.eerder.find? fun (d, e) => !d.bepaaldeTijd && !e.bevrijdt && g.volgtZelfOp d).map (·.1) else none

/-- Art. 7:667 lid 1, 2, 4 en 6: is voor het einde van deze overeenkomst opzegging nodig? -/
@[artikel "7:667" 1, artikel "7:667" 2, artikel "7:667" 4, artikel "7:667" 6]
def Eindegeval.opzeggingNodig (g : Eindegeval) : Bool := !g.dienst.bepaaldeTijd || g.vereiste.nodig || g.onbepaaldeVoorganger.isSome

/-- Art. 7:667 lid 1: de laatste dag van de overeengekomen tijd, als die "is verstreken". `none`: de overeenkomst was al anders geëindigd, eerder of op die laatste dag zelf (lezing 15), zij heeft geen einde, of de dag is nog niet bekend. -/
@[artikel "7:667" 1, artikel "7:668" 4]
def Arbeidscontract.tijdVerstrekenOp (d : Arbeidscontract) : Option Dag := d.duur.laatste.filter fun e => d.andersGeeindigd.all (e < ·)

/-- Hoe partijen of de rechter een overeenkomst voor het einde van de tijd, of op de laatste dag, laten eindigen (lezing 15). -/
@[artikel "7:667" 1]
inductive Dienstbeeindiging where
  /-- Van tevoren bepaald: opgezegd, met wederzijds goedvinden beëindigd of ontbonden tegen deze dag. De overeenkomst duurt tot en met die dag. -/
  | tegen (dag : Dag)
  /-- Met onmiddellijke ingang op deze dag, zoals ontslag op staande voet. -/
  | onmiddellijk (dag : Dag)
  deriving DecidableEq, Repr

/-- De dag waarop het einde ingaat. -/
@[artikel "7:667" 1]
def Dienstbeeindiging.dag : Dienstbeeindiging → Dag
  | .tegen d | .onmiddellijk d => d

/-- Een einde dat op dag `verklaard` is verklaard of uitgesproken en op dag `gaatIn` ingaat (lezing 15). -/
@[artikel "7:667" 1]
def Dienstbeeindiging.van (verklaard gaatIn : Dag) : Dienstbeeindiging := if verklaard < gaatIn then .tegen gaatIn else .onmiddellijk gaatIn

/-- Art. 7:667 lid 1: het contract na deze beëindiging. `opzeggingNodig`: voor het einde is opzegging nodig (`Eindegeval.opzeggingNodig`). Zo niet, dan eindigt het uiterlijk op de afgesproken laatste dag, en is een einde tegen die dag geen ander einde dan het verstrijken van de tijd. Een eerder einde blijft staan. -/
@[artikel "7:667" 1, artikel "7:667" 2]
def Arbeidscontract.beeindigd (d : Arbeidscontract) (b : Dienstbeeindiging) (opzeggingNodig : Bool := !d.bepaaldeTijd) : Arbeidscontract :=
  let vanzelf := !opzeggingNodig && d.duur.laatste.any fun l => decide (l < b.dag) || b == .tegen l
  if vanzelf || d.andersGeeindigd.any (· ≤ b.dag) then d else { d with andersGeeindigd := some b.dag }

/-- Art. 7:667 lid 1, 2, 4 en 6: hetzelfde voor de overeenkomst met haar voorgeschiedenis, waaruit volgt of opzegging nodig is. `verklaardOp`: de dag van de opzegging; bij een onmiddellijk einde is dat de dag zelf. Was er al eerder opgezegd, dan blijft voor art. 7:668 lid 5 de vroegste verklaring tellen; is een van beide dagen onbekend, dan geldt het einde als tijdig opgezegd. -/
@[artikel "7:667" 1, artikel "7:667" 2, artikel "7:667" 4, artikel "7:667" 6]
def Eindegeval.beeindigd (g : Eindegeval) (b : Dienstbeeindiging) (verklaardOp : Option Dag := none) : Eindegeval :=
  let d := g.dienst.beeindigd b g.opzeggingNodig
  let nieuw := match b with
    | .onmiddellijk dag => some dag
    | .tegen _ => verklaardOp
  if d.andersGeeindigd.isNone then g else { g with dienst := d, opgezegdOp := if g.dienst.andersGeeindigd.isNone then nieuw else match g.opgezegdOp, nieuw with
    | some x, some y => some (min x y)
    | _, _ => none }

/-- Art. 7:667 lid 1: de laatste dag van de overeenkomst, als zij van rechtswege eindigt. `none`: zij eindigt niet van rechtswege, of de tijd is niet verstreken. -/
@[artikel "7:667" 1]
def Eindegeval.vanRechtswege (g : Eindegeval) : Option Dag := if g.opzeggingNodig then none else g.dienst.tijdVerstrekenOp

/-- De laatste dag van de overeenkomst, voor zover die vaststaat: omdat de tijd verstrijkt (art. 7:667 lid 1) of omdat zij tegen die dag is beëindigd; de vroegste telt. `none`: er is voor het einde nog opzegging nodig (art. 7:667 lid 2, 4 en 6), of het einde is niet bekend. -/
@[artikel "7:667" 1, artikel "7:667" 2, artikel "7:667" 4, artikel "7:667" 6]
def Eindegeval.vaststaandEinde (g : Eindegeval) : Option Dag := ((if g.opzeggingNodig then none else g.dienst.duur.laatste).toList ++ g.dienst.andersGeeindigd.toList).min?

/-- De laatste dag van de overeenkomst, als die voor dag `op` ligt: dan is er op dag `op` niets meer op te zeggen. -/
@[artikel "7:667" 1, artikel "7:672" 11, artikel "7:677" 1]
def Eindegeval.geeindigdVoor (g : Eindegeval) (op : Dag) : Option Dag := g.vaststaandEinde.filter (· < op)

/-- Dag `e`, of de eerdere dag waarop het contract los van de opzegging tegen dag `tegen` al was beëindigd. Zo telt het loon na een te vroege opzegging nooit verder dan de overeenkomst had geduurd. Een einde op dag `tegen` zelf is dat van de opzegging en telt niet. -/
@[artikel "7:672" 11, artikel "7:677" 3, artikel "7:677" 4]
def Arbeidscontract.tenLaatste (d : Arbeidscontract) (tegen e : Dag) : Dag := (d.andersGeeindigd.filter (· != tegen)).elim e (min e)

/-- Art. 7:667 lid 4, tweede zin: de dag vanaf wanneer de duur voor de opzegtermijn van art. 7:672 lid 2 telt. -/
@[artikel "7:667" 4]
def Eindegeval.opzegtermijnVanaf (g : Eindegeval) : Dag := (g.onbepaaldeVoorganger.map (·.aangegaan)).getD g.gesloten.aangegaan

/-- **Onbepaalde tijd eindigt nooit vanzelf**, wat er ook is afgesproken over opzeggen; een tijdelijk contract wel, tenzij een van de regels opzegging vraagt of het al eerder is geëindigd. -/
theorem art7_667_lid1_lid6 (i e : Dag) (h : i < e) (v : Opzegvereiste) (l : List (Arbeidscontract × OnbepaaldEinde)) : let d : Arbeidscontract := { ingang := i, duur := .totEnMet e }
    ({ dienst := { ingang := i }, vereiste := v, eerder := l } : Eindegeval).opzeggingNodig = true ∧ ({ dienst := { ingang := i }, vereiste := v, eerder := l } : Eindegeval).vanRechtswege = none ∧
    ({ dienst := d } : Eindegeval).vanRechtswege = some e ∧ ({ dienst := d, vereiste := { schriftelijkBepaald := true } } : Eindegeval).vanRechtswege = none ∧
    ({ dienst := { d with andersGeeindigd := some i } } : Eindegeval).vanRechtswege = none := by
  simp [Eindegeval.opzeggingNodig, Eindegeval.vanRechtswege, Arbeidscontract.tijdVerstrekenOp, Eindegeval.onbepaaldeVoorganger, Arbeidscontract.bepaaldeTijd, Opzegvereiste.nodig, Dienstduur.laatste, Option.filter]
  exact Nat.le_of_lt h

/-- Een vast contract van 2016 tot en met 31 januari 2026, gevolgd door een tijdelijk contract dat ingaat op `ingang` bij werkgever `w`. -/
def voorbeeldVastDanTijdelijk (e : OnbepaaldEinde) (ingang : Datum) (w : Nat) (opvolgers : List (Nat × Nat)) : Eindegeval :=
  { dienst := { ingang := ingang.nr, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩), werkgever := w }, opvolgers := opvolgers,
    eerder := [({ ingang := Datum.nr ⟨2016, 3, 1⟩, aangegaan := Datum.nr ⟨2016, 2, 10⟩, andersGeeindigd := some (Datum.nr ⟨2026, 1, 31⟩) }, e)] }

/-- **Een vast contract inruilen voor een tijdelijk contract kost de werknemer zijn bescherming niet.** Spraken zij samen het einde af, zegde hij zelf op of stemde hij met de opzegging in, dan loopt het tijdelijke contract niet vanzelf af, en de opzegtermijn rekent vanaf het sluiten van het vaste contract. Ontbond de rechter, was er toestemming of stopte hij met pensioen volgens een beding, dan loopt het wel vanzelf af. -/
theorem art7_667_lid4_einde (r : OpzegrouteZonderInstemming) : let g (e : OnbepaaldEinde) := voorbeeldVastDanTijdelijk e ⟨2026, 2, 1⟩ 0 []
    (∀ e ∈ [OnbepaaldEinde.opgezegdMetInstemming, .opgezegdDoorWerknemer, .wederzijdsGoedvinden, .beding .anders], (g e).opzeggingNodig = true ∧ (g e).vanRechtswege = none ∧ (g e).opzegtermijnVanaf = Datum.nr ⟨2016, 2, 10⟩) ∧
    (∀ e ∈ [OnbepaaldEinde.opgezegd r, .opgezegdInFaillissement, .ontbonden, .beding .pensioenleeftijd], (g e).opzeggingNodig = false ∧ (g e).vanRechtswege = some (Datum.nr ⟨2026, 12, 31⟩) ∧ (g e).opzegtermijnVanaf = Datum.nr ⟨2026, 2, 1⟩) := by
  cases r <;> decide +kernel

/-- **Ruim een half jaar ertussen verbreekt de band**, en een nieuwe werkgever telt alleen mee als hij de opvolger is. Was het eerste contract ook tijdelijk, dan geldt lid 4 niet. -/
theorem art7_667_lid4_lid5_grenzen : let n (d : Datum) (w : Nat) (o : List (Nat × Nat)) := (voorbeeldVastDanTijdelijk .wederzijdsGoedvinden d w o).opzeggingNodig
    n ⟨2026, 8, 1⟩ 0 [] = true ∧ n ⟨2026, 8, 2⟩ 0 [] = false ∧ n ⟨2026, 2, 1⟩ 1 [] = false ∧ n ⟨2026, 2, 1⟩ 1 [(0, 1)] = true ∧ n ⟨2026, 8, 2⟩ 1 [(0, 1)] = false ∧
    ({ dienst := { ingang := Datum.nr ⟨2026, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) },
       eerder := [({ ingang := Datum.nr ⟨2025, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 1, 31⟩) }, .wederzijdsGoedvinden)] } : Eindegeval).opzeggingNodig = false := by decide +kernel

/-- **Alleen het eerste tijdelijke contract na het vaste is beschermd.** Het tweede volgt op het eerste tijdelijke contract, ook als het nog binnen zes maanden na het vaste ingaat. Een baan bij een vreemde werkgever ertussen maakt niets uit, bij een opvolger wel. Ontbond de rechter een tweede vast contract, dan helpt het eerste niet meer. -/
theorem art7_667_lid4_tussencontract : let vast : Arbeidscontract := { ingang := Datum.nr ⟨2016, 3, 1⟩, andersGeeindigd := some (Datum.nr ⟨2026, 1, 31⟩) }
    let tussen (w : Nat) : Arbeidscontract := { ingang := Datum.nr ⟨2026, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩), werkgever := w }
    let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 4, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) }, eerder := [(vast, .wederzijdsGoedvinden)] }
    g.opzeggingNodig = true ∧ { g with andere := [tussen 0] }.opzeggingNodig = false ∧ { g with andere := [tussen 1] }.opzeggingNodig = true ∧ { g with andere := [tussen 1], opvolgers := [(0, 1)] }.opzeggingNodig = false ∧
    { g with andere := [g.dienst] }.opzeggingNodig = true ∧ { g with dienst := tussen 0, andere := [g.dienst] }.opzeggingNodig = true ∧
    { g with eerder := (vast, .wederzijdsGoedvinden) :: [({ ingang := Datum.nr ⟨2026, 2, 1⟩, andersGeeindigd := some (Datum.nr ⟨2026, 3, 31⟩) }, .ontbonden)] }.opzeggingNodig = false := by decide +kernel

/-- **Alleen een contract dat er echt tussen zat, neemt de bescherming weg.** Liep een ander contract nog door toen dit begon, dan volgt dit contract het vaste op en niet dat andere. Zo ook als werkgever 1 en werkgever 2 elk opvolger zijn van werkgever 0, maar niet van elkaar; zijn zij dat wel, dan zit het contract bij 1 er wel tussen. -/
theorem art7_667_lid4_nietErtussen : let t (tot : Datum) (w : Nat) : Arbeidscontract := { ingang := Datum.nr ⟨2026, 2, 1⟩, duur := .totEnMet tot.nr, werkgever := w }
    let nodig (w : Nat) (o : List (Nat × Nat)) (t : Arbeidscontract) := { voorbeeldVastDanTijdelijk .wederzijdsGoedvinden ⟨2026, 4, 1⟩ w o with andere := [t] }.opzeggingNodig
    nodig 0 [] (t ⟨2026, 12, 31⟩ 0) = true ∧ nodig 0 [] (t ⟨2026, 4, 1⟩ 0) = true ∧ nodig 0 [] (t ⟨2026, 3, 31⟩ 0) = false ∧
    nodig 2 [(0, 1), (0, 2)] (t ⟨2026, 3, 31⟩ 1) = true ∧ nodig 2 [(0, 1), (0, 2), (1, 2)] (t ⟨2026, 3, 31⟩ 1) = false := by decide +kernel

/-! ## Tussentijds opzeggen (art. 7:667 lid 3) -/

/-- Art. 7:667 lid 3: kan de overeenkomst worden opgezegd tegen dag `tegen`? Een overeenkomst voor bepaalde tijd "slechts tussentijds … indien voor ieder der partijen dat recht schriftelijk is overeengekomen". Of de opzegging verder rechtsgeldig is, zeggen andere artikelen. -/
@[artikel "7:667" 3]
def Arbeidscontract.opzegbaarTegen (d : Arbeidscontract) (tegen : Dag) : Bool :=
  !d.bepaaldeTijd || (d.tussentijds.contains .werkgever && d.tussentijds.contains .werknemer) || d.duur.laatste.any (· ≤ tegen)

/-- **Een recht om eerder op te zeggen dat alleen de werkgever heeft, heeft niemand.** Tegen de laatste dag van het contract is opzeggen niet tussentijds. Een vast contract is altijd opzegbaar. -/
theorem art7_667_lid3_beiden (i e t : Dag) (h : t < e) : let d (wie : List Arbeidspartij) : Arbeidscontract := { ingang := i, duur := .totEnMet e, tussentijds := wie }
    (d []).opzegbaarTegen t = false ∧ (d [.werkgever]).opzegbaarTegen t = false ∧ (d [.werknemer]).opzegbaarTegen t = false ∧ (d [.werknemer, .werkgever]).opzegbaarTegen t = true ∧
    (d []).opzegbaarTegen e = true ∧ ({ ingang := i } : Arbeidscontract).opzegbaarTegen t = true := by
  simp [Arbeidscontract.opzegbaarTegen, Arbeidscontract.bepaaldeTijd, Dienstduur.laatste]
  omega

/-- **Loopt een contract tot het einde van een project en is dat nog niet in zicht, dan is elke opzegging tussentijds.** -/
theorem art7_667_lid3_project (i t : Dag) (s : Bool) : ({ ingang := i, duur := .nietKalender s none } : Arbeidscontract).opzegbaarTegen t = false := by
  simp [Arbeidscontract.opzegbaarTegen, Arbeidscontract.bepaaldeTijd, Dienstduur.laatste]

/-! ## Aanzeggen (art. 7:668 lid 1 en 2) -/

/-- Art. 7:668 lid 2: is lid 1 niet van toepassing? a: bij het aangaan is schriftelijk een einde zonder kalenderdatum overeengekomen; b: "een periode korter dan zes maanden". -/
@[artikel "7:668" 2]
def art7_668_lid2_uitgezonderd (d : Arbeidscontract) : Bool := d.voorKorterDan 6 || match d.duur with
  | .nietKalender schriftelijk _ => schriftelijk
  | _ => false

/-- "uiterlijk een maand voordat" een overeenkomst met laatste dag `laatste` eindigt: de laatste dag waarop nog een hele maand resteert. -/
@[artikel "7:668" 1]
def uiterlijkeAanzegdag (laatste : Dag) : Dag := maandenEerder (laatste + 1) 1 - 1

/-- Art. 7:668 lid 1 en 2: de uiterste dag om te informeren, en daarmee de dag waarop de verplichting is ontstaan (lid 3 en art. 7:686a lid 4 onder e). `none`: er is geen verplichting. -/
@[artikel "7:668" 1, artikel "7:668" 2, artikel "7:668" 3]
def Eindegeval.aanzegplichtOp (g : Eindegeval) : Option Dag := if art7_668_lid2_uitgezonderd g.dienst then none else g.vanRechtswege.map uiterlijkeAanzegdag

/-- **Loopt een contract tot en met 30 juni, dan moet de werknemer het uiterlijk op 31 mei weten.** Bij 31 maart is dat 28 februari, in een schrikkeljaar 29 februari, en bij 28 februari is het 31 januari. -/
theorem art7_668_lid1_uiterlijk : let u (d : Datum) := uiterlijkeAanzegdag d.nr
    u ⟨2026, 6, 30⟩ = Datum.nr ⟨2026, 5, 31⟩ ∧ u ⟨2026, 3, 31⟩ = Datum.nr ⟨2026, 2, 28⟩ ∧ u ⟨2028, 3, 31⟩ = Datum.nr ⟨2028, 2, 29⟩ ∧ u ⟨2026, 2, 28⟩ = Datum.nr ⟨2026, 1, 31⟩ ∧
    u ⟨2026, 9, 14⟩ = Datum.nr ⟨2026, 8, 14⟩ ∧ u ⟨2026, 12, 31⟩ = Datum.nr ⟨2026, 11, 30⟩ := by decide +kernel

/-- **Na een korte maand is deze telwijze een dag strenger dan een maand terugtellen vanaf de laatste dag.** Bij 30 mei 29 april in plaats van 30 april, en bij 30 maart 27 februari in plaats van 28 februari. Bij 30 juni is zij juist een dag ruimer. -/
theorem art7_668_lid1_strenger : let paar (d : Datum) := (uiterlijkeAanzegdag d.nr, maandenEerder d.nr 1)
    paar ⟨2026, 5, 30⟩ = (Datum.nr ⟨2026, 4, 29⟩, Datum.nr ⟨2026, 4, 30⟩) ∧ paar ⟨2026, 3, 30⟩ = (Datum.nr ⟨2026, 2, 27⟩, Datum.nr ⟨2026, 2, 28⟩) ∧ paar ⟨2026, 3, 29⟩ = (Datum.nr ⟨2026, 2, 27⟩, Datum.nr ⟨2026, 2, 28⟩) ∧
    paar ⟨2026, 3, 28⟩ = (Datum.nr ⟨2026, 2, 27⟩, Datum.nr ⟨2026, 2, 28⟩) ∧ paar ⟨2026, 6, 30⟩ = (Datum.nr ⟨2026, 5, 31⟩, Datum.nr ⟨2026, 5, 30⟩) := by decide +kernel

/-- **Bij een contract van zes maanden moet de werkgever aanzeggen, een dag korter niet.** Is op papier afgesproken dat het tot het einde van een project duurt, dan hoeft het ook niet; was dat mondeling, dan wel. Waar opzegging nodig is, eindigt niets van rechtswege en is er geen aanzegplicht. -/
theorem art7_668_lid2_uitzonderingen : let g (d : Dienstduur) (v : Opzegvereiste) : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := d }, vereiste := v }
    let eind := Datum.nr ⟨2026, 6, 30⟩; let dag := some (Datum.nr ⟨2026, 5, 31⟩)
    (g (.totEnMet eind) {}).aanzegplichtOp = dag ∧ (g (.totEnMet (eind - 1)) {}).aanzegplichtOp = none ∧ (g (.nietKalender true (some eind)) {}).aanzegplichtOp = none ∧
    (g (.nietKalender false (some eind)) {}).aanzegplichtOp = dag ∧ (g (.totEnMet eind) { schriftelijkBepaald := true }).aanzegplichtOp = none ∧ (g .onbepaald {}).aanzegplichtOp = none := by decide +kernel

/-- Dezelfde duur, zoals art. 7:652 haar voor de proeftijd bekijkt. De dag waarop een project later blijkt af te lopen, is daar geen afgesproken uiterste dag. -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:667" 1]
def Dienstduur.alsContractduur : Dienstduur → Contractduur
  | .onbepaald => .onbepaald
  | .totEnMet l => .totDatum l
  | .nietKalender .. => .zonderDatum none

/-- Het contract zoals art. 7:652 ernaar kijkt, zonder eerdere overeenkomsten. -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 6]
def Arbeidscontract.voorProeftijd (d : Arbeidscontract) : Proeftijdcontract := { van := d.ingang, aangegaan := d.aangegaan, duur := d.duur.alsContractduur, werkgever := d.werkgever }

/-- **Een contract van precies zes maanden heeft van beide regels de nadelen voor de werkgever: hij moet aanzeggen en mag geen proeftijd afspreken.** Een dag korter hoeft hij niet aan te zeggen, een dag langer mag hij een maand proeftijd bedingen. Een vast contract kent geen aanzegging en twee maanden proeftijd. -/
theorem art7_668_en_7_652 : let v (d : Dienstduur) := let c : Arbeidscontract := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := d }; (({ dienst := c } : Eindegeval).aanzegplichtOp.isSome, c.voorProeftijd.wettelijkMaximum); let eind := Datum.nr ⟨2026, 6, 30⟩
    v (.totEnMet (eind - 1)) = (false, 0) ∧ v (.totEnMet eind) = (true, 0) ∧ v (.totEnMet (eind + 1)) = (true, 1) ∧ v .onbepaald = (false, 2) ∧ v (.nietKalender true none) = (false, 1) ∧ v (.nietKalender false (some eind)) = (true, 1) := by decide +kernel

/-- Een bericht van de werkgever over het vervolg (art. 7:668 lid 1). -/
@[artikel "7:668" 1]
structure Aanzegging where
  op : Dag
  schriftelijk : Bool := true
  /-- a: of hij de overeenkomst voortzet. `none`: daarover zegt het bericht niets. -/
  voortzetten : Option Bool
  /-- b: het noemt "de voorwaarden waaronder hij de arbeidsovereenkomst wil voortzetten". -/
  voorwaarden : Bool := false
  deriving DecidableEq, Repr

/-- De onderdelen van art. 7:668 lid 1. -/
@[artikel "7:668" 1]
inductive Aanzegonderdeel where
  /-- a: "over het al dan niet voortzetten". -/
  | alDanNiet
  /-- b: "bij voortzetting, over de voorwaarden". -/
  | voorwaarden
  deriving DecidableEq, Repr

/-- Gaat dit bericht schriftelijk over het onderdeel? -/
@[artikel "7:668" 1]
def Aanzegging.over (a : Aanzegging) : Aanzegonderdeel → Bool
  | .alDanNiet => a.schriftelijk && a.voortzetten.isSome
  | .voorwaarden => a.schriftelijk && a.voorwaarden

/-- De eerste dag, tot en met dag `tot`, waarop de werkgever schriftelijk over dit onderdeel informeerde. -/
@[artikel "7:668" 1]
def eersteAanzegging (berichten : List Aanzegging) (o : Aanzegonderdeel) (tot : Dag) : Option Dag := ((berichten.filter fun a => a.over o && decide (a.op ≤ tot)).map (·.op)).min?

/-- Zegde de werkgever tot en met dag `tot` schriftelijk aan dat hij voortzet, zonder daar later in die tijd op terug te komen? -/
@[artikel "7:668" 1]
def voortzettingAangezegd (berichten : List Aanzegging) (tot : Dag) : Bool :=
  let zegt (a : Aanzegging) (ja : Bool) : Bool := a.schriftelijk && a.voortzetten == some ja && decide (a.op ≤ tot)
  berichten.any fun a => zegt a true && !berichten.any fun b => zegt b false && decide (a.op < b.op)

/-- Zegde de werkgever tot en met dag `tot` schriftelijk voorwaarden aan, zonder daarna in die tijd te schrijven dat hij niet voortzet? -/
@[artikel "7:668" 1, artikel "7:668" 4]
def voorwaardenAangezegd (berichten : List Aanzegging) (tot : Dag) : Bool :=
  let nee (a : Aanzegging) : Bool := a.schriftelijk && a.voortzetten == some false && decide (a.op ≤ tot)
  berichten.any fun a => a.over .voorwaarden && decide (a.op ≤ tot) && !nee a && !berichten.any fun b => nee b && decide (a.op < b.op)

/-- Art. 7:668 lid 1: kwam de werkgever zijn verplichting op tijd na? Onderdeel b telt alleen "bij voortzetting", en of hij voortzet, zegt zijn eigen aanzegging. Zonder verplichting is hij niets tekortgeschoten. -/
@[artikel "7:668" 1]
def Eindegeval.tijdigAangezegd (g : Eindegeval) (berichten : List Aanzegging) : Bool := match g.aanzegplichtOp with
  | none => true
  | some u => (eersteAanzegging berichten .alDanNiet u).isSome && (!voortzettingAangezegd berichten u || voorwaardenAangezegd berichten u)

/-- Een jaarcontract over 2026. -/
def voorbeeldJaarcontract : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) } }

/-- **Alleen zeggen dat je doorgaat, is niet genoeg: de voorwaarden moeten erbij**, al mag dat in een aparte brief. Mondeling telt niet, en een dag te laat is te laat. -/
theorem art7_668_lid1_inhoud : let u := Datum.nr ⟨2026, 11, 30⟩; let t := voorbeeldJaarcontract.tijdigAangezegd
    t [{ op := u, voortzetten := some false }] = true ∧ t [{ op := u + 1, voortzetten := some false }] = false ∧ t [{ op := u, schriftelijk := false, voortzetten := some false }] = false ∧
    t [{ op := u, voortzetten := some true }] = false ∧ t [{ op := u, voortzetten := some true, voorwaarden := true }] = true ∧
    t [{ op := u, voortzetten := some true }, { op := u, voortzetten := none, voorwaarden := true }] = true ∧ t [{ op := u, voortzetten := none, voorwaarden := true }] = false ∧
    t [{ op := u, voortzetten := some true }, { op := u, schriftelijk := false, voortzetten := none, voorwaarden := true }] = false ∧ t [] = false := by decide +kernel

/-- **Wie van gedachten verandert, wordt gehouden aan zijn laatste brief die op tijd was.** Eerst ja en dan nee: voorwaarden zijn niet nodig. Eerst nee en dan ja: wel. Een mondeling nee, of een nee na de uiterste dag, neemt het ja niet terug. Twee brieven op dezelfde dag die elkaar tegenspreken, gelden als ja. -/
theorem art7_668_lid1_laatsteWoord : let u := Datum.nr ⟨2026, 11, 30⟩; let t := voorbeeldJaarcontract.tijdigAangezegd; let brief (d : Dag) (ja : Bool) : Aanzegging := { op := d, voortzetten := some ja }
    t [brief (u - 9) true, brief u false] = true ∧ t [brief (u - 9) false, brief u true] = false ∧ t [brief (u - 9) true, { brief u false with schriftelijk := false }] = false ∧
    t [brief u true, brief (u + 1) false] = false ∧ t [brief u true, brief u false] = false ∧ t [brief u false, brief (u + 1) true] = true ∧ t [brief u false, { brief u true with schriftelijk := false }] = true := by decide +kernel

/-! ## De vergoeding (art. 7:668 lid 3 en 6) -/

/-- Waardoor de vergoeding "niet langer verschuldigd" is (art. 7:668 lid 3, slot). -/
@[artikel "7:668" 3]
inductive Aanzeginsolventie where
  | faillissement | surseance
  /-- "de schuldsaneringsregeling natuurlijke personen" -/
  | schuldsanering
  deriving DecidableEq, Repr

/-- De tijd waarin de werkgever failliet was, surseance had of in de schuldsanering zat. -/
@[artikel "7:668" 3]
structure Insolventietijd where
  soort : Aanzeginsolventie
  /-- De dag van de uitspraak. -/
  van : Dag
  /-- De laatste dag; `none`: zij duurt nog voort. -/
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:668 lid 3, slot: doet deze insolventie op dag `op` de vergoeding vervallen die vanaf dag `vanaf` verschuldigd is? Zij is dan uitgesproken en was op dag `vanaf` nog niet voorbij (lezing 11). -/
@[artikel "7:668" 3]
def Insolventietijd.doetVervallen (i : Insolventietijd) (vanaf op : Dag) : Bool := decide (i.van ≤ op) && i.totEnMet.all (vanaf ≤ ·)

/-- Art. 7:668 lid 3, eerste en tweede zin: de vergoeding als breuk (teller, noemer) in centen. Bij niets doen één maand loon, bij te laat informeren het deel van de maand dat het te laat was, bij tijdig informeren niets. Alleen onderdeel a telt. -/
@[artikel "7:668" 3]
def Eindegeval.aanzegvergoeding (g : Eindegeval) (berichten : List Aanzegging) (maandloon : Nat) : Nat × Nat := match g.aanzegplichtOp, g.vanRechtswege with
  | some u, some e => if (eersteAanzegging berichten .alDanNiet u).isSome then (0, 1) else match eersteAanzegging berichten .alDanNiet e with
    | none => (maandloon, 1)
    | some d => (maandloon * (d - u), e - u)
  | _, _ => (0, 1)

/-- Art. 7:668 lid 3, derde zin: de eerste dag waarop de vergoeding verschuldigd is: "vanaf een maand na de dag waarop de verplichting … is ontstaan". -/
@[artikel "7:668" 3]
def Eindegeval.aanzegvergoedingVanaf (g : Eindegeval) : Option Dag := g.aanzegplichtOp.map fun u => termijnEindeMaanden u 1 + 1

/-- Art. 7:668 lid 3: wat op dag `op` verschuldigd is, als breuk. `insolventie`: wanneer de werkgever failliet was, surseance had of in de schuldsanering zat. -/
@[artikel "7:668" 3]
def Eindegeval.aanzegvergoedingOp (g : Eindegeval) (berichten : List Aanzegging) (maandloon : Nat) (insolventie : List Insolventietijd) (op : Dag) : Nat × Nat := match g.aanzegvergoedingVanaf with
  | none => (0, 1)
  | some vanaf => if vanaf ≤ op && !insolventie.any (·.doetVervallen vanaf op) then g.aanzegvergoeding berichten maandloon else (0, 1)

/-- **Wie helemaal niets laat weten, betaalt een maandloon; wie tien dagen te laat is, tien eenendertigste daarvan.** Op tijd informeren kost niets, ook als de voorwaarden ontbreken. Mondeling informeren en informeren na afloop tellen als niets. -/
theorem art7_668_lid3_vergoeding (m : Nat) : let u := Datum.nr ⟨2026, 11, 30⟩; let v (l : List Aanzegging) := voorbeeldJaarcontract.aanzegvergoeding l m; let brief (d : Dag) : Aanzegging := { op := d, voortzetten := some true }
    v [] = (m, 1) ∧ v [brief (u + 10)] = (m * 10, 31) ∧ v [brief (u + 31)] = (m * 31, 31) ∧ v [brief (u + 32)] = (m, 1) ∧ v [brief u] = (0, 1) ∧ v [brief (u + 10), brief u] = (0, 1) ∧
    v [{ brief u with schriftelijk := false }] = (m, 1) := by
  have h : voorbeeldJaarcontract.aanzegplichtOp = some 739949 := by decide +kernel
  have h' : voorbeeldJaarcontract.vanRechtswege = some 739980 := by decide +kernel
  have hu : Datum.nr ⟨2026, 11, 30⟩ = 739949 := by decide +kernel
  simp [Eindegeval.aanzegvergoeding, h, h', hu, eersteAanzegging, Aanzegging.over]

/-- **Wie op tijd aanzegt, betaalt niets**, bij elk contract en elk loon, en wie geen aanzegplicht heeft evenmin. -/
theorem art7_668_lid3_nietVerschuldigd (g : Eindegeval) (l : List Aanzegging) (m : Nat) : (g.tijdigAangezegd l = true → g.aanzegvergoeding l m = (0, 1)) ∧ (g.aanzegplichtOp = none → g.tijdigAangezegd l = true ∧ g.aanzegvergoeding l m = (0, 1)) := by
  refine ⟨fun h => ?_, fun h => by simp [Eindegeval.aanzegvergoeding, Eindegeval.tijdigAangezegd, h]⟩
  unfold Eindegeval.tijdigAangezegd at h
  unfold Eindegeval.aanzegvergoeding
  cases hu : g.aanzegplichtOp with
  | none => rfl
  | some u =>
    simp only [hu, Bool.and_eq_true] at h
    cases g.vanRechtswege with
    | none => rfl
    | some e => simp [h.1]

/-- **Ontslag op staande voet op de laatste dag is geen einde van rechtswege.** Dan was er geen aanzegplicht, is er geen aanzegvergoeding en wordt niets geacht te zijn voortgezet. Zonder dat ontslag was er een maandloon verschuldigd. -/
theorem art7_667_lid1_laatsteDag (l : List Aanzegging) (m : Nat) (op : Dag) : let g : Eindegeval := { dienst := { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 12, 31⟩) } }
    g.vanRechtswege = none ∧ g.aanzegplichtOp = none ∧ g.aanzegvergoedingOp l m [] op = (0, 1) ∧ voorbeeldJaarcontract.aanzegvergoedingOp [] 3000 [] (Datum.nr ⟨2027, 1, 1⟩) = (3000, 1) := by
  intro g
  have h : g.aanzegplichtOp = none := by decide +kernel
  exact ⟨by decide +kernel, h, by simp [Eindegeval.aanzegvergoedingOp, Eindegeval.aanzegvergoedingVanaf, h], by decide +kernel⟩

/-- **Opzeggen tegen de laatste dag neemt de aanzegplicht niet weg, ontslag op staande voet op die dag wel.** In beide gevallen is 31 december de laatste dag. Bij een opzegging tegen 30 november is de tijd niet verstreken. -/
theorem art7_667_lid1_tegenLaatsteDag : let d := voorbeeldJaarcontract.dienst; let dec := Datum.nr ⟨2026, 12, 31⟩; let nov := Datum.nr ⟨2026, 11, 30⟩; let g (b : Dienstbeeindiging) : Eindegeval := { dienst := d.beeindigd b }
    (g (.tegen dec)).vanRechtswege = some dec ∧ (g (.tegen dec)).aanzegplichtOp = some nov ∧ (g (.tegen dec)).aanzegvergoeding [] 3000 = (3000, 1) ∧ (g (.onmiddellijk dec)).vanRechtswege = none ∧ (g (.onmiddellijk dec)).aanzegplichtOp = none ∧
    (g (.tegen nov)).vanRechtswege = none ∧ [Dienstbeeindiging.tegen dec, .onmiddellijk dec, .tegen nov, .onmiddellijk nov].map (fun b => (d.beeindigd b).laatsteDag) = [some dec, some dec, some nov, some nov] := by decide +kernel

/-- **Het vroegste einde telt.** Een jaarcontract eindigt op 31 december, of eerder als het is opgezegd. Op de laatste dag zelf is het nog niet voorbij, een dag later wel. Moet het worden opgezegd, dan staat er zonder opzegging geen einde vast. -/
theorem Eindegeval.vaststaandEinde_vroegste : let d (m t : Nat) := Datum.nr ⟨2026, m, t⟩; let g := voorbeeldJaarcontract; let nodig := { g with vereiste := { schriftelijkBepaald := true } }; let nov := g.beeindigd (.tegen (d 11 30))
    g.vaststaandEinde = some (d 12 31) ∧ nov.vaststaandEinde = some (d 11 30) ∧ nodig.vaststaandEinde = none ∧ (nodig.beeindigd (.tegen (d 11 30))).vaststaandEinde = some (d 11 30) ∧
    nov.geeindigdVoor (d 11 30) = none ∧ nov.geeindigdVoor (d 12 1) = some (d 11 30) ∧ nodig.geeindigdVoor (d 12 31 + 100) = none ∧
    nov.dienst.tenLaatste (d 10 31) (d 12 31) = d 11 30 ∧ nov.dienst.tenLaatste (d 10 31) (d 11 15) = d 11 15 ∧ nov.dienst.tenLaatste (d 11 30) (d 12 31) = d 12 31 ∧ g.dienst.tenLaatste (d 10 31) (d 12 31) = d 12 31 := by decide +kernel

/-- **Ontbindt de rechter in november tegen 31 december, dan liep het contract gewoon af en moest de werkgever aanzeggen.** Ontbindt hij op 31 december zelf met onmiddellijke ingang, dan niet. -/
theorem art7_667_lid1_vooraf : let dec := Datum.nr ⟨2026, 12, 31⟩; let p (verklaard : Dag) := (voorbeeldJaarcontract.beeindigd (.van verklaard dec)).aanzegplichtOp
    p (dec - 40) = some (Datum.nr ⟨2026, 11, 30⟩) ∧ p (dec - 1) = some (Datum.nr ⟨2026, 11, 30⟩) ∧ p dec = none := by decide +kernel

/-- **Van twee brieven die allebei te laat zijn, telt de eerste.** -/
theorem art7_668_lid3_eersteBrief : let u := Datum.nr ⟨2026, 11, 30⟩; let brief (d : Dag) : Aanzegging := { op := d, voortzetten := some false }
    voorbeeldJaarcontract.aanzegvergoeding [brief (u + 20), brief (u + 10)] 3100 = (31000, 31) := by decide +kernel

/-- **Zonder aanzegplicht is er op geen enkele dag een vergoeding verschuldigd.** -/
theorem art7_668_lid3_geenPlicht (g : Eindegeval) (l : List Aanzegging) (m : Nat) (i : List Insolventietijd) (op : Dag) (h : g.aanzegplichtOp = none) : g.aanzegvergoedingOp l m i op = (0, 1) := by
  simp [Eindegeval.aanzegvergoedingOp, Eindegeval.aanzegvergoedingVanaf, h]

/-- **De vergoeding vervalt als de werkgever failliet gaat**, ook bij surseance en schuldsanering en ook als hij eerst nog had moeten betalen. Bij dit jaarcontract is zij verschuldigd vanaf de dag na het einde. -/
theorem art7_668_lid3_failliet (s : Aanzeginsolventie) : let nieuwjaar := Datum.nr ⟨2027, 1, 1⟩; let v := voorbeeldJaarcontract.aanzegvergoedingOp [] 300000; let i : Insolventietijd := { soort := s, van := nieuwjaar + 30 }
    voorbeeldJaarcontract.aanzegvergoedingVanaf = some nieuwjaar ∧ v [] (nieuwjaar - 1) = (0, 1) ∧ v [] nieuwjaar = (300000, 1) ∧ v [i] (nieuwjaar + 29) = (300000, 1) ∧ v [i] (nieuwjaar + 30) = (0, 1) := by
  cases s <;> decide +kernel

/-- **Een schuldsanering uit 2015 die voorbij is, doet niets meer.** Duurde de insolventie nog op de eerste dag van de vergoeding, dan vervalt die, en zij herleeft niet als de insolventie later eindigt. -/
theorem art7_668_lid3_beeindigd (s : Aanzeginsolventie) : let nieuwjaar := Datum.nr ⟨2027, 1, 1⟩; let v (t : Option Dag) := voorbeeldJaarcontract.aanzegvergoedingOp [] 300000 [{ soort := s, van := Datum.nr ⟨2015, 3, 1⟩, totEnMet := t }] (nieuwjaar + 100)
    v (some (Datum.nr ⟨2018, 3, 1⟩)) = (300000, 1) ∧ v (some (nieuwjaar - 1)) = (300000, 1) ∧ v (some nieuwjaar) = (0, 1) ∧ v none = (0, 1) := by cases s <;> decide +kernel

/-- **"Een maand na de dag" is niet altijd de dag na het einde.** Loopt het contract tot en met 28 maart of 30 mei 2026, dan is de vergoeding al op die laatste dag verschuldigd, en bij 30 maart al twee dagen eerder. Bij 31 maart en 30 juni is het de dag erna. -/
theorem art7_668_lid3_vanaf : let v (d : Datum) := ({ dienst := { ingang := Datum.nr ⟨2025, 1, 1⟩, duur := .totEnMet d.nr } } : Eindegeval).aanzegvergoedingVanaf
    v ⟨2026, 3, 28⟩ = some (Datum.nr ⟨2026, 3, 28⟩) ∧ v ⟨2026, 5, 30⟩ = some (Datum.nr ⟨2026, 5, 30⟩) ∧ v ⟨2026, 3, 30⟩ = some (Datum.nr ⟨2026, 3, 28⟩) ∧
    v ⟨2026, 3, 31⟩ = some (Datum.nr ⟨2026, 4, 1⟩) ∧ v ⟨2026, 6, 30⟩ = some (Datum.nr ⟨2026, 7, 1⟩) := by decide +kernel

/-! ## Voortzetten zonder nieuwe afspraken (art. 7:668 lid 4 en 5) -/

/-- Art. 7:668 lid 4: de laatste dag van de voortzetting van een overeenkomst die liep van `ingang` tot en met `laatste`: "voor dezelfde tijd, maar ten hoogste voor een jaar". -/
@[artikel "7:668" 4]
def einddagVoortzetting (ingang laatste : Dag) : Dag :=
  let start := laatste + 1
  let zelfde := match (List.range 12).find? fun n => maandenVanaf ingang (n + 1) == laatste with
    | some n => maandenVanaf start (n + 1)
    | none => laatste + (start - ingang)
  min zelfde (maandenVanaf start 12)

/-- **Een halfjaarcontract loopt een half jaar door, een contract van twee jaar maar één jaar.** Een contract van tien dagen loopt tien dagen door. -/
theorem art7_668_lid4_duur : let v (a b : Datum) := einddagVoortzetting a.nr b.nr
    v ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ = Datum.nr ⟨2026, 12, 31⟩ ∧ v ⟨2025, 1, 1⟩ ⟨2026, 12, 31⟩ = Datum.nr ⟨2027, 12, 31⟩ ∧ v ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ = Datum.nr ⟨2027, 12, 31⟩ ∧
    v ⟨2026, 1, 1⟩ ⟨2027, 1, 31⟩ = Datum.nr ⟨2028, 1, 31⟩ ∧ v ⟨2026, 3, 1⟩ ⟨2026, 3, 10⟩ = Datum.nr ⟨2026, 3, 20⟩ ∧ v ⟨2026, 2, 1⟩ ⟨2026, 2, 28⟩ = Datum.nr ⟨2026, 3, 31⟩ := by decide +kernel

/-- Wat er gebeurt nadat de tijd is verstreken (art. 7:668 lid 4 en 5). -/
@[artikel "7:668" 4, artikel "7:668" 5]
structure Verstrekentijd where
  /-- De arbeidsovereenkomst "wordt voortgezet". -/
  voortgezet : Bool := true
  /-- Lid 4 onder b: "door partijen zonder tegenspraak". -/
  zonderTegenspraak : Bool := true
  /-- Lid 5: "de gevolgen van de voortzetting" zijn "uitdrukkelijk … geregeld". -/
  gevolgenGeregeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:668 lid 4 en 5: wordt de overeenkomst "geacht … te zijn voortgezet"? Altijd pas "na het verstrijken van de tijd": wat eerder eindigde of nog geen einde heeft, valt er niet onder. Wat eindigt zonder opzegging valt onder lid 4: onder a als de werkgever moest aanzeggen en a of b in het geheel niet deed, onder b als lid 1 niet gold. Waar opzegging nodig is, geldt lid 5: niet als voor het einde van de tijd al is opgezegd, ook niet tegen een latere dag. -/
@[artikel "7:668" 4, artikel "7:668" 5]
def Eindegeval.geachtVoortgezet (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) : Bool := match g.dienst.tijdVerstrekenOp with
  | none => false
  | some e => v.voortgezet &&
    if g.opzeggingNodig then !(g.dienst.andersGeeindigd.isSome && g.opgezegdOp.all (· ≤ e)) && !v.gevolgenGeregeld
    else if art7_668_lid2_uitgezonderd g.dienst then v.zonderTegenspraak
    else (eersteAanzegging berichten .alDanNiet e).isNone || !voorwaardenAangezegd berichten e

/-- Hetzelfde contract in het tijdvak na dag `laatste`, "voor dezelfde tijd, maar ten hoogste voor een jaar". -/
@[artikel "7:668" 4]
def Arbeidscontract.volgendTijdvak (d : Arbeidscontract) (laatste : Dag) : Arbeidscontract := { d with ingang := laatste + 1, aangegaan := laatste + 1, duur := .totEnMet (einddagVoortzetting d.ingang laatste) }

/-- De tijdvakken van contract `d` die voor dag `tot` begonnen, als het telkens is voortgezet; hoogstens `n`. -/
@[artikel "7:668" 4, artikel "7:668a" 1]
def tijdvakkenTot (tot : Dag) : Nat → Arbeidscontract → List Arbeidscontract
  | 0, _ => []
  | n + 1, d => if tot ≤ d.ingang then [] else match d.duur.laatste with
    | none => []
    | some e => d :: tijdvakkenTot tot n (d.volgendTijdvak e)

/-- Art. 7:668 lid 4 en 5: de tijdvakken van voor de laatste voortzetting, de oudste eerst. Leeg: het contract is niet voortgezet. -/
@[artikel "7:668" 4, artikel "7:668a" 1]
def Eindegeval.eerdereTijdvakken (g : Eindegeval) : List Arbeidscontract := match g.oorsprong with
  | none => []
  | some d => tijdvakkenTot g.dienst.ingang (g.dienst.ingang - d.ingang) { d with andersGeeindigd := none }

/-- Art. 7:668 lid 4 en 5: de overeenkomst waarmee partijen dan verdergaan. Zij is "op de vroegere voorwaarden": alles behalve de tijd blijft zoals het was, ook een einde dat pas daarna is opgezegd. `none`: dit lid geldt niet, en partijen zijn aangewezen op wat zij afspraken. -/
@[artikel "7:668" 4, artikel "7:668" 5]
def Eindegeval.voortzetting (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) : Option Arbeidscontract :=
  if g.geachtVoortgezet berichten v then g.dienst.tijdVerstrekenOp.map g.dienst.volgendTijdvak
  else none

/-- Art. 7:668 lid 4 en 5: hetzelfde geval na de voortzetting. Het blijft dezelfde overeenkomst (lezing 14): wat daarvoor kwam en of opzegging nodig is, verandert niet. -/
@[artikel "7:667" 4, artikel "7:668" 4, artikel "7:668" 5]
def Eindegeval.naVoortzetting (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) : Option Eindegeval :=
  (g.voortzetting berichten v).map fun d => { g with dienst := d, oorsprong := some g.gesloten }

/-- Art. 7:668 lid 4: welke voorwaarden gelden na de voortzetting, bijvoorbeeld het loon? `none`: de tijd is niet verstreken, partijen zijn niet doorgegaan, of dit artikel zegt er niets over (lezing 16). De aangezegde voorwaarden gelden alleen als de werkgever moest aanzeggen, dat deed, en de werknemer zonder tegenspraak doorgaat. -/
@[artikel "7:668" 4]
def Eindegeval.geldendeVoorwaarden {α : Type} (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) (vroeger aangezegd : α) : Option α :=
  if g.geachtVoortgezet berichten v then some vroeger else if v.voortgezet && v.zonderTegenspraak && g.aanzegplichtOp.isSome then some aangezegd else none

/-- **Laat de werkgever de werknemer gewoon doorwerken zonder iets te schrijven, dan zit hij een jaar vast aan de oude voorwaarden.** Hij kan dat voorkomen door voor het einde te schrijven dat hij doorgaat en hoe; alleen dat hij doorgaat, of alleen dat hij stopt, is niet genoeg. Te laat informeren kost geld (lid 3), maar geen verlenging. Tegenspraak helpt hier niet. -/
theorem art7_668_lid4_onderA : let g := voorbeeldJaarcontract; let eind := Datum.nr ⟨2026, 12, 31⟩; let vol (d : Dag) : Aanzegging := { op := d, voortzetten := some true, voorwaarden := true }
    g.voortzetting [] {} = some { ingang := Datum.nr ⟨2027, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩) } ∧ g.voortzetting [] { zonderTegenspraak := false } = g.voortzetting [] {} ∧
    (g.voortzetting [{ vol eind with voorwaarden := false }] {}).isSome = true ∧ (g.voortzetting [{ vol eind with voortzetten := some false, voorwaarden := false }] {}).isSome = true ∧
    (g.voortzetting [{ vol eind with voortzetten := none }] {}).isSome = true ∧ g.voortzetting [vol eind] {} = none ∧ (g.voortzetting [vol (eind + 1)] {}).isSome = true ∧ g.voortzetting [] { voortgezet := false } = none ∧
    g.geldendeVoorwaarden [] {} 3000 3200 = some 3000 ∧ g.geldendeVoorwaarden [vol eind] {} 3000 3200 = some 3200 := by decide +kernel

/-- **Wie niet doorwerkt, heeft geen voorwaarden meer.** Ook niet als het contract al eerder was geëindigd. -/
theorem art7_668_lid4_geenVoortzetting (l : List Aanzegging) (v : Verstrekentijd) (oud nieuw : Nat) : voorbeeldJaarcontract.geldendeVoorwaarden l { v with voortgezet := false } oud nieuw = none ∧
    ({ dienst := { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } } : Eindegeval).geldendeVoorwaarden l v oud nieuw = none := by
  have h : ({ voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } : Arbeidscontract).tijdVerstrekenOp = none := by decide +kernel
  have p : ({ dienst := { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } } : Eindegeval).aanzegplichtOp = none := by decide +kernel
  constructor
  · cases ht : voorbeeldJaarcontract.dienst.tijdVerstrekenOp <;> simp [Eindegeval.geldendeVoorwaarden, Eindegeval.geachtVoortgezet, ht]
  · simp [Eindegeval.geldendeVoorwaarden, Eindegeval.geachtVoortgezet, h, p]

/-- **Wie onder protest doorwerkt, zit niet vast aan de brief van zijn werkgever.** Niet bij een contract van drie maanden, en ook niet bij een jaarcontract. Zijn de gevolgen van doorwerken geregeld of is er opgezegd, dan zegt dit artikel ook niets over de voorwaarden. Zonder protest geldt bij het jaarcontract de brief, en bij het korte contract het oude loon. -/
theorem art7_668_lid4_nietsAangezegd : let eind := Datum.nr ⟨2026, 3, 31⟩; let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet eind } }
    let w (l : List Aanzegging) := g.geldendeVoorwaarden l { zonderTegenspraak := false } 3000 3200; let brief (d : Dag) : Aanzegging := { op := d, voortzetten := some true, voorwaarden := true }
    let jaar := voorbeeldJaarcontract; let dec := Datum.nr ⟨2026, 12, 31⟩; let nodig := { jaar with vereiste := { schriftelijkBepaald := true } }
    w [] = none ∧ w [brief eind] = none ∧ g.geldendeVoorwaarden [brief eind] {} 3000 3200 = some 3000 ∧ jaar.geldendeVoorwaarden [brief dec] {} 3000 3200 = some 3200 ∧ jaar.geldendeVoorwaarden [brief dec] { zonderTegenspraak := false } 3000 3200 = none ∧
    jaar.geldendeVoorwaarden [brief (dec + 1)] { zonderTegenspraak := false } 3000 3200 = some 3000 ∧ nodig.geldendeVoorwaarden [brief dec] { gevolgenGeregeld := true } 3000 3200 = none ∧ (nodig.beeindigd (.tegen (dec + 31))).geldendeVoorwaarden [brief dec] {} 3000 3200 = none ∧ nodig.geldendeVoorwaarden [brief dec] {} 3000 3200 = some 3000 := by decide +kernel

/-- **Opzeggen tegen een latere dag maakt een tijdelijk contract niet langer, tenzij opzegging nodig is.** En wie al tegen 30 november is ontslagen, blijft niet langer in dienst door een tweede opzegging tegen 15 december; eerder weg kan nog wel. Is een contract met opzegvereiste opgezegd tegen de laatste dag, dan eindigt het door de opzegging en wordt het niet geacht te zijn voortgezet. -/
theorem art7_667_lid1_laterOfEerder : let d (n t : Nat) := Datum.nr ⟨2026, n, t⟩; let g := voorbeeldJaarcontract; let nodig := { g with vereiste := { schriftelijkBepaald := true } }; let jan := Datum.nr ⟨2027, 1, 31⟩
    let nov := g.beeindigd (.tegen (d 11 30)); let l (g : Eindegeval) := g.dienst.laatsteDag
    l (g.beeindigd (.tegen jan)) = some (d 12 31) ∧ l (g.beeindigd (.onmiddellijk jan)) = some (d 12 31) ∧ (g.beeindigd (.tegen jan)).vanRechtswege = some (d 12 31) ∧ l (nodig.beeindigd (.tegen jan)) = some jan ∧
    l nov = some (d 11 30) ∧ l (nov.beeindigd (.tegen (d 12 15))) = some (d 11 30) ∧ l (nov.beeindigd (.onmiddellijk (d 12 15))) = some (d 11 30) ∧ l (nov.beeindigd (.onmiddellijk (d 11 10))) = some (d 11 10) ∧
    nodig.geachtVoortgezet [] {} = true ∧ (nodig.beeindigd (.tegen (d 12 31))).geachtVoortgezet [] {} = false ∧ l (nodig.beeindigd (.tegen (d 12 31))) = some (d 12 31) ∧
    (({ ingang := 1 } : Arbeidscontract).beeindigd (.tegen jan)).laatsteDag = some jan ∧ (({ ingang := 1, duur := .nietKalender true none } : Arbeidscontract).beeindigd (.tegen jan)).laatsteDag = some jan := by decide +kernel

/-- **Wie opzegt tegen 31 januari, zit niet tot het eind van dat jaar vast.** Het jaarcontract moest worden opgezegd en liep op 31 december af. Zonder opzegging wordt het een jaar voortgezet, met opzegging loopt het tot en met 31 januari. -/
theorem art7_668_lid5_opgezegd : let g : Eindegeval := { voorbeeldJaarcontract with vereiste := { schriftelijkBepaald := true } }; let jan := Datum.nr ⟨2027, 1, 31⟩; let op := g.beeindigd (.tegen jan)
    (g.voortzetting [] {}).bind (·.laatsteDag) = some (Datum.nr ⟨2027, 12, 31⟩) ∧ op.voortzetting [] {} = none ∧ op.dienst.laatsteDag = some jan ∧ op.vaststaandEinde = some jan := by decide +kernel

/-- **Ja, nee en weer ja: dan moeten de voorwaarden opnieuw op papier.** Zonder dat kwam de werkgever lid 1 niet na, en ook lid 4 zegt dan dat het contract op de oude voorwaarden doorloopt. Noemt hij ze opnieuw, dan is aan beide voldaan en is het contract niet volgens lid 4 voortgezet. Een tijdig "nee" is ook genoeg voor lid 1, maar laat hij het contract dan toch doorlopen, dan geldt lid 4 wel (lezing 8). -/
theorem art7_668_lid1_en_lid4_zelfdeMaatstaf : let g := voorbeeldJaarcontract; let u := Datum.nr ⟨2026, 11, 30⟩; let ja (d : Dag) (vw : Bool) : Aanzegging := { op := d, voortzetten := some true, voorwaarden := vw }; let nee (d : Dag) : Aanzegging := { op := d, voortzetten := some false }
    let v (l : List Aanzegging) := (g.tijdigAangezegd l, g.geachtVoortgezet l {})
    v [ja (u - 30) true, nee (u - 20), ja u false] = (false, true) ∧ v [ja (u - 30) true, nee (u - 20), ja u true] = (true, false) ∧ v [ja (u - 30) true, ja u false] = (true, false) ∧ v [ja (u - 30) false, ja u true] = (true, false) ∧ v [nee u] = (true, true) := by decide +kernel

/-- **Wie pas na de laatste dag opzegt, is te laat om voortzetting te voorkomen.** Het contract liep af op 31 december. Een opzegging op die dag tegen 28 februari is op tijd; een opzegging op 1 januari geldt voor het voortgezette contract, dat dan op 28 februari eindigt. Ook ontslag op staande voet op 15 januari treft het voortgezette contract. -/
theorem art7_668_lid5_teLaat : let g : Eindegeval := { voorbeeldJaarcontract with vereiste := { schriftelijkBepaald := true } }; let feb := Datum.nr ⟨2027, 2, 28⟩; let dec := Datum.nr ⟨2026, 12, 31⟩; let op (d : Dag) := g.beeindigd (.tegen feb) (some d)
    (op dec).geachtVoortgezet [] {} = false ∧ (op (dec + 1)).geachtVoortgezet [] {} = true ∧ ((op (dec + 1)).voortzetting [] {}).map (fun d => (d.duur.laatste, d.laatsteDag)) = some (some (Datum.nr ⟨2027, 12, 31⟩), some feb) ∧
    (g.beeindigd (.onmiddellijk (dec + 15))).geachtVoortgezet [] {} = true ∧ (op (dec + 1)).geachtVoortgezet [] { gevolgenGeregeld := true } = false := by decide +kernel

/-- **Ontslag op staande voet maakt een tijdige opzegging niet ongedaan.** Op 1 december 2026 is opgezegd tegen 28 februari 2027. Wordt de werknemer op 15 januari op staande voet ontslagen, dan eindigt het contract die dag, en het was niet voor een jaar voortgezet. Was de eerste opzegging ook te laat, dan was het dat wel. Een opzegging tegen een nog latere dag schuift het einde niet op, maar telt wel mee als zij de vroegste was. -/
theorem art7_668_lid5_tweedeBeeindiging : let g : Eindegeval := { voorbeeldJaarcontract with vereiste := { schriftelijkBepaald := true } }; let d (j m t : Nat) := Datum.nr ⟨j, m, t⟩; let feb := d 2027 2 28; let voet := Dienstbeeindiging.onmiddellijk (d 2027 1 15)
    let v (g : Eindegeval) := (g.geachtVoortgezet [] {}, g.dienst.laatsteDag); let eerst (op : Option Dag) := g.beeindigd (.tegen feb) op
    v ((eerst (some (d 2026 12 1))).beeindigd voet) = (false, some (d 2027 1 15)) ∧ v ((eerst none).beeindigd voet) = (false, some (d 2027 1 15)) ∧ v ((eerst (some (d 2027 1 10))).beeindigd voet) = (true, some (d 2027 1 15)) ∧ v (g.beeindigd voet) = (true, some (d 2027 1 15)) ∧
    v ((eerst (some (d 2027 1 10))).beeindigd (.tegen (d 2027 3 31)) (some (d 2026 12 1))) = (false, some feb) := by decide +kernel

/-- **Elk tijdvak van een voortgezet contract is terug te vinden.** Een kwartaalcontract dat twee keer doorliep, had voor het lopende tijdvak er twee: januari tot en met maart en april tot en met juni. -/
theorem Eindegeval.eerdereTijdvakken_kwartaal : let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩) } }; let door (g : Eindegeval) := (g.naVoortzetting [] {}).getD g
    (door (door g)).eerdereTijdvakken.map (fun d => (Kalender.datumVan d.ingang, d.duur.laatste.map Kalender.datumVan)) = [(⟨2026, 1, 1⟩, some ⟨2026, 3, 31⟩), (⟨2026, 4, 1⟩, some ⟨2026, 6, 30⟩)] ∧ g.eerdereTijdvakken = [] ∧ (door g).eerdereTijdvakken.length = 1 := by decide +kernel

/-- **Eerst "ja, met deze voorwaarden", dan "nee", en toch doorgelopen: dan gelden de oude voorwaarden**, een jaar lang. Ook een nee in de laatste maand telt, maar niet een mondeling nee of een nee na het einde. Komt er na het nee weer een brief met voorwaarden, dan gelden die. -/
theorem art7_668_lid4_laatsteWoord : let g := voorbeeldJaarcontract; let dec := Datum.nr ⟨2026, 12, 31⟩; let ja (d : Dag) : Aanzegging := { op := d, voortzetten := some true, voorwaarden := true }; let nee (d : Dag) : Aanzegging := { op := d, voortzetten := some false }
    let w (l : List Aanzegging) := g.geldendeVoorwaarden l {} 3000 3200
    w [ja (dec - 60), nee (dec - 50)] = some 3000 ∧ (g.voortzetting [ja (dec - 60), nee (dec - 50)] {}).isSome = true ∧ w [ja (dec - 60), nee dec] = some 3000 ∧ w [ja (dec - 60), nee (dec + 1)] = some 3200 ∧ w [ja (dec - 60), { nee (dec - 50) with schriftelijk := false }] = some 3200 ∧
    w [ja (dec - 60), nee (dec - 50), ja dec] = some 3200 ∧ w [nee (dec - 60), ja (dec - 50)] = some 3200 ∧ w [ja (dec - 60), nee (dec - 60)] = some 3200 ∧ w [{ ja (dec - 60) with voortzetten := some false }] = some 3000 ∧ w [{ ja (dec - 60) with voortzetten := none }] = some 3000 ∧
    w [{ ja (dec - 60) with voorwaarden := false }, { ja (dec - 50) with voortzetten := none }] = some 3200 := by decide +kernel

/-- **Laat de werkgever een beschermd contract doorlopen, dan blijft het beschermd**, ook na een tweede keer: het loopt niet vanzelf af en de opzegtermijn telt nog steeds vanaf het vaste contract. Het eerdere stuk is geen tussencontract. Sluiten partijen daarna een nieuw contract, dan volgt dat het tijdelijke op en is de bescherming voorbij. -/
theorem art7_667_lid4_voortzetting : let g := voorbeeldVastDanTijdelijk .wederzijdsGoedvinden ⟨2026, 2, 1⟩ 0 []; let door (g : Eindegeval) := (g.naVoortzetting [] {}).getD voorbeeldJaarcontract; let een := door g; let twee := door een
    een.dienst.ingang = Datum.nr ⟨2027, 1, 1⟩ ∧ een.opzeggingNodig = true ∧ een.vanRechtswege = none ∧ een.opzegtermijnVanaf = Datum.nr ⟨2016, 2, 10⟩ ∧
    twee.dienst.ingang = Datum.nr ⟨2027, 12, 1⟩ ∧ twee.opzeggingNodig = true ∧ twee.opzegtermijnVanaf = Datum.nr ⟨2016, 2, 10⟩ ∧ { twee with andere := [g.dienst, een.dienst] }.opzeggingNodig = true ∧
    { een with oorsprong := none, andere := [g.dienst] }.opzeggingNodig = false ∧ (door { voorbeeldJaarcontract with vereiste := { schriftelijkBepaald := true } }).opzegtermijnVanaf = Datum.nr ⟨2026, 1, 1⟩ ∧
    (g.beeindigd (.tegen (Datum.nr ⟨2027, 2, 28⟩))).naVoortzetting [] {} = none := by decide +kernel

/-- **Bij een kort contract telt of iemand bezwaar maakte, niet of er een brief kwam.** -/
theorem art7_668_lid4_onderB (l : List Aanzegging) (r : Bool) : let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩), tussentijds := [.werkgever, .werknemer] } }
    g.voortzetting l { gevolgenGeregeld := r } = some { ingang := Datum.nr ⟨2026, 4, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩), tussentijds := [.werkgever, .werknemer] } ∧
    g.voortzetting l { zonderTegenspraak := false, gevolgenGeregeld := r } = none := by
  intro g
  have h (v : Verstrekentijd) : g.geachtVoortgezet l v = (v.voortgezet && v.zonderTegenspraak) := by simp [Eindegeval.geachtVoortgezet, show g.opzeggingNodig = false from by decide +kernel, show g.dienst.tijdVerstrekenOp = some (Datum.nr ⟨2026, 3, 31⟩) from by decide +kernel, show art7_668_lid2_uitgezonderd g.dienst = true from by decide +kernel]
  simp only [Eindegeval.voortzetting, h]
  decide +kernel

/-- **Wat al eerder met wederzijds goedvinden eindigde, wordt niet geacht te zijn voortgezet**: de afgesproken tijd is dan niet verstreken. Dat geldt of opzegging nu nodig was of niet (`o`). Ook een projectcontract waarvan het einde nog niet bekend is, loopt gewoon en wordt niet voortgezet. -/
theorem art7_668_lid4_eerderGeeindigd (l : List Aanzegging) (v : Verstrekentijd) (o s : Bool) : let g (d : Arbeidscontract) : Eindegeval := { dienst := d, vereiste := { schriftelijkBepaald := o } }
    let eerder := g { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) }; let project := g { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .nietKalender s none }
    eerder.geachtVoortgezet l v = false ∧ eerder.voortzetting l v = none ∧ project.geachtVoortgezet l v = false ∧ project.voortzetting l v = none := by
  have h : ({ voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } : Arbeidscontract).tijdVerstrekenOp = none := by decide +kernel
  have h' : ({ ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .nietKalender s none } : Arbeidscontract).tijdVerstrekenOp = none := rfl
  simp [Eindegeval.voortzetting, Eindegeval.geachtVoortgezet, h, h']

/-- **Geacht voortgezet is altijd voortgezet tot een bepaalde dag**: de twee regels spreken elkaar nooit tegen. -/
theorem Eindegeval.voortzetting_bestaat (g : Eindegeval) (l : List Aanzegging) (v : Verstrekentijd) : (g.voortzetting l v).isSome = g.geachtVoortgezet l v := by
  cases h : g.geachtVoortgezet l v with
  | false => simp [Eindegeval.voortzetting, h]
  | true => cases ht : g.dienst.tijdVerstrekenOp with
    | none => simp [Eindegeval.geachtVoortgezet, ht] at h
    | some e => simp [Eindegeval.voortzetting, h, ht]

/-- **Moet een tijdelijk contract worden opgezegd en gebeurt dat niet op tijd, dan loopt het door**, tenzij partijen hebben geregeld wat er dan gebeurt. Een vast contract hoeft niemand voort te zetten. -/
theorem art7_668_lid5 (l : List Aanzegging) (t : Bool) : let g : Eindegeval := { voorbeeldJaarcontract with vereiste := { schriftelijkBepaald := true } }
    (g.geachtVoortgezet l { zonderTegenspraak := t }) = true ∧ (g.beeindigd (.tegen (Datum.nr ⟨2027, 1, 31⟩))).geachtVoortgezet l { zonderTegenspraak := t } = false ∧ g.geachtVoortgezet l { zonderTegenspraak := t, gevolgenGeregeld := true } = false ∧
    ({ dienst := { ingang := 0 } } : Eindegeval).geachtVoortgezet l { zonderTegenspraak := t } = false := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
