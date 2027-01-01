import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidBedingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOntbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.DringendeReden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.EindeDoorOverlijden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Transitievergoeding

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: opzeggen in de proeftijd en op staande voet (art. 7:676, 7:677 lid 2 tot en met 7, 7:678 lid 3, 7:679 lid 3 en 7:680a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wanneer er een dringende reden is, staat in `DringendeReden.lean`. Hier staat wat daarna moet worden betaald. Een `Staandevoetzaak` bouwt voort op `Opzeghandeling` van art. 7:672: daardoor is te bewijzen dat voor één opzegging nooit twee vergoedingen gelden. Bedragen zijn in delen van een cent
(`loonnoemer`), het maandloon in centen. Is niet bekend wanneer een contract zou zijn geëindigd, dan is ook het bedrag onbekend (`none`), en niet nul, tenzij de rechter een bedrag kan bepalen waarvoor dat einde niet uitmaakt. Art. 7:680 is vervallen.

**Lezingen.**
1. *In de proeftijd (7:676 lid 1).* De overeenkomst eindigt op de dag van de opzegging zelf. Ook voor de eerste werkdag kan worden opgezegd, want de proeftijd is dan "niet verstreken"; zie lezing 9 van `Ontslaggronden.lean`. De overeenkomst per direct beëindigen kost geen vergoeding wegens de opzegtermijn, maar een transitievergoeding kan de werkgever wel verschuldigd zijn: art. 7:673 lid 7 zondert de proeftijd niet uit.
   Wie in de proeftijd opzegt tegen een latere dag, valt alleen onder dit artikel als die dag ook nog in de proeftijd ligt. Ligt zij erna, dan is het geen opzegging "met onmiddellijke ingang" en gelden de gewone regels (`art7_676_lid1_latereDag`). Andere lezingen: alleen een opzegging tegen de dag zelf telt, of elke opzegging die in de proeftijd wordt gedaan.
2. *De reden van opzegging (7:676 lid 2).* De plicht geldt alleen bij een opzegging in de proeftijd, want daarover gaat het artikel. Andere lezing: bij elke opzegging door de werkgever.
3. *Onderdeel a of b (7:677 lid 3).* Is de afgesproken tijd om en bleef een vereiste opzegging uit, dan is het contract voor dezelfde tijd voortgezet (art. 7:668 lid 5) en telt het loon tot het einde van die nieuwe tijd. Alleen als partijen de gevolgen daarvan hadden geregeld, geldt onderdeel a. Op de laatste dag zelf is de tijd nog niet om.
   *Regelmatige opzegging (7:677 lid 3 onder a).* Gerekend wordt met de termijn van de partij die opzegt. Ontslaat de werkgever na vijftien jaar, dan betaalt de werknemer dus loon over de langere termijn van de werkgever. Andere lezing: de termijn van de partij die de reden gaf.
4. *Matigen van de vergoeding van lid 2 (lid 5 onder a).* "de opzegtermijn, bedoeld in artikel 672" is de termijn van de wet, zonder wat partijen zelf afspraken; anders viel er nooit iets te matigen. De dag waartegen moet worden opgezegd, blijft wel tellen. Andere lezing: ook afgesproken termijnen horen bij art. 7:672.
   Bij onderdeel b van lid 3 noemt de wet geen grens: de rechter kan tot nul matigen.
5. *Drie maanden loon als grens (lid 4).* De rechter kan verlagen, niet verhogen. Was het resterende loon al minder dan drie maanden, dan blijft het dat bedrag en kan hij niets matigen. Andere lezing: dan kan hij ook onder drie maanden gaan, of de vergoeding is altijd minstens drie maanden. Zo leest `Opzegtermijnen.lean` ook art. 7:672 lid 12.
6. *In strijd met lid 1 (lid 4).* Elke opzegging van een contract dat niet tussentijds kan worden opgezegd, tegen een dag voor het einde, zonder terechte dringende reden en buiten de proeftijd. Mag de opzegger na de dood van de werkgever opzeggen volgens art. 7:675, dan kan het contract wel tussentijds worden opgezegd: lid 4 geldt dan niet, en bij een te korte termijn geldt art. 7:672 lid 11.
   Eindigt het contract volgens zijn inhoud door de dood van de werkgever, dan is een opzegging tegen die dag of later nooit te vroeg, en is er geen vergoeding. Overlijdt hij pas nadat het contract door de opzegging is geëindigd, dan verandert dat niets. Andere lezing: de termijn dat het contract "geduurd zou hebben", loopt dan maar tot en met de sterfdag.
   Is er op de dag van de opzegging geen overeenkomst meer, door welke oorzaak ook, dan valt er niets op te zeggen en is er geen vergoeding. Was zij al beëindigd tegen een latere dag, dan telt het loon bij lid 3 en 4 hoogstens tot die dag, net als bij art. 7:672 lid 11 (`Arbeidscontract.tenLaatste`). Was zij al beëindigd tegen een dag voor de dag waartegen is opgezegd, dan is de opzegging niet in strijd met lid 1 en betaalt niemand.
   Een einde op precies de dag waartegen is opgezegd, geldt als dat van de opzegging zelf; zo telt na ontslag op staande voet het loon volledig mee. Andere lezing: stond dat einde los van de opzegging al vast, dan is er geen schade en geen vergoeding. Dat verschil kan hier niet worden ingevoerd.
   Staat een opzegverbod de erfgenamen in de weg, dan mochten zij niet opzeggen en geldt lid 4 wel. Art. 7:684 staat in `OntslagVernietiging.lean`. Andere wetten, zoals art. 40 van de Faillissementswet, staan hier niet in.
7. *Vernietigen of vergoeding (lid 4, laatste zin).* Wordt de opzegging vernietigd, dan loopt de overeenkomst door en is er geen vergoeding. De zin noemt alleen de werknemer; de werkgever kan de opzegging van de werknemer niet laten vernietigen.
8. *Een hoger bedrag (lid 5 onder b en lid 6).* De wet noemt geen hoogste bedrag.
9. *De opzegtermijn bij een looneis (7:680a).* Die van de werkgever "ingevolge artikel 672", dus met afspraken en met de aftrek van lid 6, in maandlonen en zonder de dagen tot het einde van de maand. Het is de duur van de termijn, niet de tijd tot de dag waartegen had moeten worden opgezegd.
10. *Minder geëist dan de grens (7:680a).* Dan blijft het bij wat is geëist.

**Invoer.** Of opzet of schuld er was, wat de rechter billijk vindt, en of toewijzing onaanvaardbare gevolgen heeft. Of partijen in de proeftijd zitten, volgt bij art. 7:676 uit het beding (`Proeftijdbeding`, art. 7:652); dat dit beding over hetzelfde contract gaat, is invoer. De regeling van lid 6 is niet gezocht.
Of een opzegging vernietigbaar is, zegt verder art. 7:681 (`OntslagVernietiging.lean`).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Opzeggen in de proeftijd (art. 7:676) -/

/-- Art. 7:676 lid 1 met 7:652: de laatste dag van de proeftijd "indien een proeftijd is bedongen"; `none`: er is geen proeftijd, ook niet als het beding nietig is. -/
@[artikel "7:676" 1, artikel "7:652" 8]
def geldigeProeftijdTot (beding : Option Proeftijdbeding) : Option Dag := beding.bind (·.overgebleven)

/-- Art. 7:676 lid 1: de laatste dag van de overeenkomst als op dag `g.op` wordt opgezegd. Zolang een bedongen proeftijd niet is verstreken, kan "ieder der partijen" dat "met onmiddellijke ingang"; daarna geldt art. 7:672. -/
@[artikel "7:676" 1]
def Opzegtermijngeval.eindeMetProeftijd (g : Opzegtermijngeval) (beding : Option Proeftijdbeding) : Option Dag := if tijdensProeftijd (geldigeProeftijdTot beding) g.op then some g.op else g.regelmatigEinde

/-- Art. 7:676 lid 2: kwam de werkgever zijn plicht na? `verzocht`: de werknemer vroeg om de reden. `opgave`: gaf de werkgever haar, en was dat schriftelijk? -/
@[artikel "7:676" 2]
def art7_676_lid2_nagekomen (g : Opzegtermijngeval) (beding : Option Proeftijdbeding) (verzocht : Bool) (opgave : Option Bool) : Bool :=
  !(g.door == .werkgever && tijdensProeftijd (geldigeProeftijdTot beding) g.op && verzocht) || opgave == some true

/-- **Tot en met de laatste dag van de proeftijd kan ieder per direct weg**, en een vergoeding volgens art. 7:672 lid 11 is er niet. Een dag later geldt de gewone opzegtermijn. Voor art. 7:677 lid 4 zie `art7_676_lid1_tijdelijk`. -/
theorem art7_676_lid1 (g : Opzegtermijngeval) (p : Proeftijdbeding) (laatste : Dag) (k : p.overgebleven = some laatste) : (g.op ≤ laatste → g.eindeMetProeftijd (some p) = some g.op ∧ ({ geval := g, tegen := g.op, proeftijdTot := geldigeProeftijdTot (some p) } : Opzeghandeling).teVroegVoor = none) ∧
    (laatste < g.op → g.eindeMetProeftijd (some p) = g.regelmatigEinde) ∧ g.eindeMetProeftijd none = g.regelmatigEinde := by
  have t : geldigeProeftijdTot (some p) = some laatste := k
  refine ⟨fun h => ?_, fun h => ?_, by simp [Opzegtermijngeval.eindeMetProeftijd, geldigeProeftijdTot, tijdensProeftijd]⟩
  · simp [Opzegtermijngeval.eindeMetProeftijd, t, tijdensProeftijd, h, Opzeghandeling.teVroegVoor, Opzeghandeling.zonderTermijn]
  · simp [Opzegtermijngeval.eindeMetProeftijd, t, tijdensProeftijd, Nat.not_le.2 h]

/-- Een proeftijd in een vast contract vanaf 1 januari 2026, voor beide partijen tot en met dag `tot`. -/
def voorbeeldProeftijdbeding (tot : Datum) : Proeftijdbeding := { contract := { van := Datum.nr ⟨2026, 1, 1⟩, duur := .onbepaald }, totEnMet := fun _ => tot.nr }

/-- **Vanaf de eerste werkdag is "in de proeftijd" hier hetzelfde als in art. 7:652, en een nietig beding helpt niemand.** Is de proeftijd een dag te lang, dan geldt vanaf het begin de gewone opzegtermijn. Voor de eerste werkdag loopt de proeftijd nog niet, maar per direct opzeggen kan dan al wel. -/
theorem art7_676_en_7_652 (p : Proeftijdbeding) (g : Opzegtermijngeval) : (p.contract.van ≤ g.op → tijdensProeftijd (geldigeProeftijdTot (some p)) g.op = p.loopt g.op) ∧ (p.geldigheid = .nietig → g.eindeMetProeftijd (some p) = g.regelmatigEinde) ∧
    (let op := Datum.nr ⟨2026, 1, 15⟩; let e (tot : Datum) := ((voorbeeldOpzegging .werkgever ⟨2026, 1, 1⟩ ⟨2026, 1, 15⟩).eindeMetProeftijd (some (voorbeeldProeftijdbeding tot))).map Kalender.datumVan
      e ⟨2026, 2, 28⟩ = some ⟨2026, 1, 15⟩ ∧ e ⟨2026, 3, 1⟩ = some ⟨2026, 2, 28⟩ ∧ (voorbeeldProeftijdbeding ⟨2026, 2, 28⟩).loopt (op - 20) = false ∧ tijdensProeftijd (geldigeProeftijdTot (some (voorbeeldProeftijdbeding ⟨2026, 2, 28⟩))) (op - 20) = true) := by
  refine ⟨fun h => by simp [Proeftijdbeding.loopt, geldigeProeftijdTot, tijdensProeftijd, h], fun h => ?_, by decide +kernel⟩
  have o : geldigeProeftijdTot (some p) = none := by simp [geldigeProeftijdTot, Proeftijdbeding.overgebleven, h]
  simp [Opzegtermijngeval.eindeMetProeftijd, o, tijdensProeftijd]

/-- **Vraagt een werknemer waarom hij in zijn proeftijd weg moet, dan moet het antwoord op papier.** Vraagt hij niets, of zegt hij zelf op, dan hoeft er niets. -/
theorem art7_676_lid2 : let g (p : Arbeidspartij) := voorbeeldOpzegging p ⟨2026, 1, 1⟩ ⟨2026, 1, 15⟩; let n (p : Arbeidspartij) := art7_676_lid2_nagekomen (g p) (some (voorbeeldProeftijdbeding ⟨2026, 1, 31⟩))
    n .werkgever true (some true) = true ∧ n .werkgever true (some false) = false ∧ n .werkgever true none = false ∧ n .werkgever false none = true ∧ n .werknemer true none = true ∧ art7_676_lid2_nagekomen (g .werkgever) none true none = true ∧ art7_676_lid2_nagekomen (g .werkgever) (some (voorbeeldProeftijdbeding ⟨2026, 1, 14⟩)) true none = true := by decide +kernel

/-! ## Wie betaalt (art. 7:677 lid 2 en 4) -/

/-- De andere partij. -/
@[artikel "7:677" 2, artikel "7:677" 4]
def Arbeidspartij.wederpartij : Arbeidspartij → Arbeidspartij
  | .werkgever => .werknemer
  | .werknemer => .werkgever

/-- Een opzegging na de dood van de werkgever (art. 7:675). -/
@[artikel "7:675"]
structure Sterfopzegging where
  overlijden : Werkgeversoverlijden
  door : Sterfopzegger
  /-- De omstandigheden voor art. 7:670a. De dag, de dringende reden en de proeftijd komen uit de opzegging zelf. -/
  geval : Opzeggeval
  feiten : Opzegfeiten := {}
  deriving DecidableEq, Repr

/-- Een opzegging, met wat art. 7:677 over de vergoeding wil weten. -/
@[artikel "7:677" 2, artikel "7:677" 3, artikel "7:677" 4, artikel "7:677" 5, artikel "7:677" 6]
structure Staandevoetzaak where
  /-- De opzegging; `tegen` is de laatste dag van de overeenkomst. -/
  handeling : Opzeghandeling
  /-- Lid 2: de wederpartij van de opzegger gaf de dringende reden "door opzet of schuld" (oordeel). -/
  opzetOfSchuld : Bool := false
  /-- De geschatte laatste dag van een contract dat niet op een kalenderdatum eindigt. -/
  geschatEinde : Option Dag := none
  /-- Het loon per maand, per vorm, in centen. -/
  loon : List (Loonvorm × Nat) := []
  /-- Lid 6: of de regeling van dat lid de functie aanwijst, met haar aanwijzing volgens art. 7:668a lid 8. -/
  functie : Option (Bool × Ketenuitsluitingsgrond) := none
  /-- De werkgever is overleden (art. 7:675), en wat daarbij van de opzegging bekend is. -/
  naDood : Option Sterfopzegging := none
  deriving DecidableEq, Repr

/-- Art. 7:675: mocht de opzegger na de dood van de werkgever opzeggen "als ware zij aangegaan voor onbepaalde tijd"? -/
@[artikel "7:675", artikel "7:677" 4]
def Staandevoetzaak.volgens675 (z : Staandevoetzaak) : Bool := z.naDood.any fun s => s.door.alsPartij == z.handeling.geval.door &&
  (s.overlijden.eindeNaOpzegging s.door z.handeling.ervoor { s.geval with staandeVoet := z.handeling.staandeVoet, proeftijdTot := z.handeling.proeftijdTot } s.feiten).isSome

/-- Art. 7:675, eerste zin: de dag waarop de overeenkomst volgens haar inhoud door de dood van de werkgever eindigde, als die niet na de dag ligt waartegen is opgezegd. -/
@[artikel "7:675", artikel "7:677" 4]
def Staandevoetzaak.doodseinde (z : Staandevoetzaak) : Option Dag := (z.naDood.filter fun s => s.overlijden.eindigtVolgensOvereenkomst && decide (s.overlijden.overleden ≤ z.handeling.tegen)).map (·.overlijden.overleden)

/-- Dezelfde opzegging van een overeenkomst die op dag `dag` toch al eindigde. -/
@[artikel "7:675"]
def Opzegtermijngeval.eindigendOp (g : Opzegtermijngeval) (dag : Dag) : Opzegtermijngeval := { g with duur := { einde := { dienst := { (g.duurMetAow.geval g.op).dienst with duur := .totEnMet dag, andersGeeindigd := none } } } }

/-- De laatste dag van een overeenkomst die door de opzegging niet meer eindigde: omdat zij al voorbij was voor de dag van de opzegging of de dag waartegen is opgezegd, of omdat zij uiterlijk op die laatste dag eindigde door de dood van de werkgever. De vroegste dag telt. `none`: zo'n dag is er niet. -/
@[artikel "7:677" 2, artikel "7:677" 4, artikel "7:675"]
def Staandevoetzaak.alGeeindigd (z : Staandevoetzaak) : Option Dag := (z.doodseinde.toList ++ ((z.handeling.ervoor.duurMetAow.geval z.handeling.geval.op).geeindigdVoor (max z.handeling.geval.op z.handeling.tegen)).toList).min?

/-- De opzegging met het contract zoals het voor haar geldt: soms is het al geëindigd, en anders kan het volgens art. 7:675 tussentijds worden opgezegd. -/
@[artikel "7:675", artikel "7:677" 3, artikel "7:677" 4]
def Staandevoetzaak.geldendeHandeling (z : Staandevoetzaak) : Opzeghandeling := { z.handeling with
  geval := match z.alGeeindigd with
    | some d => z.handeling.ervoor.eindigendOp d
    | none => if z.volgens675 then z.handeling.ervoor.alsOnbepaald else z.handeling.ervoor }

/-- De overeenkomst zoals zij op de dag van de opzegging geldt. -/
@[artikel "7:677" 3, artikel "7:668a" 1]
def Staandevoetzaak.dienst (z : Staandevoetzaak) : Arbeidscontract := (z.geldendeHandeling.ervoor.duurMetAow.geval z.geldendeHandeling.geval.op).dienst

/-- Art. 7:677 lid 2: is er een vergoeding verschuldigd door de partij die de dringende reden gaf? De ander moet van zijn bevoegdheid "gebruik hebben gemaakt", dus terecht onverwijld hebben opgezegd, en toen moest er nog een overeenkomst zijn. -/
@[artikel "7:677" 2]
def Staandevoetzaak.doorSchuld (z : Staandevoetzaak) : Bool := z.handeling.staandeVoet.any (·.terecht) && z.opzetOfSchuld && z.alGeeindigd.all (z.handeling.geval.op ≤ ·)

/-- Art. 7:677 lid 4: is "een arbeidsovereenkomst voor bepaalde tijd die niet tussentijds kan worden opgezegd, in strijd met lid 1" opgezegd? -/
@[artikel "7:677" 4]
def Staandevoetzaak.inStrijd (z : Staandevoetzaak) : Bool := !z.geldendeHandeling.zonderTermijn && !z.dienst.opzegbaarTegen z.handeling.tegen

/-- Art. 7:677 lid 2 en 4: wie aan de ander een vergoeding verschuldigd is. -/
@[artikel "7:677" 2, artikel "7:677" 4]
def Staandevoetzaak.betaler (z : Staandevoetzaak) : Option Arbeidspartij :=
  if z.doorSchuld then some z.handeling.geval.door.wederpartij else if z.inStrijd then some z.handeling.geval.door else none

/-- **Voor één opzegging geldt hoogstens één vergoeding**: die van art. 7:672 lid 11, die van art. 7:677 lid 2 of die van lid 4. Een terechte opzegging op staande voet kost de opzegger niets. -/
theorem art7_677_hoogstensEen (z : Staandevoetzaak) : (z.doorSchuld = true → z.inStrijd = false ∧ z.geldendeHandeling.teVroegVoor = none) ∧ (z.inStrijd = true → z.doorSchuld = false ∧ z.geldendeHandeling.teVroegVoor = none) ∧
    (z.handeling.staandeVoet.any (·.terecht) = true → z.betaler ≠ some z.handeling.geval.door) := by
  have s (h : z.handeling.staandeVoet.any (·.terecht) = true) : z.geldendeHandeling.zonderTermijn = true := by
    have t : z.geldendeHandeling.staandeVoet = z.handeling.staandeVoet := rfl
    simp [Opzeghandeling.zonderTermijn, t, h]
  have w (p : Arbeidspartij) : p.wederpartij ≠ p := by cases p <;> decide
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · simp only [Staandevoetzaak.doorSchuld, Bool.and_eq_true] at h
    simp [Staandevoetzaak.inStrijd, Opzeghandeling.teVroegVoor, s h.1.1]
  · simp only [Staandevoetzaak.inStrijd, Staandevoetzaak.dienst, Bool.and_eq_true, Bool.not_eq_true'] at h
    have t : z.geldendeHandeling.tegen = z.handeling.tegen := rfl
    refine ⟨?_, by simp [Opzeghandeling.teVroegVoor, t, h.2]⟩
    cases k : z.handeling.staandeVoet.any (·.terecht)
    · simp [Staandevoetzaak.doorSchuld, k]
    · simp [s k] at h
  · simp only [Staandevoetzaak.betaler, Staandevoetzaak.inStrijd, s h, Bool.not_true, Bool.false_and]
    split <;> simp [w]

/-- **Wie in de proeftijd opzegt tegen een dag in de proeftijd, betaalt geen loon over de rest van de termijn of het contract, ook niet bij een contract dat niet tussentijds kan worden opgezegd.** Art. 7:672 lid 11 en 7:677 lid 4 gelden dan niet; een dag na de proeftijd kan dat wel. De transitievergoeding staat hierbuiten, zie `art7_676_en_7_673`. -/
theorem art7_676_lid1_tijdelijk (z : Staandevoetzaak) (laatste : Dag) (l : z.handeling.proeftijdTot = some laatste) (h : z.handeling.geval.op ≤ laatste) (k : z.handeling.tegen ≤ laatste) : z.inStrijd = false ∧ z.geldendeHandeling.teVroegVoor = none ∧
    (let op := Datum.nr ⟨2026, 1, 15⟩; let k (laatste : Dag) : Staandevoetzaak := { handeling := { geval := { op := op, door := .werkgever, duur := { einde := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) } } } }, tegen := op, proeftijdTot := some laatste } }
      (k op).inStrijd = false ∧ (k (op - 1)).inStrijd = true) := by
  have o : z.geldendeHandeling.geval.op = z.handeling.geval.op := by
    simp only [Staandevoetzaak.geldendeHandeling, Opzegtermijngeval.alsOnbepaald, Opzegtermijngeval.eindigendOp]; split <;> (try split) <;> (try split) <;> rfl
  have t : z.geldendeHandeling.zonderTermijn = true := by
    have p : z.geldendeHandeling.proeftijdTot = some laatste := l
    have q : z.geldendeHandeling.tegen = z.handeling.tegen := rfl
    simp [Opzeghandeling.zonderTermijn, o, p, q, tijdensProeftijd, h, k]
  exact ⟨by simp [Staandevoetzaak.inStrijd, t], by simp [Opzeghandeling.teVroegVoor, t], by decide +kernel⟩

/-- **Wie op de valreep van de proeftijd opzegt tegen een dag erna, moet zich aan de gewone regels houden.** De proeftijd loopt tot en met 31 januari en op 15 januari wordt opgezegd. Tegen 31 januari mag dat zonder gevolgen. Tegen 1 februari is een vast contract te vroeg opgezegd, want de termijn loopt tot en met 28 februari, en een jaarcontract is in strijd met art. 7:677 opgezegd. -/
theorem art7_676_lid1_latereDag : let z (duur : Dienstduur) (tegen : Datum) : Staandevoetzaak := { handeling := { geval := { op := Datum.nr ⟨2026, 1, 15⟩, door := .werkgever, duur := { einde := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := duur } } } }, tegen := tegen.nr, proeftijdTot := some (Datum.nr ⟨2026, 1, 31⟩) } }
    let jaar : Dienstduur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩); let vroeg (z : Staandevoetzaak) := z.geldendeHandeling.teVroegVoor.map Kalender.datumVan
    vroeg (z .onbepaald ⟨2026, 1, 31⟩) = none ∧ vroeg (z .onbepaald ⟨2026, 2, 1⟩) = some ⟨2026, 2, 28⟩ ∧ (z jaar ⟨2026, 1, 31⟩).inStrijd = false ∧ (z jaar ⟨2026, 2, 1⟩).inStrijd = true := by decide +kernel

/-- **Ook bij ontslag in de proeftijd kan de werkgever een transitievergoeding moeten betalen**, hoe kort de werknemer er ook werkte. Art. 7:673 lid 7 zondert de proeftijd niet uit. Gaat de werknemer zelf weg, dan is er geen, tenzij hij dat doet door ernstig verwijtbaar handelen of nalaten van de werkgever (art. 7:673 lid 1 onder b). -/
theorem art7_676_en_7_673 : let op := Datum.nr ⟨2026, 1, 15⟩; let p := voorbeeldProeftijdbeding ⟨2026, 1, 31⟩; let g (door : Arbeidspartij) := voorbeeldTransitie { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, andersGeeindigd := some op }, initiatief := door, maandloon := 310000 }
    (voorbeeldOpzegging .werkgever ⟨2026, 1, 1⟩ ⟨2026, 1, 15⟩).eindeMetProeftijd (some p) = some op ∧ (g .werkgever).recht = true ∧ ((g .werkgever).voorKosten.any fun b => decide (0 < b.1)) = true ∧ (g .werknemer).recht = false ∧
    { g .werknemer with laatste := { (g .werknemer).laatste with verwijtWerkgever := true } }.recht = true := by decide +kernel

/-! ## Hoeveel (art. 7:677 lid 3 tot en met 6) -/

/-- De dag waarop een contract voor bepaalde tijd "van rechtswege zou zijn geëindigd". -/
@[artikel "7:677" 3, artikel "7:677" 4]
def Staandevoetzaak.contracteinde (z : Staandevoetzaak) : Option Dag := if z.dienst.bepaaldeTijd then z.dienst.duur.laatste.or z.geschatEinde else none

/-- "het in geld vastgestelde loon" van de dag na het einde tot en met dag `tot`. Is die dag onbekend, dan is het bedrag dat ook. Was de overeenkomst al beëindigd tegen een andere dag dan `tegen`, dan telt het loon niet verder dan die dag. -/
@[artikel "7:677" 3, artikel "7:677" 4, artikel "7:677" 5]
def Staandevoetzaak.loonTot (z : Staandevoetzaak) (tot : Option Dag) : Option Nat :=
  tot.map fun t => geldloonOver (inGeldVastgesteld z.loon) (z.handeling.tegen + 1) (z.dienst.tenLaatste z.handeling.tegen t)

/-- Geldt onderdeel a van lid 3? Bij een overeenkomst die tussentijds kan worden opgezegd of voor onbepaalde tijd is, en ook als de afgesproken tijd voor de dag van de opzegging al om was en het contract toch doorliep zonder te zijn voortgezet volgens art. 7:668 lid 5: het eindigt dan niet meer van rechtswege, en is met de gewone termijn op te zeggen (`Opzegduur.geval`). Op de laatste dag zelf is de tijd nog niet om. -/
@[artikel "7:677" 3, artikel "7:667" 2, artikel "7:668" 5]
def Staandevoetzaak.onderdeelA (z : Staandevoetzaak) : Bool := z.dienst.tussentijdsOpzegbaar

/-- Art. 7:677 lid 3: de vergoeding van lid 2, voor de rechter haar bijstelt. Onderdeel a: tot de dag van "regelmatige opzegging". Onderdeel b: tot het einde van het contract; `none`: dat is niet bekend. -/
@[artikel "7:677" 3]
def Staandevoetzaak.volgensLid3 (z : Staandevoetzaak) : Option Nat := z.loonTot (if z.onderdeelA then z.geldendeHandeling.ervoor.regelmatigEinde else z.contracteinde)

/-- Art. 7:677 lid 5 onder a: de grens bij matigen: het loon tot de dag die volgt uit "de opzegtermijn, bedoeld in artikel 672". Alleen voor de vergoeding van lid 3 onder a. -/
@[artikel "7:677" 5]
def Staandevoetzaak.bodemLid5 (z : Staandevoetzaak) : Option Nat := if z.onderdeelA then z.loonTot (Opzegtermijngeval.regelmatigEinde { z.geldendeHandeling.ervoor with afspraken := {} }) else some 0

/-- Een vergoeding nadat de rechter haar heeft bijgesteld. `billijk`: wat hem met het oog op de omstandigheden billijk voorkomt; `none`: hij laat haar staan. `hoger`: de wet laat ook een hoger bedrag toe. -/
@[artikel "7:677" 4, artikel "7:677" 5, artikel "7:677" 6]
def naBijstelling (vergoeding bodem : Nat) (hoger : Bool) : Option Nat → Nat
  | none => vergoeding
  | some b => if vergoeding < b && hoger then b else gematigdTot vergoeding bodem b

/-- Hetzelfde als de vergoeding zelf onbekend kan zijn. Dan is de uitkomst alleen bekend als zij voor elke vergoeding gelijk is: de rechter matigt tot nul zonder grens, of hij mag ook verhogen en blijft niet onder de grens. -/
@[artikel "7:677" 4, artikel "7:677" 5, artikel "7:677" 6]
def bijgesteldeVergoeding (vergoeding : Option Nat) (bodem : Nat) (hoger : Bool) (billijk : Option Nat) : Option Nat := match vergoeding with
  | some v => some (naBijstelling v bodem hoger billijk)
  | none => billijk.filter fun b => (hoger && decide (bodem ≤ b)) || max bodem b == 0

/-- **Wat zonder bekende vergoeding wordt genoemd, klopt voor elke vergoeding.** -/
theorem bijgesteldeVergoeding_klopt (bodem : Nat) (hoger : Bool) (billijk : Option Nat) (r : Nat) (h : bijgesteldeVergoeding none bodem hoger billijk = some r) (v : Nat) : naBijstelling v bodem hoger billijk = r := by
  cases billijk with
  | none => cases h
  | some b =>
    simp only [bijgesteldeVergoeding, Option.filter_some, Option.ite_none_right_eq_some, Option.some.injEq, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨c, rfl⟩ := h
    simp only [naBijstelling, gematigdTot]
    rcases c with ⟨hh, c⟩ | c
    · simp only [hh, Bool.and_true, decide_eq_true_eq]; split <;> omega
    · have : ¬ v < b := by omega
      simp only [this, decide_false, Bool.false_and, Bool.false_eq_true, ite_false]; omega

/-- **Mag de rechter ook verhogen, dan is elk bedrag vanaf de grens zeker**, ook de grens zelf. Een lager bedrag is dat niet, en zonder die bevoegdheid is alleen nul zonder grens zeker. -/
theorem bijgesteldeVergoeding_grens : let b := bijgesteldeVergoeding none
    b 5 true (some 5) = some 5 ∧ b 5 true (some 4) = none ∧ b 5 false (some 5) = none ∧ b 0 false (some 0) = some 0 ∧ b 5 false (some 0) = none ∧ b 0 true none = none := by decide

/-- **Art. 7:677 lid 2, 3 en 5**: wat de partij die de reden gaf, moet betalen. Hoger kan alleen "indien de opzegging geschiedt door de werknemer". `none`: het bedrag is onbekend. -/
@[artikel "7:677" 2, artikel "7:677" 3, artikel "7:677" 5]
def Staandevoetzaak.vergoedingLid2 (z : Staandevoetzaak) (billijk : Option Nat) : Option Nat :=
  if z.doorSchuld then z.bodemLid5.bind fun b => bijgesteldeVergoeding z.volgensLid3 b (z.handeling.geval.door == .werknemer) billijk else some 0

/-- Art. 7:677 lid 4, laatste zin: kan de werknemer de kantonrechter verzoeken "de opzegging te vernietigen"? -/
@[artikel "7:677" 4]
def Staandevoetzaak.vernietigbaar (z : Staandevoetzaak) : Bool := z.inStrijd && z.handeling.geval.door == .werkgever

/-- **Art. 7:677 lid 4 en 6**: wat de partij die in strijd met lid 1 opzegt, moet betalen. De grens bij matigen is het loon voor drie maanden. Hoger kan alleen "ten laste van de werknemer" met een aangewezen functie. `vernietigd`: de rechter vernietigde de opzegging op verzoek van de werknemer. `none`: het bedrag is onbekend. -/
@[artikel "7:677" 4, artikel "7:677" 6]
def Staandevoetzaak.vergoedingLid4 (z : Staandevoetzaak) (billijk : Option Nat) (vernietigd : Bool := false) : Option Nat :=
  if z.inStrijd && !(vernietigd && z.vernietigbaar) then
    bijgesteldeVergoeding (z.loonTot z.contracteinde) (3 * (inGeldVastgesteld z.loon * loonnoemer)) (z.handeling.geval.door == .werknemer && z.functie.any fun (a, k) => hogereVergoedingMogelijk a k) billijk
  else some 0

/-- Opzegging per direct op 15 januari 2026 door `door`, bij een maandloon van € 3.100 en een auto van de zaak. `reden`: of er een terechte dringende reden is, die de ander door zijn schuld gaf. -/
def voorbeeldStaandeVoet (door : Arbeidspartij) (dienst : Arbeidscontract) (reden : Bool) : Staandevoetzaak :=
  { handeling := { geval := { op := Datum.nr ⟨2026, 1, 15⟩, door := door, duur := { einde := { dienst := dienst } } }, tegen := Datum.nr ⟨2026, 1, 15⟩, staandeVoet := some ⟨reden, true, true⟩ }, opzetOfSchuld := true, loon := [(.geld, 310000), (.ander, 50000)] }

/-- Een contract van 1 juli 2025 tot en met dag `laatste`; `t`: wie tussentijds kan opzeggen. -/
def voorbeeldTijdcontract (laatste : Datum) (t : List Arbeidspartij) : Arbeidscontract := { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .totEnMet laatste.nr, tussentijds := t }

/-- **Wie door zijn schuld op staande voet wordt ontslagen, betaalt het loon tot de dag waarop hij gewoon ontslagen had kunnen zijn.** Na tien jaar dienst is dat 30 april: € 10.900. Zegt de werknemer op door schuld van de werkgever, dan is het tot en met 28 februari. Zonder schuld is er niets. Deugt de reden niet, dan is de ander niets verschuldigd, maar betaalt de werkgever zelf omdat hij te vroeg opzegde (art. 7:672 lid 11). -/
theorem art7_677_lid2_lid3a : let vast : Arbeidscontract := { ingang := Datum.nr ⟨2016, 1, 1⟩ }; let z (p : Arbeidspartij) := voorbeeldStaandeVoet p vast true
    (z .werkgever).vergoedingLid2 none = some (1090000 * loonnoemer) ∧ (z .werkgever).betaler = some .werknemer ∧ (z .werknemer).vergoedingLid2 none = some (470000 * loonnoemer) ∧ (z .werknemer).betaler = some .werkgever ∧
    { z .werkgever with opzetOfSchuld := false }.vergoedingLid2 none = some 0 ∧ { z .werkgever with opzetOfSchuld := false }.betaler = none ∧ (voorbeeldStaandeVoet .werkgever vast false).vergoedingLid2 none = some 0 ∧
    (voorbeeldStaandeVoet .werkgever vast false).handeling.vergoeding 310000 = 1090000 * loonnoemer ∧ (z .werkgever).handeling.vergoeding 310000 = 0 := by decide +kernel

/-- **Bij een contract dat niet tussentijds kan worden opgezegd, telt het loon tot het einde van het contract.** Kunnen beide partijen wel tussentijds opzeggen, dan telt alleen de opzegtermijn, maar nooit langer dan het contract. Bij een project telt de geschatte dag; zonder schatting is het bedrag onbekend. -/
theorem art7_677_lid3b : let beide : List Arbeidspartij := [.werkgever, .werknemer]; let v (d : Arbeidscontract) := (voorbeeldStaandeVoet .werkgever d true).volgensLid3; let dec : Datum := ⟨2026, 12, 31⟩
    v (voorbeeldTijdcontract dec []) = some (3570000 * loonnoemer) ∧ v (voorbeeldTijdcontract dec [.werkgever]) = some (3570000 * loonnoemer) ∧ v (voorbeeldTijdcontract dec beide) = some (470000 * loonnoemer) ∧ v (voorbeeldTijdcontract ⟨2026, 1, 31⟩ beide) = some (160000 * loonnoemer) ∧
    (let project := voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } true; project.volgensLid3 = none ∧ { project with geschatEinde := some (Datum.nr ⟨2026, 3, 31⟩) }.volgensLid3 = some (780000 * loonnoemer)) := by decide +kernel

/-- **De rechter kan een afgesproken lange opzegtermijn terugbrengen tot die van de wet.** Spraken partijen voor de werkgever twaalf maanden af, dan is de vergoeding € 38.800 en de ondergrens bij tien jaar dienst € 10.900. Bij een contract dat niet tussentijds kan worden opgezegd, kan hij tot nul gaan. -/
theorem art7_677_lid5a : let lang (z : Staandevoetzaak) := { z with handeling := { z.handeling with geval := { z.handeling.geval with afspraken := { werkgever := some { maanden := 12 } } } } }; let z := lang (voorbeeldStaandeVoet .werkgever { ingang := Datum.nr ⟨2016, 1, 1⟩ } true)
    z.vergoedingLid2 none = some (3880000 * loonnoemer) ∧ z.vergoedingLid2 (some 0) = some (1090000 * loonnoemer) ∧ z.vergoedingLid2 (some (2000000 * loonnoemer)) = some (2000000 * loonnoemer) ∧ z.vergoedingLid2 (some (9000000 * loonnoemer)) = some (3880000 * loonnoemer) ∧
    (voorbeeldStaandeVoet .werkgever (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) true).vergoedingLid2 (some 0) = some 0 := by decide +kernel

/-- Kan een contract tussentijds worden opgezegd, dan is de dag van regelmatige opzegging altijd bekend. -/
theorem Opzegtermijngeval.regelmatigEinde_bekend (g : Opzegtermijngeval) (h : (g.duurMetAow.geval g.op).dienst.tussentijdsOpzegbaar = true) : g.regelmatigEinde.isSome = true := by
  have o (d : Dag) : (g.duurMetAow.geval g.op).dienst.opzegbaarTegen d = true := by
    rw [Arbeidscontract.opzegbaarTegen, ← Arbeidscontract.tussentijdsOpzegbaar, h, Bool.true_or]
  simp only [Opzegtermijngeval.regelmatigEinde, Opzegtermijngeval.regelmatigEindeNa, o, ite_true, Option.isSome_some]

/-- De grens van lid 5 onder a is altijd bekend, ook als het bedrag van lid 3 dat niet is. -/
theorem Staandevoetzaak.bodemLid5_bekend (z : Staandevoetzaak) : z.bodemLid5.isSome = true := by
  unfold Staandevoetzaak.bodemLid5
  split
  · rename_i h
    rw [Staandevoetzaak.loonTot, Option.isSome_map]
    exact Opzegtermijngeval.regelmatigEinde_bekend { z.geldendeHandeling.ervoor with afspraken := {} } h
  · rfl

/-- **Alleen de werkgever kan meer moeten betalen dan het loon over de termijn**: zegt de werknemer op door schuld van de werkgever, dan kan de rechter verhogen. Andersom kan hij alleen verlagen. -/
theorem art7_677_lid5b (z : Staandevoetzaak) (v b : Nat) (h : z.doorSchuld = true) (hv : z.volgensLid3 = some v) (k : v < b) :
    (z.handeling.geval.door = .werknemer → z.vergoedingLid2 (some b) = some b) ∧ (z.handeling.geval.door = .werkgever → z.vergoedingLid2 (some b) = some v) := by
  obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 z.bodemLid5_bekend
  refine ⟨fun d => by simp [Staandevoetzaak.vergoedingLid2, bijgesteldeVergoeding, naBijstelling, h, d, hv, hn, k], fun d => ?_⟩
  have e : (Arbeidspartij.werkgever == .werknemer) = false := rfl
  simp only [Staandevoetzaak.vergoedingLid2, bijgesteldeVergoeding, naBijstelling, h, d, e, hv, hn, Option.bind_some, Bool.and_false, ite_true, gematigdTot]
  exact congrArg some (Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt k) (Nat.le_max_right ..)))

/-- **Loopt een contract tot het einde van een project en weet niemand wanneer dat is, dan is de vergoeding onbekend, en niet nul.** Met een schatting is er wel een bedrag. Matigt de rechter de vergoeding van lid 2 tot nul, dan is zij nul: daarvoor geldt geen grens. Bij lid 4 kan dat niet, want daar geldt de grens van drie maanden.
Is de vergoeding voor de werknemer, dan kan de rechter haar bij lid 2 ook zonder dat einde op een bedrag stellen: hoger en lager mag allebei. -/
theorem art7_677_onbekendEinde : let z (p : Arbeidspartij) (reden : Bool) := voorbeeldStaandeVoet p { ingang := Datum.nr ⟨2025, 7, 1⟩, duur := .nietKalender true none } reden; let s (z : Staandevoetzaak) := { z with geschatEinde := some (Datum.nr ⟨2026, 3, 31⟩) }
    (z .werkgever true).vergoedingLid2 none = none ∧ (z .werkgever true).vergoedingLid2 (some 0) = some 0 ∧ (z .werkgever true).vergoedingLid2 (some 1) = none ∧ (z .werknemer true).vergoedingLid2 none = none ∧ (z .werknemer true).vergoedingLid2 (some 500) = some 500 ∧
    (z .werkgever false).vergoedingLid4 none = none ∧ (z .werkgever false).vergoedingLid4 (some 0) = none ∧ (z .werkgever false).betaler = some .werkgever ∧ (s (z .werkgever true)).vergoedingLid2 none = some (780000 * loonnoemer) ∧ (s (z .werkgever false)).vergoedingLid4 none = some (780000 * loonnoemer) := by decide +kernel

/-- **Wie een vast jaarcontract zonder goede reden afbreekt, betaalt het loon tot het einde, en de rechter kan dat verlagen tot drie maanden.** Dat geldt voor beide partijen. Was er minder dan drie maanden te gaan, dan blijft het bij het resterende loon.
Loopt het contract af, kan het tussentijds worden opgezegd, of is er een goede reden, dan geldt lid 4 niet. -/
theorem art7_677_lid4 (p : Arbeidspartij) : let z (d : Arbeidscontract) := voorbeeldStaandeVoet p d false; let jaar := z (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []); let kort := z (voorbeeldTijdcontract ⟨2026, 2, 28⟩ [])
    jaar.betaler = some p ∧ jaar.vergoedingLid4 none = some (3570000 * loonnoemer) ∧ jaar.vergoedingLid4 (some 0) = some (930000 * loonnoemer) ∧ jaar.vergoedingLid4 (some (1000000 * loonnoemer)) = some (1000000 * loonnoemer) ∧ jaar.vergoedingLid4 (some (9000000 * loonnoemer)) = some (3570000 * loonnoemer) ∧
    kort.vergoedingLid4 none = some (470000 * loonnoemer) ∧ kort.vergoedingLid4 (some 0) = some (470000 * loonnoemer) ∧ (z (voorbeeldTijdcontract ⟨2026, 1, 15⟩ [])).inStrijd = false ∧ (z (voorbeeldTijdcontract ⟨2026, 1, 16⟩ [])).inStrijd = true ∧
    (z (voorbeeldTijdcontract ⟨2026, 12, 31⟩ [.werkgever, .werknemer])).vergoedingLid4 none = some 0 ∧ (voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) true).vergoedingLid4 none = some 0 ∧
    { jaar with handeling := { jaar.handeling with proeftijdTot := some (Datum.nr ⟨2026, 1, 15⟩) } }.vergoedingLid4 none = some 0 := by cases p <;> decide +kernel

/-- **De werknemer kan in plaats van geld zijn baan terugvragen, de werkgever niet.** Vernietigt de rechter het ontslag, dan is er geen vergoeding. -/
theorem art7_677_lid4_vernietigen (z : Staandevoetzaak) (b : Option Nat) : (z.vernietigbaar = true → z.vergoedingLid4 b true = some 0) ∧ (z.handeling.geval.door = .werknemer → z.vernietigbaar = false ∧ z.vergoedingLid4 b true = z.vergoedingLid4 b) ∧
    (voorbeeldStaandeVoet .werkgever (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false).vernietigbaar = true := by
  refine ⟨fun h => by simp [Staandevoetzaak.vergoedingLid4, h], fun d => ?_, by decide +kernel⟩
  have e : z.vernietigbaar = false := by rw [Staandevoetzaak.vernietigbaar, d]; exact Bool.and_false _
  simp [Staandevoetzaak.vergoedingLid4, e]

/-- **Een profvoetballer die zijn contract breekt, kan meer moeten betalen dan zijn loon**, als de Minister zijn functie in beide regelingen aanwees. Een club die hem ten onrechte ontslaat, betaalt nooit meer dan het resterende loon. -/
theorem art7_677_lid6 (k : Ketenuitsluitingsgrond) (h : k.doorMinister = true) : let z (p : Arbeidspartij) (f : Option (Bool × Ketenuitsluitingsgrond)) := { voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false with functie := f }.vergoedingLid4 (some (9000000 * loonnoemer))
    z .werknemer (some (true, k)) = some (9000000 * loonnoemer) ∧ z .werknemer (some (false, k)) = some (3570000 * loonnoemer) ∧ z .werknemer none = some (3570000 * loonnoemer) ∧ z .werkgever (some (true, k)) = some (3570000 * loonnoemer) ∧ z .werknemer (some (true, .educatie true [])) = some (3570000 * loonnoemer) := by
  have m (a : Bool) : hogereVergoedingMogelijk a k = a := by simp [hogereVergoedingMogelijk, h]
  have v (z : Staandevoetzaak) (a : Bool) (i : z.inStrijd = true) (b : Option Nat) : { z with functie := some (a, k) }.vergoedingLid4 b =
      bijgesteldeVergoeding (z.loonTot z.contracteinde) (3 * (inGeldVastgesteld z.loon * loonnoemer)) (z.handeling.geval.door == .werknemer && a) b := by
    have j : { z with functie := some (a, k) }.inStrijd = true := i
    simp only [Staandevoetzaak.vergoedingLid4, j, Option.any_some, m, Bool.false_and, Bool.not_false, Bool.and_self, ite_true]; rfl
  refine ⟨?_, ?_, by decide +kernel, ?_, by decide +kernel⟩ <;> refine (v _ _ (by decide +kernel) _).trans ?_ <;> decide +kernel

/-- **Wie na de dood van de werkgever opzegt zoals art. 7:675 toestaat, breekt zijn tijdelijke contract niet.** Het contract loopt tot en met 31 december 2026 en de werkgever overleed op 10 januari. De werknemer die op 15 januari opzegt tegen 28 februari, betaalt niets; de erfgenamen evenmin. Gaat hij per direct weg, dan betaalt hij alleen de opzegtermijn
(art. 7:672 lid 11), en niet het loon tot het einde van het jaar. Leeft de werkgever nog, of zeggen de erfgenamen op terwijl de werknemer ziek is, dan geldt lid 4 wel. -/
theorem art7_677_lid4_en_7_675 : let o : Sterfopzegging := { overlijden := { overleden := Datum.nr ⟨2026, 1, 10⟩ }, door := .werknemer, geval := { op := Datum.nr ⟨2026, 1, 15⟩ } }; let erf := { o with door := .erfgenamen }; let feb := Datum.nr ⟨2026, 2, 28⟩
    let z (p : Arbeidspartij) (s : Option Sterfopzegging) (tegen : Dag) : Staandevoetzaak := let b := voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false; { b with handeling := { b.handeling with tegen := tegen }, naDood := s }
    let w := z .werknemer (some o) feb; let direct := z .werknemer (some o) (Datum.nr ⟨2026, 1, 15⟩)
    w.inStrijd = false ∧ w.vergoedingLid4 none = some 0 ∧ w.geldendeHandeling.vergoeding 310000 = 0 ∧ (z .werkgever (some erf) feb).vergoedingLid4 none = some 0 ∧ direct.vergoedingLid4 none = some 0 ∧ direct.geldendeHandeling.vergoeding 310000 = 470000 * loonnoemer ∧
    (z .werknemer none feb).vergoedingLid4 none = some (3100000 * loonnoemer) ∧ (z .werkgever (some { erf with feiten := { ziekte := voorbeeldZiek ⟨2026, 1, 1⟩ } }) feb).inStrijd = true ∧ (z .werknemer (some { o with overlijden := { overleden := Datum.nr ⟨2026, 1, 16⟩ } }) feb).inStrijd = true ∧
    (z .werkgever (some o) feb).inStrijd = true := by decide +kernel

/-- Een contract dat hier een vaste laatste dag krijgt, rekent verder met die dag: er is geen opzegging nodig, dus lid 5 van art. 7:668 zet het niet voort. Over een voortzetting volgens lid 4 zegt dit niets. -/
theorem Opzegtermijngeval.eindigendOp_geval (g : Opzegtermijngeval) (dag : Dag) : (g.eindigendOp dag).duurMetAow.geval (g.eindigendOp dag).op = (g.eindigendOp dag).duur.einde := by
  rw [Opzegduur.geval, Opzegduur.opDag_zelf _ _ (.inl rfl) rfl rfl]; rfl

/-- Eindigde de overeenkomst al op dag `dag`, dan geeft een opzegging nooit een later einde. -/
theorem Opzegtermijngeval.eindigendOp_einde (g : Opzegtermijngeval) (dag : Dag) : ∃ e, (g.eindigendOp dag).regelmatigEinde = some e ∧ e ≤ dag := by
  have v : ((g.eindigendOp dag).duurMetAow.geval (g.eindigendOp dag).op).opzeggingNodig = false := by rw [g.eindigendOp_geval]; rfl
  have l : ((g.eindigendOp dag).duurMetAow.geval (g.eindigendOp dag).op).dienst.duur.laatste = some dag := by rw [g.eindigendOp_geval]; rfl
  simp only [Opzegtermijngeval.regelmatigEinde, Opzegtermijngeval.regelmatigEindeNa, v, l, Bool.false_eq_true, ite_false, Option.getD_some]
  repeat' split
  all_goals first | exact ⟨_, rfl, Nat.min_le_right ..⟩ | exact ⟨_, rfl, Nat.le_refl _⟩

/-- **Is er geen overeenkomst meer, dan kost een opzegging niets**: niet wegens de opzegtermijn, niet wegens het restant van het contract, en ook niet voor wie een dringende reden gaf. Eindigde zij voor de dag van de opzegging, dan kan ook de rechter niets toekennen. -/
theorem art7_677_alGeeindigd (z : Staandevoetzaak) (d : Dag) (h : z.alGeeindigd = some d) (t : d ≤ z.handeling.tegen) : z.inStrijd = false ∧ z.geldendeHandeling.teVroegVoor = none ∧ (∀ b, z.vergoedingLid4 b = some 0) ∧ z.vergoedingLid2 none = some 0 ∧
    (d < z.handeling.geval.op → z.betaler = none ∧ ∀ b, z.vergoedingLid2 b = some 0) := by
  have g : z.geldendeHandeling.geval = z.handeling.ervoor.eindigendOp d := by simp only [Staandevoetzaak.geldendeHandeling, h]
  have gv : z.geldendeHandeling.ervoor = z.handeling.ervoor.eindigendOp d := by rw [Opzeghandeling.ervoor, g]; rfl
  have gd : (z.geldendeHandeling.ervoor.duurMetAow.geval z.geldendeHandeling.geval.op) = (z.handeling.ervoor.eindigendOp d).duur.einde := by rw [gv, g]; exact Opzegtermijngeval.eindigendOp_geval _ _
  have g' : z.geldendeHandeling.tegen = z.handeling.tegen := rfl
  obtain ⟨e, he, hd⟩ := Opzegtermijngeval.eindigendOp_einde z.handeling.ervoor d
  have l : z.dienst.duur = .totEnMet d := by rw [Staandevoetzaak.dienst, gd]; rfl
  have a : z.dienst.andersGeeindigd = none := by rw [Staandevoetzaak.dienst, gd]; rfl
  have o : z.dienst.opzegbaarTegen z.handeling.tegen = true := by simp [Arbeidscontract.opzegbaarTegen, l, Dienstduur.laatste, t]
  have i : z.inStrijd = false := by simp [Staandevoetzaak.inStrijd, o]
  have nul (m x : Nat) (hx : x ≤ d) : geldloonOver m (z.handeling.tegen + 1) x = 0 := by
    have : x + 1 - (z.handeling.tegen + 1) = 0 := Nat.sub_eq_zero_of_le (Nat.succ_le_succ (Nat.le_trans hx t))
    simp [geldloonOver, maanddelen, this]
  have v : z.volgensLid3 = some 0 := by
    have c : z.contracteinde = some d := by simp [Staandevoetzaak.contracteinde, Arbeidscontract.bepaaldeTijd, l, Dienstduur.laatste]
    simp only [Staandevoetzaak.volgensLid3, Staandevoetzaak.loonTot, Arbeidscontract.tenLaatste, gv, he, c, a]
    split <;> simp [nul _ _ hd, nul _ _ (Nat.le_refl d)]
  refine ⟨i, ?_, fun b => by simp [Staandevoetzaak.vergoedingLid4, i], ?_, fun k => ?_⟩
  · have n : ¬ z.handeling.tegen < e := Nat.not_lt.2 (Nat.le_trans hd t)
    have a' : (z.geldendeHandeling.ervoor.duurMetAow.geval z.geldendeHandeling.geval.op).dienst.andersGeeindigd = none := a
    have he' : z.geldendeHandeling.ervoor.regelmatigEinde = some e := by rw [gv]; exact he
    simp [Opzeghandeling.teVroegVoor, Arbeidscontract.tenLaatste, a', he', g', n, Option.filter]
  · obtain ⟨n, hn⟩ := Option.isSome_iff_exists.1 z.bodemLid5_bekend
    simp [Staandevoetzaak.vergoedingLid2, hn, v, bijgesteldeVergoeding, naBijstelling]
  · have n : ¬ z.handeling.geval.op ≤ d := Nat.not_le.2 k
    have s : z.doorSchuld = false := by simp [Staandevoetzaak.doorSchuld, h, n]
    exact ⟨by simp [Staandevoetzaak.betaler, s, i], fun b => by simp [Staandevoetzaak.vergoedingLid2, s]⟩

/-- **Een contract dat al voorbij is, kan niemand meer op staande voet opzeggen.** Eindigde een vast contract of een jaarcontract op 14 januari, dan geeft een opzegging op 15 januari niets; eindigde het op 15 januari zelf, dan kon het nog. Was een tijdelijk contract op 31 december verstreken, dan kan de rechter de werknemer ook niets extra's geven.
Moest dat contract nog worden opgezegd (art. 7:667 lid 2), dan liep het wel door. Was het al beëindigd tegen 31 januari, dan telt het loon maar tot en met die dag. -/
theorem art7_677_geenOvereenkomst : let vast (e : Datum) : Arbeidscontract := { ingang := Datum.nr ⟨2016, 1, 1⟩, andersGeeindigd := some e.nr }; let jaar (e : Datum) := { voorbeeldTijdcontract ⟨2026, 12, 31⟩ [] with andersGeeindigd := some e.nr }; let om := voorbeeldStaandeVoet .werknemer (voorbeeldTijdcontract ⟨2025, 12, 31⟩ []) true
    let lid2 (d : Arbeidscontract) := (voorbeeldStaandeVoet .werkgever d true).vergoedingLid2 none; let lid4 (d : Arbeidscontract) := (voorbeeldStaandeVoet .werkgever d false).vergoedingLid4 none
    lid2 (vast ⟨2026, 1, 10⟩) = some 0 ∧ lid2 (vast ⟨2026, 1, 14⟩) = some 0 ∧ lid2 (vast ⟨2026, 1, 15⟩) = some (1090000 * loonnoemer) ∧ lid4 (jaar ⟨2026, 1, 10⟩) = some 0 ∧ lid4 (jaar ⟨2026, 1, 14⟩) = some 0 ∧ lid4 (jaar ⟨2026, 1, 15⟩) = some (3570000 * loonnoemer) ∧
    (voorbeeldStaandeVoet .werkgever (vast ⟨2026, 1, 10⟩) false).geldendeHandeling.vergoeding 310000 = 0 ∧ om.vergoedingLid2 (some 500) = some 0 ∧ om.betaler = none ∧
    { om with handeling := { om.handeling with geval := { om.handeling.geval with duur := { einde := { om.handeling.geval.duur.einde with vereiste := { schriftelijkBepaald := true } } } } } }.betaler = some .werkgever ∧
    lid2 (vast ⟨2026, 1, 31⟩) = some (160000 * loonnoemer) ∧ lid4 (jaar ⟨2026, 1, 31⟩) = some (160000 * loonnoemer) := by decide +kernel

/-- **Wie opzegt tegen een dag waarop het contract al voorbij is, betaalt ook bij een tijdelijk contract niets.** Het jaarcontract was al beëindigd tegen 20 januari; een opzegging op 15 januari tegen 31 januari verandert daar niets aan, is niet in strijd met lid 1 en hoeft niet te worden vernietigd. Was het beëindigd tegen 28 februari, dan telt het loon over februari. -/
theorem art7_677_lid4_alBeeindigd : let z (e : Datum) : Staandevoetzaak := let z := voorbeeldStaandeVoet .werkgever { voorbeeldTijdcontract ⟨2026, 12, 31⟩ [] with andersGeeindigd := some e.nr } false; { z with handeling := { z.handeling with tegen := Datum.nr ⟨2026, 1, 31⟩ } }
    let v (e : Datum) := ((z e).inStrijd, (z e).betaler, (z e).vernietigbaar, (z e).vergoedingLid4 none)
    v ⟨2026, 1, 20⟩ = (false, none, false, some 0) ∧ v ⟨2026, 1, 30⟩ = (false, none, false, some 0) ∧ v ⟨2026, 2, 28⟩ = (true, some .werkgever, true, some (310000 * loonnoemer)) := by decide +kernel

/-- **Wie na zijn AOW-leeftijd is aangenomen en zijn voortgezette contract voortijdig opzegt, betaalt het loon tot het einde van dat contract.** Het liep van 2023 tot en met 2025 en is een jaar voortgezet. De werknemer zegt op 15 maart 2026 op tegen 30 april: acht maanden loon, € 24.800. Had hij de AOW-leeftijd niet, dan was het contract vast, zegde hij op tijd op en betaalde hij niets. -/
theorem art7_677_lid4_naAow : let e : Eindegeval := { dienst := { ingang := Datum.nr ⟨2023, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2025, 12, 31⟩) } }
    let z (aow : Option Dag) : Staandevoetzaak := { handeling := { geval := { op := Datum.nr ⟨2026, 3, 15⟩, door := .werknemer, duur := { einde := (e.naVoortzetting [] {}).getD e }, aow := aow }, tegen := Datum.nr ⟨2026, 4, 30⟩ }, loon := [(.geld, 310000)] }; let na := z (some (Datum.nr ⟨2022, 6, 1⟩))
    na.betaler = some .werknemer ∧ na.vergoedingLid4 none = some (2480000 * loonnoemer) ∧ (z none).betaler = none ∧ (z none).vergoedingLid4 none = some 0 ∧ (z none).geldendeHandeling.vergoeding 310000 = 0 := by decide +kernel

/-- **Was het contract al voorbij toen de werkgever stierf, dan telt het eerste einde.** Het liep af op 31 december; de werkgever stierf op 15 januari en diezelfde dag wordt opgezegd. Dan valt er niets op te zeggen, ook al eindigt het contract volgens afspraak door zijn dood. Andersom telt de sterfdag van 10 januari, als het contract op 12 januari was geëindigd. -/
theorem art7_677_lid2_vroegsteEinde : let z (einde : Datum) (dag : Nat) : Staandevoetzaak := { voorbeeldStaandeVoet .werknemer (voorbeeldTijdcontract einde []) true with naDood := some { overlijden := { overleden := Datum.nr ⟨2026, 1, dag⟩, eindigtVolgensOvereenkomst := true }, door := .werknemer, geval := { op := Datum.nr ⟨2026, 1, 15⟩ } } }
    (z ⟨2025, 12, 31⟩ 15).alGeeindigd = some (Datum.nr ⟨2025, 12, 31⟩) ∧ (z ⟨2025, 12, 31⟩ 15).doorSchuld = false ∧ (z ⟨2025, 12, 31⟩ 15).vergoedingLid2 (some 500) = some 0 ∧ (z ⟨2026, 1, 12⟩ 10).alGeeindigd = some (Datum.nr ⟨2026, 1, 10⟩) ∧ (z ⟨2026, 12, 31⟩ 15).doorSchuld = true := by decide +kernel

/-- **Moest een half jaarcontract worden opgezegd en gebeurde dat niet, dan loopt het nog een half jaar.** Het liep van 1 juli tot en met 31 december 2025. Geeft de werkgever op 15 januari door zijn schuld een dringende reden, dan betaalt hij het loon tot en met 30 juni: € 17.100. Zegt hij die dag zonder reden op, dan is dat in strijd met lid 1 en betaalt hij hetzelfde.
Hadden partijen de gevolgen geregeld, dan telt de gewone termijn, tot en met 28 februari. Loopt het contract nog, dan telt het loon tot de laatste dag, en op die dag zelf is er niets meer verschuldigd. -/
theorem art7_677_lid3_opzegvereiste : let z (p : Arbeidspartij) (reden geregeld : Bool) (einde : Datum) : Staandevoetzaak := let z := voorbeeldStaandeVoet p (voorbeeldTijdcontract einde []) reden; { z with handeling := { z.handeling with geval := { z.handeling.geval with duur := { einde := { z.handeling.geval.duur.einde with vereiste := { schriftelijkBepaald := true } }, gevolgenGeregeld := geregeld } } } }
    let lid2 (geregeld : Bool) (e : Datum) := (z .werknemer true geregeld e).vergoedingLid2 none; let zonder := z .werkgever false false ⟨2025, 12, 31⟩
    (z .werknemer true false ⟨2025, 12, 31⟩).betaler = some .werkgever ∧ lid2 false ⟨2025, 12, 31⟩ = some (1710000 * loonnoemer) ∧ zonder.betaler = some .werkgever ∧ zonder.vergoedingLid4 none = some (1710000 * loonnoemer) ∧ zonder.geldendeHandeling.vergoeding 310000 = 0 ∧
    lid2 true ⟨2025, 12, 31⟩ = some (470000 * loonnoemer) ∧ lid2 true ⟨2026, 1, 14⟩ = some (470000 * loonnoemer) ∧ lid2 true ⟨2026, 1, 15⟩ = some 0 ∧ lid2 false ⟨2026, 1, 15⟩ = some 0 ∧ lid2 false ⟨2026, 1, 31⟩ = some (160000 * loonnoemer) := by decide +kernel

/-- **Of de gebruiker het ontslag op staande voet al als einde van het contract invult, maakt voor niemand iets uit.** Wie betaalt en hoeveel, blijft gelijk, bij elk contract dat nog niet was beëindigd. Zo blijft ook de grens staan van een contract dat op 31 januari afloopt, of op de dag van de opzegging zelf. -/
theorem art7_677_eigenEinde (z : Staandevoetzaak) (a : z.handeling.geval.duur.einde.dienst.andersGeeindigd = none) (b : z.handeling.geval.duur.einde.opgezegdOp = none) (k : ∀ x, z.handeling.geval.duur.keten = some x → x.laatste.dienst.andersGeeindigd = none) : let m : Staandevoetzaak := { z with handeling := z.handeling.metEinde }
    m.betaler = z.betaler ∧ (∀ r, m.vergoedingLid2 r = z.vergoedingLid2 r) ∧ (∀ r, m.vergoedingLid4 r = z.vergoedingLid4 r) ∧ (∀ l, m.geldendeHandeling.vergoeding l = z.geldendeHandeling.vergoeding l) ∧
    (let v (einde : Datum) (ingevuld : Bool) := let d := voorbeeldTijdcontract einde [.werkgever, .werknemer]; (voorbeeldStaandeVoet .werknemer (if ingevuld then { d with andersGeeindigd := some (Datum.nr ⟨2026, 1, 15⟩) } else d) true).vergoedingLid2 none;
      [false, true].map (v ⟨2026, 1, 31⟩) = [some (160000 * loonnoemer), some (160000 * loonnoemer)] ∧ [false, true].map (v ⟨2026, 1, 15⟩) = [some 0, some 0] ∧ [false, true].map (v ⟨2026, 12, 31⟩) = [some (470000 * loonnoemer), some (470000 * loonnoemer)]) := by
  intro m
  have e : m.handeling.ervoor = z.handeling.ervoor := (Opzeghandeling.metEinde_gelijk z.handeling a b k).1
  have g : m.alGeeindigd = z.alGeeindigd := by simp only [Staandevoetzaak.alGeeindigd, e]; rfl
  have s : m.volgens675 = z.volgens675 := by simp only [Staandevoetzaak.volgens675, e]; rfl
  have h : m.geldendeHandeling = z.geldendeHandeling := by simp only [Staandevoetzaak.geldendeHandeling, g, s, e]; rfl
  have d : m.dienst = z.dienst := by simp only [Staandevoetzaak.dienst, h]
  have i : m.inStrijd = z.inStrijd := by simp only [Staandevoetzaak.inStrijd, h, d]; rfl
  have c : m.doorSchuld = z.doorSchuld := by simp only [Staandevoetzaak.doorSchuld, g]; rfl
  have t (x : Option Dag) : m.loonTot x = z.loonTot x := by simp only [Staandevoetzaak.loonTot, d]; rfl
  have o : m.onderdeelA = z.onderdeelA := by simp only [Staandevoetzaak.onderdeelA, d]
  have n : m.contracteinde = z.contracteinde := by simp only [Staandevoetzaak.contracteinde, d]; rfl
  refine ⟨by simp only [Staandevoetzaak.betaler, c, i]; rfl, fun r => ?_, fun r => ?_, fun l => by rw [h], by decide +kernel⟩
  · simp only [Staandevoetzaak.vergoedingLid2, Staandevoetzaak.volgensLid3, Staandevoetzaak.bodemLid5, c, t, o, n, h]; rfl
  · simp only [Staandevoetzaak.vergoedingLid4, Staandevoetzaak.vernietigbaar, i, t, n]; rfl

/-- **Eindigt het contract volgens afspraak door de dood van de werkgever, dan is er na een opzegging op of na die dag geen vergoeding volgens art. 7:672 lid 11 of 7:677 lid 4, en zonder de rechter ook niet volgens lid 2.** Na die dag valt er niets meer op te zeggen en kan ook de rechter niets toekennen.
Op de sterfdag zelf kan dat nog wel: zie `art7_675_geenVergoeding_dagen`. -/
theorem art7_675_geenVergoeding (z : Staandevoetzaak) (d : Dag) (h : z.doodseinde = some d) : z.inStrijd = false ∧ z.geldendeHandeling.teVroegVoor = none ∧ (∀ b, z.vergoedingLid4 b = some 0) ∧ z.vergoedingLid2 none = some 0 ∧ (d < z.handeling.geval.op → z.betaler = none ∧ ∀ b, z.vergoedingLid2 b = some 0) := by
  have t : d ≤ z.handeling.tegen := by
    have k := h
    simp only [Staandevoetzaak.doodseinde, Option.map_eq_some_iff, Option.filter_eq_some_iff, Bool.and_eq_true, decide_eq_true_eq] at k
    obtain ⟨s, ⟨_, _, k⟩, rfl⟩ := k; exact k
  obtain ⟨d', h', le⟩ : ∃ d', z.alGeeindigd = some d' ∧ d' ≤ d := by
    simp only [Staandevoetzaak.alGeeindigd, h]
    cases (z.handeling.ervoor.duurMetAow.geval z.handeling.geval.op).geeindigdVoor (max z.handeling.geval.op z.handeling.tegen) with
    | none => exact ⟨d, rfl, Nat.le_refl d⟩
    | some x => exact ⟨min d x, rfl, Nat.min_le_left ..⟩
  obtain ⟨a, b, c, e, f⟩ := art7_677_alGeeindigd z d' h' (Nat.le_trans le t)
  exact ⟨a, b, c, e, fun k => f (Nat.lt_of_le_of_lt le k)⟩

/-- **Stierf de werkgever op 10 of op 15 januari en eindigde het contract daardoor, dan betaalt wie op 15 januari opzegt niets.** Loopt het contract door, dan is er na een opzegging per direct wel een vergoeding. Stierf hij pas op 16 januari, dan telt het hele contract.
Gaf de werkgever door zijn schuld een dringende reden en zegt de werknemer op de sterfdag op, dan kan de rechter wel een bedrag toekennen (art. 7:677 lid 5 onder b); een dag later niet. -/
theorem art7_675_geenVergoeding_dagen (p : Arbeidspartij) : let z (dag : Nat) (eindigt reden : Bool) : Staandevoetzaak :=
      { voorbeeldStaandeVoet p (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) reden with naDood := some { overlijden := { overleden := Datum.nr ⟨2026, 1, dag⟩, eindigtVolgensOvereenkomst := eindigt }, door := if p == .werknemer then .werknemer else .erfgenamen, geval := { op := Datum.nr ⟨2026, 1, 15⟩ } } }
    let u (z : Staandevoetzaak) := (z.vergoedingLid4 none, z.geldendeHandeling.vergoeding 310000)
    u (z 10 true false) = (some 0, 0) ∧ u (z 15 true false) = (some 0, 0) ∧ u (z 10 false false) = (some 0, 470000 * loonnoemer) ∧ u (z 16 true false) = (some (3570000 * loonnoemer), 0) ∧
    (z 15 true true).vergoedingLid2 (some 500) = some (if p = .werknemer then 500 else 0) ∧ (z 14 true true).vergoedingLid2 (some 500) = some 0 := by cases p <;> decide +kernel

/-! ## Nietige bedingen (art. 7:677 lid 7, 7:678 lid 3 en 7:679 lid 3) -/

/-- Een beding over ontslag op staande voet. -/
@[artikel "7:677" 7, artikel "7:678" 3, artikel "7:679" 3]
inductive Staandevoetbeding where
  /-- Het sluit de bevoegdheid van lid 1 van deze partij uit of beperkt haar, bijvoorbeeld tot een paar redenen. -/
  | beperktOpzeggen (van : Arbeidspartij)
  /-- Het beperkt of sluit uit dat de werknemer de rechter om vernietiging vraagt (lid 4, laatste zin). -/
  | beperktVernietigen
  /-- Het laat aan deze partij "de beslissing … over … of er een dringende reden … aanwezig is". -/
  | beslist (wie : Arbeidspartij)
  /-- Het regelt iets anders. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:677 lid 7, 7:678 lid 3 en 7:679 lid 3: hoe dwingend de wet hier is. -/
@[artikel "7:677" 7, artikel "7:678" 3, artikel "7:679" 3]
def Staandevoetbeding.dwang : Staandevoetbeding → Arbeidsdwang
  | .ander => .regelend
  | _ => .dwingend (some .nietig)

/-- **De werkgever kan zich niet zelf tot rechter over het ontslag maken, en de werknemer ook niet.** Ook afspreken dat op staande voet nooit mag worden opgezegd, is nietig, in een cao net zo goed en ook als het de werknemer goed uitkomt. -/
theorem art7_677_lid7 (b : Staandevoetbeding) (bron : Afspraakbron) (nadeel : Bool) : b.dwang.beding bron nadeel = .nietig ↔ b ≠ .ander := by cases b <;> simp [Staandevoetbeding.dwang, Arbeidsdwang.beding]

/-! ## Een looneis na een vernietigbare opzegging (art. 7:680a) -/

/-- Een vordering tot doorbetaling van loon. -/
@[artikel "7:680a"]
structure Loondoorbetalingseis where
  /-- De opzegging door de werkgever. -/
  opzegging : Opzegtermijngeval
  /-- De vordering is "gegrond … op de vernietigbaarheid van de opzegging". -/
  opVernietigbaarheid : Bool := true
  /-- Het loon per maand, per vorm, in centen. -/
  loon : List (Loonvorm × Nat) := []
  /-- Wat zonder matiging moet worden betaald, in delen van een cent. -/
  toewijsbaar : Nat
  /-- "toewijzing in de gegeven omstandigheden" zou "tot onaanvaardbare gevolgen" leiden (oordeel). -/
  onaanvaardbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:680a: "het in geld vastgestelde loon voor de duur van de opzegtermijn ingevolge artikel 672". -/
@[artikel "7:680a", artikel "7:672" 6]
def Loondoorbetalingseis.loonOpzegtermijn (e : Loondoorbetalingseis) : Nat :=
  let g := { e.opzegging with door := .werkgever }; let m := inGeldVastgesteld e.loon
  m * loonnoemer * g.afspraken.maanden g.wettelijk .werkgever - geldloonOver m (termijnNaAftrek g.op g.termijnTot g.aftrek + 1) g.termijnTot

/-- **Art. 7:680a**: wat na matiging moet worden betaald. Twee grenzen gelden samen: het loon over de opzegtermijn "noch" het loon voor drie maanden mag worden onderschreden. `billijk`: waartoe de rechter wil matigen; `none`: hij matigt niet. -/
@[artikel "7:680a"]
def Loondoorbetalingseis.teBetalen (e : Loondoorbetalingseis) (billijk : Option Nat) : Nat := match billijk with
  | some b => if e.opVernietigbaarheid && e.onaanvaardbaar then gematigdTot e.toewijsbaar (max e.loonOpzegtermijn (3 * (inGeldVastgesteld e.loon * loonnoemer))) b else e.toewijsbaar
  | none => e.toewijsbaar

/-- **Hoe lang een procedure ook duurt, drie maanden loon en het loon over de opzegtermijn houdt de werknemer altijd**, als hem zoveel toekwam. Steunt de eis niet op de vernietigbaarheid, of zijn de gevolgen niet onaanvaardbaar, dan kan de rechter op grond van dit artikel niets matigen. -/
theorem art7_680a_grenzen (e : Loondoorbetalingseis) (b : Nat) (h : 3 * (inGeldVastgesteld e.loon * loonnoemer) ≤ e.toewijsbaar) (k : e.loonOpzegtermijn ≤ e.toewijsbaar) :
    3 * (inGeldVastgesteld e.loon * loonnoemer) ≤ e.teBetalen (some b) ∧ e.loonOpzegtermijn ≤ e.teBetalen (some b) ∧ e.teBetalen (some b) ≤ e.toewijsbaar ∧
    { e with opVernietigbaarheid := false }.teBetalen (some b) = e.toewijsbaar ∧ { e with onaanvaardbaar := false }.teBetalen (some b) = e.toewijsbaar := by
  refine ⟨?_, ?_, ?_, by simp [Loondoorbetalingseis.teBetalen], by simp [Loondoorbetalingseis.teBetalen]⟩ <;> simp only [Loondoorbetalingseis.teBetalen, gematigdTot] <;> split <;> omega

/-- **Na vijftien jaar dienst is de grens vier maanden, na een paar jaar drie, en met een afgesproken termijn van zes maanden zes.** Ging er proceduretijd van de termijn af, dan daalt de grens, maar niet onder drie maanden. Was minder geëist, dan blijft het daarbij. -/
theorem art7_680a_hoogsteGrens : let e (g : Opzegtermijngeval) : Loondoorbetalingseis := { opzegging := g, loon := [(.geld, 310000)], toewijsbaar := 9000000 * loonnoemer }; let g (jaar : Nat) := voorbeeldOpzegging .werkgever ⟨jaar, 1, 1⟩ ⟨2026, 1, 15⟩
    let m (e : Loondoorbetalingseis) := e.teBetalen (some 0)
    m (e (g 2011)) = 1240000 * loonnoemer ∧ m (e (g 2024)) = 930000 * loonnoemer ∧ m (e { g 2024 with afspraken := { werkgever := some { maanden := 6 } } }) = 1860000 * loonnoemer ∧ (e (g 2011)).teBetalen (some (2000000 * loonnoemer)) = 2000000 * loonnoemer ∧ (e (g 2011)).teBetalen none = 9000000 * loonnoemer ∧
    m { e (g 2011) with toewijsbaar := 500 } = 500 ∧ (e (voorbeeldMetToestemming ⟨2026, 8, 23⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩)).loonOpzegtermijn = 1240000 * loonnoemer - 310000 * maanddelen (Datum.nr ⟨2026, 12, 24⟩) (Datum.nr ⟨2027, 1, 2⟩) ∧
    m (e (voorbeeldMetToestemming ⟨2026, 7, 10⟩ ⟨2026, 9, 1⟩ ⟨2026, 9, 2⟩)) = 930000 * loonnoemer := by decide +kernel

end Wetgeving.BurgerlijkWetboek
