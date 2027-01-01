import Wetgeving.Europa.RichtlijnHypothecairKrediet.H04.Reclame
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AanbodEnAanvaarding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Kredietbescherming

/-!
# Burgerlijk Wetboek Boek 7, titel 2B, afdeling 3: consumentenkrediet voor een woning (art. 7:118–7:128c)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De regels over de hypothecaire lening van een consument, uit Richtlijn 2014/17/EU. Bedragen in centen, percentages in honderdsten van een procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater jarenLater)
open RichtlijnConsumentenkrediet (isJkp)

/-! ## Wat eronder valt (art. 7:118 en 7:119) -/

/-- Waar het krediet voor dient of waarmee het is gewaarborgd (art. 7:119 lid 1). -/
@[artikel "7:119" 1]
inductive Woningkredietdoel where
  /-- a: hypotheek, een vergelijkbare zekerheid of een recht, op een registergoed; `voorBewoning`: een zaak die voor bewoning is bestemd. -/
  | zekerheid (voorBewoning : Bool)
  /-- b: eigendom van grond of een bestaand of gepland gebouw krijgen of houden. -/
  | grondOfGebouw
  | anders
  deriving DecidableEq, Repr

/-- Waarom een krediet buiten de afdeling valt (art. 7:119 lid 2). -/
@[artikel "7:119" 2]
inductive Woningkredietuitzondering where
  /-- a: een opeethypotheek: geld in ruil voor een bedrag uit de latere verkoop van de woning (`uitVerkoop`), pas terug te betalen bij overlijden, faillissement, schuldsanering of een andere afgesproken gebeurtenis (`pasBijGebeurtenis`). -/
  | opeethypotheek (uitVerkoop pasBijGebeurtenis : Bool)
  /-- b, e en g: van de werkgever, een schikking of een regeling van algemeen belang, met dezelfde voorwaarden als in art. 7:58 lid 2 onder f, g en j. -/
  | alsArt58 (u : Kredietuitzondering)
  /-- c: geen rente en kosten, behalve die voor de zekerheid. -/
  | kosteloos (andereKosten : Bool)
  /-- d: rood staan dat binnen een maand moet zijn afgelost; de dag van sluiten en de uiterste dag. -/
  | roodStaan (gesloten uiterlijk : Dag)
  /-- f: kosteloos uitstel van een bestaande schuld, als lid 1 onder a niet geldt. -/
  | uitstel (kosteloos : Bool)
  /-- h: een ledenorganisatie van art. 2 lid 5 van Richtlijn 2008/48/EG. -/
  | ledenorganisatie
  deriving DecidableEq, Repr

vereist RichtlijnConsumentenkrediet art "2" lid 5 voor Woningkredietuitzondering omdat "art. 7:119 lid 2 onder h: organisaties voor hun leden"

/-- Een krediet voor een woning. Art. 7:119 lid 1 noemt onder a de zekerheid en onder b het doel; een krediet kan beide hebben, zoals een hypotheek op het pand dat ermee wordt gekocht. -/
@[artikel "7:118" 1, artikel "7:119" 1]
structure Woningkrediet where
  kredietgever : Partij := ⟨false, true⟩
  nemer : Partij := ⟨true, false⟩
  doelen : List Woningkredietdoel := [.zekerheid true]
  uitzonderingen : List Woningkredietuitzondering := []
  deriving DecidableEq, Repr

/-- Valt dit onder art. 7:119 lid 1 onder a of b? Zekerheid alleen op een zaak die voor bewoning is bestemd. -/
@[artikel "7:119" 1]
def Woningkredietdoel.telt : Woningkredietdoel → Bool
  | .zekerheid voorBewoning => voorBewoning
  | .grondOfGebouw => true
  | .anders => false

/-- Art. 7:119 lid 2: geldt de uitzondering voor een krediet met deze doelen? -/
@[artikel "7:119" 2]
def Woningkredietuitzondering.geldt (doelen : List Woningkredietdoel) : Woningkredietuitzondering → Bool
  | .opeethypotheek v g => v && g
  | .alsArt58 u => (match u with | .werkgever .. | .schikking | .algemeenBelang .. => true | _ => false) && u.geldt false
  | .kosteloos andere => !andere
  | .roodStaan g u => decide (u ≤ maandenLater g 1)
  | .uitstel k => k && !doelen.contains (.zekerheid true)
  | .ledenorganisatie => true

/-- Art. 7:118 lid 1 onder a–c en 7:119: geldt de afdeling? -/
@[artikel "7:118" 1, artikel "7:119" 1, artikel "7:119" 2]
def Woningkrediet.geldt (w : Woningkrediet) : Bool :=
  w.kredietgever.inBeroepOfBedrijf && w.nemer.consument && w.doelen.any (·.telt) && !w.uitzonderingen.any (·.geldt w.doelen)

/-- Hoe titel 2A hetzelfde krediet ziet: als een uitzondering van art. 7:58 lid 2 onder a of b. -/
@[artikel "7:58" 2, artikel "7:119" 1]
def Woningkredietdoel.uitTitel2A : Woningkredietdoel → List Kredietuitzondering
  | .zekerheid _ => [.registergoedAlsZekerheid]
  | .grondOfGebouw => [.grondOfGebouw]
  | .anders => []

/-- **Een hypotheek valt onder deze afdeling of nergens onder, maar nooit ook onder titel 2A.** -/
theorem art7_119_nooitBeide (w : Woningkrediet) (g : Dag) (v : Kredietvorm) (h : w.geldt = true) : ({ kredietgever := w.kredietgever, nemer := w.nemer, gesloten := g, vorm := v, uitzonderingen := w.doelen.flatMap (·.uitTitel2A) } : Krediet).regime = .geen := by
  simp only [Woningkrediet.geldt, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨_, doel, hd, ht⟩, _⟩ := h
  have hu : ∀ b, (w.doelen.flatMap (·.uitTitel2A)).any (·.geldt b) = true := by
    intro b
    cases doel with
    | anders => simp [Woningkredietdoel.telt] at ht
    | zekerheid z => exact List.any_eq_true.2 ⟨.registergoedAlsZekerheid, List.mem_flatMap.2 ⟨_, hd, by simp [Woningkredietdoel.uitTitel2A]⟩, rfl⟩
    | grondOfGebouw => exact List.any_eq_true.2 ⟨.grondOfGebouw, List.mem_flatMap.2 ⟨_, hd, by simp [Woningkredietdoel.uitTitel2A]⟩, rfl⟩
  simp only [Krediet.regime, hu, Bool.or_true, ite_true]

/-- **Wie privé leent met een boot of winkelpand als onderpand, en niet om grond of een gebouw te kopen of te houden, valt tussen wal en schip**: titel 2A sluit elke hypotheek uit, deze afdeling neemt onder a alleen woningen op. Koopt hij met de lening het winkelpand zelf, dan geldt de afdeling wel (onder b). Voor de opeethypotheek geldt geen van beide. -/
theorem art7_119_tussenWalEnSchip (g : Dag) : ({ doelen := [.zekerheid false] } : Woningkrediet).geldt = false ∧ ({ gesloten := g, uitzonderingen := (Woningkredietdoel.zekerheid false).uitTitel2A } : Krediet).regime = .geen ∧
    ({ uitzonderingen := [.opeethypotheek true true] } : Woningkrediet).geldt = false ∧ ({} : Woningkrediet).geldt = true ∧ ({ doelen := [.grondOfGebouw] } : Woningkrediet).geldt = true ∧ ({ doelen := [.anders] } : Woningkrediet).geldt = false ∧
    ({ nemer := ⟨true, true⟩ } : Woningkrediet).geldt = false ∧ ({ kredietgever := ⟨true, false⟩ } : Woningkrediet).geldt = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een particulier die een winkelpand koopt met een hypotheek op dat pand, is beschermd**: onder b telt waarvoor hij leent, niet wat het onderpand is. Kosteloos uitstel haalt zo'n krediet uit de afdeling, tenzij er ook een woning als onderpand is (lid 2 onder f). -/
theorem art7_119_winkelpandKopen : let w : Woningkrediet := { doelen := [.zekerheid false, .grondOfGebouw] }
    w.geldt = true ∧ { w with doelen := [.zekerheid false] }.geldt = false ∧ { w with uitzonderingen := [.uitstel true] }.geldt = false ∧ { w with doelen := [.zekerheid true, .grondOfGebouw], uitzonderingen := [.uitstel true] }.geldt = true ∧ { w with doelen := [] }.geldt = false := by decide

/-- **Uitstel van betaling zonder kosten haalt een hypotheek niet uit de afdeling, een krediet voor bouwgrond wel.** De andere uitzonderingen gelden alleen als aan al hun eisen is voldaan. -/
theorem art7_119_uitzonderingen : let w (d : Woningkredietdoel) (u : Woningkredietuitzondering) : Bool := ({ doelen := [d], uitzonderingen := [u] } : Woningkrediet).geldt; let h : Woningkredietdoel := .zekerheid true
    w h (.uitstel true) = true ∧ w .grondOfGebouw (.uitstel true) = false ∧ w .grondOfGebouw (.uitstel false) = true ∧ w h (.opeethypotheek true false) = true ∧ w h (.opeethypotheek false true) = true ∧ w h (.kosteloos false) = false ∧ w h (.kosteloos true) = true ∧ w h .ledenorganisatie = false ∧
    w h (.alsArt58 (.werkgever true true false)) = false ∧ w h (.alsArt58 (.werkgever true true true)) = true ∧ w h (.alsArt58 .schikking) = false ∧ w h (.alsArt58 (.algemeenBelang true true)) = false ∧ w h (.alsArt58 (.goedInBewaring true)) = true ∧
    w h (.roodStaan (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 4, 2⟩)) = false ∧ w h (.roodStaan (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 4, 3⟩)) = true := by decide +kernel

/-- Een kostenpost bij woningkrediet (art. 7:118 lid 1 onder i, lid 2 en 3). -/
@[artikel "7:118" 1, artikel "7:118" 2, artikel "7:118" 3]
inductive Woningkredietkosten where
  /-- Rente en vergoedingen. `bekend`: bekend aan de kredietgever. -/ | vergoeding (bekend : Bool)
  /-- Lid 2: de taxatie; `nodig`: nodig om het krediet te krijgen. -/ | taxatie (nodig : Bool)
  /-- Lid 2: kosten om de overdracht in te schrijven. -/ | registratieOverdracht
  | notaris
  /-- Lid 2: kosten omdat de consument niet nakomt. -/ | nietNakoming
  /-- Lid 3: een rekening met betaalmiddel; `verplicht`: nodig voor het krediet op de geadverteerde voorwaarden. -/ | rekening (verplicht : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:118 lid 1 onder i en k, lid 2 en 3: telt de post mee in de totale kosten? De rekening alleen voor het jaarlijks kostenpercentage. -/
@[artikel "7:118" 1, artikel "7:118" 2, artikel "7:118" 3]
def Woningkredietkosten.teltMee (voorPercentage : Bool) : Woningkredietkosten → Bool
  | .vergoeding b => b
  | .taxatie nodig => nodig
  | .registratieOverdracht | .notaris | .nietNakoming => false
  | .rekening verplicht => voorPercentage && verplicht

/-- Art. 7:118 lid 1 onder i: de totale kosten. -/
@[artikel "7:118" 1]
def totaleWoningkredietkosten (posten : List (Woningkredietkosten × Nat)) (voorPercentage : Bool := false) : Nat := ((posten.filter fun p => p.1.teltMee voorPercentage).map (·.2)).sum

/-- Art. 7:118 lid 1 onder j en k en 7:124 lid 1: het te betalen bedrag, en of `x` het jaarlijks kostenpercentage is van een krediet dat na `jaren` ineens wordt terugbetaald. De formule van bijlage I bij de richtlijn is gelijk aan die van Richtlijn 2008/48/EG. -/
@[artikel "7:118" 1, artikel "7:124" 1]
def woningkredietJkp (kredietbedrag jaren : Nat) (posten : List (Woningkredietkosten × Nat)) (x : Nat) : Bool := isJkp [(0, kredietbedrag)] [(jaren, kredietbedrag + totaleWoningkredietkosten posten true)] x

vereist RichtlijnHypothecairKrediet art "17" voor woningkredietJkp omdat "art. 7:124 lid 1: de berekening van het jaarlijks kostenpercentage"

/-- **De verplichte taxatie telt mee, de notaris niet.** Op een krediet van € 100.000 voor een jaar met € 4.000 rente en € 500 taxatie is het percentage 4,5. -/
theorem art7_118_taxatie (b : Bool) : let posten : List (Woningkredietkosten × Nat) := [(.vergoeding true, 400000), (.taxatie true, 50000), (.notaris, 90000), (.registratieOverdracht, 10000), (.nietNakoming, 5000)]
    totaleWoningkredietkosten posten = 450000 ∧ woningkredietJkp 10000000 1 posten 450 = true ∧ woningkredietJkp 10000000 1 posten 400 = false ∧ totaleWoningkredietkosten [(.taxatie false, 50000)] b = 0 ∧ totaleWoningkredietkosten [(.vergoeding false, 50000)] b = 0 ∧
    totaleWoningkredietkosten [(.rekening true, 1000)] = 0 ∧ totaleWoningkredietkosten [(.rekening true, 1000)] true = 1000 ∧ totaleWoningkredietkosten [(.rekening false, 1000)] true = 0 := by cases b <;> decide +kernel

/-- Een verplichte rekening telt wel in het kostenpercentage: met € 500 rekeningkosten naast € 4.000 rente is het op € 100.000 geen 4 maar 4,5%. -/
theorem art7_118_rekening : let posten : List (Woningkredietkosten × Nat) := [(.vergoeding true, 400000), (.rekening true, 50000)]
    woningkredietJkp 10000000 1 posten 450 = true ∧ woningkredietJkp 10000000 1 posten 400 = false := by decide +kernel

/-! ## Reclame en samen verkopen (art. 7:120 en 7:121) -/

/-- Reclame voor woningkrediet (art. 7:120). -/
@[artikel "7:120" 1, artikel "7:120" 2, artikel "7:120" 3, artikel "7:120" 4]
structure Hypotheekreclame where
  /-- Lid 1: eerlijk, duidelijk en niet misleidend, zonder valse verwachtingen (oordeel). -/
  eerlijk : Bool := true
  /-- Lid 2 en 3: de standaardinformatie van de richtlijn. -/
  informatie : RichtlijnHypothecairKrediet.Woningreclame
  /-- Lid 4: een beknopte waarschuwing voor de risico's, zoals "geld lenen kost geld". -/
  waarschuwing : Bool := true
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "4:20" voor Hypotheekreclame omdat "art. 7:120 lid 3: nadere criteria voor een representatief voorbeeld"

/-- Art. 7:120 lid 1–4: voldoet de reclame? Voorbeeld en waarschuwing zijn alleen nodig als er standaardinformatie in moet. -/
@[artikel "7:120" 1, artikel "7:120" 2, artikel "7:120" 3, artikel "7:120" 4]
def Hypotheekreclame.voldoet (r : Hypotheekreclame) : Bool :=
  r.eerlijk && r.informatie.volledig && (!r.informatie.noemtCijfers || (r.informatie.leesbaarOfHoorbaar && r.informatie.representatiefVoorbeeld && r.waarschuwing))

/-- **Een radiospotje met alleen "hypotheek voor 3%" is een oneerlijke handelspraktijk** (art. 7:120 lid 5 en 6:193b), en wie daardoor tekende, kan vernietigen. Een spotje zonder cijfers mag kort zijn, zolang het eerlijk is. -/
theorem art7_120_radiospot : let alles : RichtlijnHypothecairKrediet.Woningreclame := { vermeldt := [.identiteit, .zekerheid, .debetrente, .kredietbedrag, .jaarlijksKostenpercentage, .duur, .termijnbedrag, .totaal, .aantalTermijnen] }; let kort : RichtlijnHypothecairKrediet.Woningreclame := { noemtCijfers := false, vermeldt := [] }; let bank : Partij := ⟨false, true⟩
    ({ informatie := alles } : Hypotheekreclame).voldoet = true ∧ ({ informatie := { alles with vermeldt := [.debetrente] } } : Hypotheekreclame).voldoet = false ∧ ({ informatie := kort, waarschuwing := false } : Hypotheekreclame).voldoet = true ∧ ({ informatie := kort, eerlijk := false } : Hypotheekreclame).voldoet = false ∧
    ({ informatie := alles, waarschuwing := false } : Hypotheekreclame).voldoet = false ∧ ({ informatie := { alles with representatiefVoorbeeld := false } } : Hypotheekreclame).voldoet = false ∧ ({ informatie := { alles with leesbaarOfHoorbaar := false } } : Hypotheekreclame).voldoet = false ∧
    (kredietpraktijk bank (!({ informatie := { alles with vermeldt := [.debetrente] } } : Hypotheekreclame).voldoet)).overeenkomst true = .vernietigbaar ∧ (kredietpraktijk bank (!({ informatie := alles } : Hypotheekreclame).voldoet)).onrechtmatig = false := by decide

/-- Wat de kredietgever naast het krediet wil verkopen of verlangen (art. 7:118 lid 1 onder p en q en 7:121). -/
@[artikel "7:118" 1, artikel "7:121" 1, artikel "7:121" 2, artikel "7:121" 3]
inductive Kredietpakket where
  /-- p en q: een pakket met een ander product; `ookLos`: het krediet is ook afzonderlijk te krijgen, eventueel tegen andere voorwaarden. -/
  | pakket (ookLos : Bool)
  /-- Lid 2 onder a: een beleggings- of particulier pensioenproduct als zekerheid of om af te lossen. -/
  | spaarOfPensioenproduct (alsZekerheidOfAflossing : Bool)
  /-- Lid 2 onder b: een afzonderlijk krediet bij krediet op basis van gedeelde vermogens. -/
  | gedeeldVermogen
  /-- Lid 3: een verzekering bij het krediet; `gelijkwaardigeVanAnderAanvaard`: hij aanvaardt een even goede polis van een ander. -/
  | verzekering (gelijkwaardigeVanAnderAanvaard : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:121: mag het? Gebundelde verkoop wel, koppelverkoop niet. -/
@[artikel "7:121" 1, artikel "7:121" 2, artikel "7:121" 3]
def Kredietpakket.mag : Kredietpakket → Bool
  | .pakket ookLos => ookLos
  | .spaarOfPensioenproduct doel => doel
  | .gedeeldVermogen => true
  | .verzekering aanvaard => aanvaard

/-- **Korting als je ook je betaalrekening bij de bank neemt, mag; "alleen hypotheek met betaalrekening" niet.** Een opstalverzekering mag de bank eisen, maar niet bij wie. -/
theorem art7_121_korting : [Kredietpakket.pakket true, .pakket false, .verzekering true, .verzekering false, .spaarOfPensioenproduct true, .spaarOfPensioenproduct false, .gedeeldVermogen].map (·.mag) = [true, false, true, false, true, false, true] := by decide

/-! ## Informatie en bindend aanbod (art. 7:122) -/

/-- De informatie die op de consument is toegesneden (art. 7:122 lid 1, 2 en 4). -/
@[artikel "7:122" 1, artikel "7:122" 2, artikel "7:122" 4]
structure Woningkredietinformatie where
  /-- Lid 1: onverwijld nadat hij over zijn behoeften en financiën vertelde. -/
  onverwijld : Bool := true
  /-- Lid 1: ruimschoots voordat hij is gebonden (oordeel). -/
  ruimschootsVooraf : Bool := true
  duurzameDrager : Bool := true
  /-- Lid 2: volgens het model van bijlage K bij het besluit (het Europese ESIS-formulier). -/
  volgensModel : Bool := true
  /-- Lid 4: aanvullende informatie, en of die in een apart document staat. -/
  aanvullendApart : Option Bool := none
  deriving DecidableEq, Repr

vereist BesluitGedragstoezichtFinancieleOndernemingen art "112d" lid 1 voor Woningkredietinformatie omdat "art. 7:122 lid 2: het model van bijlage K"

/-- Art. 7:122 lid 1, 2 en 4: voldoet de informatie? -/
@[artikel "7:122" 1, artikel "7:122" 2, artikel "7:122" 4]
def Woningkredietinformatie.voldoet (i : Woningkredietinformatie) : Bool := i.onverwijld && i.ruimschootsVooraf && i.duurzameDrager && i.volgensModel && i.aanvullendApart.getD true

/-- Een bindend aanbod van de kredietgever (art. 7:122 lid 3 en 5). -/
@[artikel "7:122" 3, artikel "7:122" 5]
structure Woningkredietaanbod where
  gedaan : Dag
  duurzameDrager : Bool := true
  /-- Lid 3: het model zit erbij; of de consument kreeg het al (`modelEerder`) en het aanbod wijkt er niet van af. -/
  metModel : Bool := true
  modelEerder : Bool := false
  wijktAf : Bool := false
  /-- Lid 5: een exemplaar van de voorgenomen overeenkomst. -/
  exemplaar : Bool := true
  /-- Lid 5: er staat bij dat het aanbod veertien dagen bindend blijft. -/
  termijnMeegedeeld : Bool := true
  /-- De kredietgever houdt zijn aanbod langer gestand dan veertien dagen, tot en met deze dag. -/
  langerTot : Option Dag := none
  deriving DecidableEq, Repr

namespace Woningkredietaanbod

/-- Art. 7:122 lid 3 en 5: voldoet het aanbod aan de eisen? De informatie vooraf (lid 1, 2 en 4) staat apart, in `Woningkredietinformatie`: volgens lid 5 hangt de totstandkoming alleen van het aanbod af. -/
@[artikel "7:122" 3, artikel "7:122" 5]
def volledig (a : Woningkredietaanbod) : Bool := a.duurzameDrager && (a.metModel || (a.modelEerder && !a.wijktAf)) && a.exemplaar && a.termijnMeegedeeld

/-- Art. 7:122 lid 5: de laatste dag waarop het aanbod de kredietgever bindt: ten minste veertien dagen na het aanbod. Biedt hij zelf een langere termijn, dan geldt die; een kortere niet. Leeskeuze: als termijn die een wet stelt, volgen de veertien dagen de Algemene termijnenwet. -/
@[artikel "7:122" 5]
def bindendTot (a : Woningkredietaanbod) : Option Dag := (AlgemeneTermijnenwet.einddag a.gedaan (.dagen 14)).map fun d => max d (a.langerTot.getD d)

/-- Art. 7:122 lid 5: komt de overeenkomst tot stand als de consument op dag `d` aanvaardt?
Leeskeuze: de meegedeelde veertien dagen zijn ook de termijn om te aanvaarden, dus daarna vervalt het aanbod, tenzij de kredietgever het langer openhoudt (`langerTot`). Andere lezing: het lid zegt alleen hoelang het aanbod "voor de kredietgever bindend blijft"; daarna kan hij het herroepen, maar zolang hij dat niet doet, kan de consument nog binnen een redelijke tijd aanvaarden (art. 6:221 lid 1). -/
@[artikel "7:122" 5]
def totStand (a : Woningkredietaanbod) (d : Dag) : Bool := a.volledig && decide (a.gedaan ≤ d) && a.bindendTot.any (d ≤ ·)

end Woningkredietaanbod

/-- **De bank zit veertien dagen aan haar offerte vast, de klant niet.** Aanbod op maandag 2 maart 2026: aanvaarden kan tot en met 16 maart, en de bank kan het in die tijd niet intrekken (art. 6:219). Zonder exemplaar van het contract komt er geen lening. Een bedenktijd na het tekenen, zoals bij art. 7:66, is er niet. -/
theorem art7_122_offerte : let a : Woningkredietaanbod := { gedaan := Datum.nr ⟨2026, 3, 2⟩ }; let d := Datum.nr ⟨2026, 3, 16⟩
    a.bindendTot = some d ∧ a.totStand d = true ∧ a.totStand (d + 1) = false ∧ a.totStand (Datum.nr ⟨2026, 3, 1⟩) = false ∧ { a with exemplaar := false }.totStand d = false ∧ { a with termijnMeegedeeld := false }.totStand d = false ∧ { a with duurzameDrager := false }.totStand d = false ∧ { a with metModel := false }.totStand d = false ∧
    { a with metModel := false, modelEerder := true }.totStand d = true ∧ { a with metModel := false, modelEerder := true, wijktAf := true }.totStand d = false ∧ art6_219_magHerroepen (art6_219_onherroepelijk (a.bindendTot.any (d ≤ ·)) false false) false false false false = false ∧
    ({ aanvullendApart := some false } : Woningkredietinformatie).voldoet = false ∧ ({} : Woningkredietinformatie).voldoet = true ∧ [({ onverwijld := false } : Woningkredietinformatie), { ruimschootsVooraf := false }, { duurzameDrager := false }, { volgensModel := false }].any (·.voldoet) = false := by decide +kernel

/-- **Houdt de bank haar offerte drie weken open, dan kan de klant ook op dag 17 nog tekenen.** Zegt de offerte maar een week te gelden, dan ontbreekt de mededeling van veertien dagen en komt er geen overeenkomst, ook niet binnen die week. Deelde de bank de veertien dagen wel mee, dan maakt een vroegere einddag die niet korter. -/
theorem art7_122_lid5_langer : let a : Woningkredietaanbod := { gedaan := Datum.nr ⟨2026, 3, 2⟩, langerTot := some (Datum.nr ⟨2026, 3, 23⟩) }
    a.totStand (Datum.nr ⟨2026, 3, 19⟩) = true ∧ a.totStand (Datum.nr ⟨2026, 3, 23⟩) = true ∧ a.totStand (Datum.nr ⟨2026, 3, 24⟩) = false ∧ { a with langerTot := none }.totStand (Datum.nr ⟨2026, 3, 19⟩) = false ∧ { a with langerTot := some (Datum.nr ⟨2026, 3, 9⟩) }.totStand (Datum.nr ⟨2026, 3, 16⟩) = true ∧
    [Datum.mk 2026 3 2, ⟨2026, 3, 9⟩, ⟨2026, 3, 16⟩].any (fun d => { a with langerTot := some (Datum.nr ⟨2026, 3, 9⟩), termijnMeegedeeld := false }.totStand d.nr) = false := by decide +kernel

/-- De consument kan het aanbod nog dezelfde dag aannemen. -/
theorem art7_122_zelfdeDag : let d := Datum.nr ⟨2026, 3, 2⟩; ({ gedaan := d } : Woningkredietaanbod).totStand d = true := by decide +kernel

/-- Art. 7:122 lid 6: welke rente geldt, als zij afhangt van de verkoop van onderliggende schuldbewijzen: dan kan zij van het aanbod afwijken. -/
@[artikel "7:122" 6]
def art7_122_lid6_rente (aangeboden : Nat) (volgensSchuldbewijzen : Option Nat) : Nat := volgensSchuldbewijzen.getD aangeboden

/-- Een gewone bank kan de rente van haar offerte niet meer verhogen. -/
theorem art7_122_lid6_gewoon (r s : Nat) : art7_122_lid6_rente r none = r ∧ art7_122_lid6_rente r (some s) = s := ⟨rfl, rfl⟩

/-! ## Bemiddelaars en kostenpercentage (art. 7:118 lid 1 onder e–g, 7:123 en 7:124) -/

/-- Art. 7:118 lid 1 onder e: is hij kredietbemiddelaar? Dezelfde eisen als in art. 7:57 lid 1 onder f, maar een notaris is het niet. -/
@[artikel "7:118" 1]
def Kredietbemiddeling.bijWoningkrediet (b : Kredietbemiddeling) (alsNotaris : Bool) : Bool := b.isBemiddelaar && !alsNotaris

/-- Art. 7:118 lid 1 onder f en g: voor hoeveel kredietgevers of groepen treedt de bemiddelaar op? Kredietgevers die in één geconsolideerde jaarrekening horen, zijn samen één groep. `groepVanElk`: per kredietgever de groep waar hij bij hoort, of zijn eigen naam. -/
@[artikel "7:118" 1]
def aantalKredietgroepen (groepVanElk : List String) : Nat := groepVanElk.eraseDups.length

/-- Voor wie een bemiddelaar optreedt (art. 7:118 lid 1 onder f). -/
@[artikel "7:118" 1]
inductive Kredietverbondenheid where
  /-- In naam en onder onvoorwaardelijke verantwoordelijkheid van een of meer kredietgevers of groepen (`aantalKredietgroepen`); `meerderheidMarkt`: samen de meerderheid van de markt. -/
  | gebonden (aantal : Nat) (meerderheidMarkt : Bool)
  | onafhankelijk
  deriving DecidableEq, Repr

/-- Art. 7:118 lid 1 onder f: is hij een verbonden kredietbemiddelaar? -/
@[artikel "7:118" 1]
def Kredietverbondenheid.verbonden : Kredietverbondenheid → Bool
  | .gebonden n meerderheid => decide (n = 1) || (decide (1 < n) && !meerderheid)
  | .onafhankelijk => false

/-- **De tussenpersoon van één bank is verbonden, een adviseur die de hele markt vergelijkt niet.** De notaris die de akte maakt, bemiddelt niet. -/
theorem art7_118_verbonden (m : Bool) : (Kredietverbondenheid.gebonden 1 m).verbonden = true ∧ (Kredietverbondenheid.gebonden 5 false).verbonden = true ∧ (Kredietverbondenheid.gebonden 2 false).verbonden = true ∧ (Kredietverbondenheid.gebonden 5 true).verbonden = false ∧ (Kredietverbondenheid.gebonden 0 false).verbonden = false ∧ Kredietverbondenheid.onafhankelijk.verbonden = false ∧
    ({ helptVoorbereiden := true } : Kredietbemiddeling).bijWoningkrediet false = true ∧ ({ helptVoorbereiden := true } : Kredietbemiddeling).bijWoningkrediet true = false := by cases m <;> decide

/-- **Wie voor drie labels van hetzelfde concern werkt, werkt voor één groep en is dus verbonden**, ook als dat concern de meerderheid van de markt heeft. Bij drie zelfstandige banken met samen de meerderheid niet. -/
theorem art7_118_groep : (Kredietverbondenheid.gebonden (aantalKredietgroepen ["Concern", "Concern", "Concern"]) true).verbonden = true ∧ (Kredietverbondenheid.gebonden (aantalKredietgroepen ["A", "B", "C"]) true).verbonden = false ∧
    (Kredietverbondenheid.gebonden (aantalKredietgroepen ["A", "B", "A"]) false).verbonden = true ∧ aantalKredietgroepen ["A", "B", "A"] = 2 := by decide

/-- Wat een bemiddelaar bij woningkrediet vooraf vertelt (art. 7:123). -/
@[artikel "7:123" 1, artikel "7:123" 2]
structure Hypotheekbemiddelaar where
  ruimschootsVooraf : Bool := true
  duurzameDrager : Bool := true
  /-- a: identiteit en adres; b: het register; c: verbonden of voor welke kredietgevers; d: of hij adviseert; e: zijn vergoeding of hoe die wordt berekend; f: klachtprocedures. -/
  vermeldt : List Char := ['a', 'b', 'c', 'd', 'e', 'f']
  /-- e: de consument is een vergoeding verschuldigd. -/
  vergoeding : Nat
  /-- Lid 2: hij deelde haar aan de kredietgever mee. -/
  aanKredietgeverGemeld : Bool := true
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "1:107" voor Hypotheekbemiddelaar omdat "art. 7:123 lid 1 onder b: het register van de toezichthouder"

/-- Art. 7:123 lid 1 en 3: wat de consument hem betaalt: niets als hij een plicht niet nakwam. -/
@[artikel "7:123" 1, artikel "7:123" 2, artikel "7:123" 3]
def Hypotheekbemiddelaar.verschuldigd (h : Hypotheekbemiddelaar) : Nat := if h.ruimschootsVooraf && h.duurzameDrager && ['a', 'b', 'c', 'd', 'e', 'f'].all h.vermeldt.contains && h.aanKredietgeverGemeld then h.vergoeding else 0

/-- **Een hypotheekadviseur die niet vertelt dat hij maar voor één bank werkt, krijgt geen cent.** Net als bij gewoon krediet (art. 7:72 lid 4). -/
theorem art7_123_eenBank (v : Nat) : ({ vergoeding := v } : Hypotheekbemiddelaar).verschuldigd = v ∧ ['a', 'b', 'c', 'd', 'e', 'f'].all (fun c => ({ vergoeding := 100, vermeldt := ['a', 'b', 'c', 'd', 'e', 'f'].erase c } : Hypotheekbemiddelaar).verschuldigd == 0) = true ∧
    ({ vergoeding := v, ruimschootsVooraf := false } : Hypotheekbemiddelaar).verschuldigd = 0 ∧ ({ vergoeding := v, duurzameDrager := false } : Hypotheekbemiddelaar).verschuldigd = 0 ∧ ({ vergoeding := v, aanKredietgeverGemeld := false } : Hypotheekbemiddelaar).verschuldigd = 0 ∧
    ({ afgesprokenOp := some 1, aanKredietgeverGemeld := false } : Bemiddelaarsplichten).verschuldigd 2 v = 0 := ⟨rfl, by decide, rfl, rfl, rfl, rfl⟩

/-- De rente van een woningkrediet, voor de informatie over het kostenpercentage (art. 7:124 lid 2 en 3). -/
@[artikel "7:124" 2, artikel "7:124" 3]
structure Woningrente where
  gesloten : Dag
  /-- Lid 2: de debetrente kan worden gewijzigd. -/
  kanWijzigen : Bool := true
  /-- Lid 2: er is een bovengrens. -/
  begrensd : Bool := false
  /-- Lid 3: de dag tot wanneer de rente in de eerste periode vaststaat. Die dag zelf telt niet meer mee: het is de eerste dag waarop de rente anders kan zijn. -/
  eersteVastTot : Option Dag := none
  /-- Lid 3: "aan het eind van deze periode wordt onderhandeld" om een nieuwe vaste rente "voor een verdere materiële periode" af te spreken, en de rente wordt dus niet vanzelf variabel. Een vaste rente voor bijvoorbeeld één maand telt niet mee; hoe lang wel genoeg is, zegt de wet niet, dus dat is invoer. -/
  daarnaNieuweVaste : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:124 lid 3: staat de rente eerst ten minste vijf jaar vast, en wordt daarna over een nieuwe vaste rente voor een materiële periode onderhandeld? Alleen als beide zo zijn, geldt lid 2 niet. De vijf jaar beginnen op de dag van sluiten en moeten helemaal om zijn (`termijnEinde`, geteld vanaf de dag ervoor). -/
@[artikel "7:124" 3]
def Woningrente.vijfJaarVast (r : Woningrente) : Bool := r.daarnaNieuweVaste && r.eersteVastTot.any (termijnEinde (r.gesloten - 1) 5 < ·)

/-- Het tweede kostenpercentage dat de consument krijgt (art. 7:124 lid 2 en 3). -/
@[artikel "7:124" 2, artikel "7:124" 3]
inductive BijkomendPercentage where
  /-- Lid 2: met een toelichting van de risico's van een flinke renteverhoging. -/
  | metToelichting
  /-- Lid 3, tweede zin: illustratief, in het model van art. 7:122 lid 2. -/
  | illustratief
  deriving DecidableEq, Repr

/-- Art. 7:124 lid 2 en 3: welk tweede kostenpercentage moet erbij? Kan de rente wijzigen, dan dat van lid 2. Staat zij eerst ten minste vijf jaar vast en volgt dan overleg over een nieuwe vaste rente (`vijfJaarVast`), dan geldt lid 2 niet, maar voorziet het model "hiervoor in een bijkomend, illustratief jaarlijks kostenpercentage". `none`: geen. -/
@[artikel "7:124" 2, artikel "7:124" 3]
def Woningrente.bijkomendPercentage (r : Woningrente) : Option BijkomendPercentage := if r.vijfJaarVast then some .illustratief else if r.kanWijzigen then some .metToelichting else none

/-- Art. 7:124 lid 2: moet er ook een waarschuwing bij dat de kosten kunnen wijzigen? -/
@[artikel "7:124" 2]
def Woningrente.waarschuwing (r : Woningrente) : Bool := r.bijkomendPercentage == some .metToelichting && !r.begrensd

/-- **Bij een variabele rente moet de bank voorrekenen en toelichten wat een flinke stijging kost; staat de rente eerst vijf jaar vast en wordt daarna over een nieuwe vaste rente onderhandeld, dan is een illustratief percentage genoeg**, zonder toelichting en zonder waarschuwing. Volgt de rente na die vijf jaar vanzelf Euribor, dan geldt lid 2 gewoon. Alleen bij een rente die nooit wijzigt, hoeft er geen tweede percentage bij. -/
theorem art7_124_variabel : let r : Woningrente := { gesloten := Datum.nr ⟨2026, 3, 2⟩ }
    r.bijkomendPercentage = some .metToelichting ∧ r.waarschuwing = true ∧ { r with begrensd := true }.waarschuwing = false ∧ { r with begrensd := true }.bijkomendPercentage = some .metToelichting ∧
    { r with eersteVastTot := some (Datum.nr ⟨2031, 3, 2⟩) }.bijkomendPercentage = some .illustratief ∧ { r with eersteVastTot := some (Datum.nr ⟨2031, 3, 2⟩) }.waarschuwing = false ∧ { r with eersteVastTot := some (Datum.nr ⟨2031, 3, 1⟩) }.bijkomendPercentage = some .metToelichting ∧
    { r with eersteVastTot := some (Datum.nr ⟨2031, 3, 2⟩), daarnaNieuweVaste := false }.bijkomendPercentage = some .metToelichting ∧ { r with eersteVastTot := some (Datum.nr ⟨2031, 3, 2⟩), daarnaNieuweVaste := false }.waarschuwing = true ∧ { r with kanWijzigen := false }.bijkomendPercentage = none ∧ { r with kanWijzigen := false }.waarschuwing = false := by decide +kernel

/-- **Wie op 29 februari 2028 tekent, heeft pas vijf jaar zekerheid als de rente ook op 28 februari 2033 nog vaststaat**, dus tot 1 maart. Staat zij vast tot 28 februari, dan ontbreekt een dag en moet de bank toch voorrekenen wat een stijging kost. Bij 28 februari en 1 maart als begin is het gewoon dezelfde datum, vijf jaar later. -/
theorem art7_124_schrikkeldag : let r (van tot : Datum) : Woningrente := { gesloten := van.nr, eersteVastTot := some tot.nr }
    (r ⟨2028, 2, 29⟩ ⟨2033, 2, 28⟩).vijfJaarVast = false ∧ (r ⟨2028, 2, 29⟩ ⟨2033, 3, 1⟩).vijfJaarVast = true ∧ (r ⟨2028, 2, 29⟩ ⟨2033, 2, 28⟩).bijkomendPercentage = some .metToelichting ∧
    (r ⟨2028, 2, 28⟩ ⟨2033, 2, 28⟩).vijfJaarVast = true ∧ (r ⟨2028, 2, 28⟩ ⟨2033, 2, 27⟩).vijfJaarVast = false ∧ (r ⟨2027, 3, 1⟩ ⟨2032, 3, 1⟩).vijfJaarVast = true ∧ (r ⟨2027, 3, 1⟩ ⟨2032, 2, 29⟩).vijfJaarVast = false := by decide +kernel

/-! ## Beëindigen, wijzigen en vreemde valuta (art. 7:125–7:126 en 7:128) -/

/-- Waarom de kredietgever van de overeenkomst af wil (art. 7:125). -/
@[artikel "7:125" 1, artikel "7:125" 2]
inductive Beoordelingsfout where
  /-- Lid 1: hij beoordeelde de kredietwaardigheid zelf verkeerd. -/ | onjuisteBeoordeling
  /-- Lid 2: de consument gaf vooraf onvolledige informatie. -/ | onvolledigeInformatie
  deriving DecidableEq, Repr

/-- Art. 7:125: mag hij op deze grond beëindigen (of bij lid 1 ten nadele wijzigen)? Alleen als de consument bewust informatie achterhield of vervalste. -/
@[artikel "7:125" 1, artikel "7:125" 2]
def Beoordelingsfout.magBeeindigen (_ : Beoordelingsfout) (bewustAchtergehoudenOfOnjuist : Bool) : Bool := bewustAchtergehoudenOfOnjuist

vereist WetOpHetFinancieelToezicht art "4:34" lid 3 voor Beoordelingsfout.magBeeindigen omdat "art. 7:125 lid 1: de informatie voor de kredietbeoordeling"

/-- **Rekende de bank verkeerd, dan is dat haar probleem; loog de klant over zijn inkomen, dan niet.** Bij consumentenkrediet moet de leugen er bovendien toe hebben gedaan (art. 7:77 lid 1 onder c 6°). -/
theorem art7_125_leugen (f : Beoordelingsfout) (d : Dag) : f.magBeeindigen false = false ∧ f.magBeeindigen true = true ∧ (Opeisingsgrond.onjuisteInlichtingen true false).geldt d = false := ⟨rfl, rfl, rfl⟩

/-- Art. 7:128 lid 1 en 2: is een wijziging van de rente goed gemeld? Als bij art. 7:62, maar de afspraak over een referentierente helpt alleen als de nieuwe referentierente en het nieuwe termijnbedrag ook persoonlijk worden gemeld (`termijnbedragPersoonlijk`). Het periodieke bericht van lid 2 blijft ook dan nodig. -/
@[artikel "7:128" 1, artikel "7:128" 2]
def Rentewijziging.goedGemeldWoning (r : Rentewijziging) (termijnbedragPersoonlijk : Bool) : Bool := r.goedGemeld && (r.vooraf || termijnbedragPersoonlijk)

/-- Art. 7:128 lid 3: volgt de rente uit een veiling, zodat vooraf melden niet kan, dan moet de consument vóór de veiling over de procedure en het mogelijke effect horen. -/
@[artikel "7:128" 3]
def art7_128_lid3_veiling (veiling : Dag) (ingelicht : Option Dag) (duurzameDrager effectAangeduid : Bool) : Bool := ingelicht.any (· < veiling) && duurzameDrager && effectAangeduid

/-- **De huiseigenaar is beter beschermd dan de gewone lener**: ook als de rente Euribor volgt, moet de bank hem persoonlijk zijn nieuwe maandbedrag melden. Alleen dat bedrag, zonder het afgesproken periodieke bericht, is ook niet genoeg. -/
theorem art7_128_strenger (d : Dag) (p : Bool) : let r : Rentewijziging := { ingang := d, gemeld := none, afspraak := some {}, periodiekGemeld := true }
    r.goedGemeld = true ∧ r.goedGemeldWoning false = false ∧ r.goedGemeldWoning true = true ∧ { r with periodiekGemeld := false }.goedGemeldWoning p = false ∧ { r with afspraak := none }.goedGemeldWoning p = false ∧ ({ ingang := d + 1, gemeld := some d } : Rentewijziging).goedGemeldWoning p = true ∧ art7_128_lid3_veiling (d + 1) (some d) true true = true ∧ art7_128_lid3_veiling d (some d) true true = false ∧ art7_128_lid3_veiling (d + 1) (some d) false true = false ∧
    art7_128_lid3_veiling (d + 1) (some d) true false = false ∧ art7_128_lid3_veiling d none true true = false := by
  cases p <;> simp [Rentewijziging.goedGemeldWoning, Rentewijziging.goedGemeld, Rentewijziging.gemeldOpTijd, Rentewijziging.vooraf, Referentieafspraak.werkt, art7_128_lid3_veiling]

/-- De valuta's die bij een consument horen (art. 7:118 lid 1 onder r en 7:126 lid 2). -/
@[artikel "7:118" 1, artikel "7:126" 2]
structure Valutapositie where
  /-- a: waarin hij hoofdzakelijk zijn inkomen krijgt of zijn vermogen heeft, bij de laatste kredietbeoordeling. -/
  inkomen : String
  /-- b: van de lidstaat waar hij woonde bij het sluiten, en waar hij bij de omzetting woont. -/
  bijSluiten : String
  nu : String
  deriving DecidableEq, Repr

/-- Art. 7:118 lid 1 onder r: is het een lening in vreemde valuta? -/
@[artikel "7:118" 1]
def Valutapositie.vreemd (p : Valutapositie) (krediet : String) : Bool := krediet != p.inkomen || krediet != p.nu

/-- Art. 7:126 lid 1 en 2: naar welke valuta's kan worden omgezet? -/
@[artikel "7:126" 1, artikel "7:126" 2]
def Valutapositie.omzettenNaar (p : Valutapositie) (krediet : String) : List String := if p.vreemd krediet then ([p.inkomen, p.bijSluiten, p.nu].filter (· != krediet)).eraseDups else []

/-- Hoe een kredietgever het koersrisico beperkt (art. 7:126 lid 1 en 4). -/
@[artikel "7:126" 1, artikel "7:126" 4]
inductive Koersmaatregel where
  /-- Omzetten, onder zijn voorwaarden. -/ | omzetten
  /-- Een bovengrens. -/ | bovengrens
  /-- Alleen waarschuwen; `volstaat`: dat is genoeg om het risico te beperken (oordeel). -/ | waarschuwen (volstaat : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:126 lid 1 en 4: is deze maatregel genoeg? -/
@[artikel "7:126" 1, artikel "7:126" 4]
def Koersmaatregel.genoeg : Koersmaatregel → Bool
  | .omzetten | .bovengrens => true
  | .waarschuwen v => v

/-- Art. 7:126 lid 3: tegen welke koers wordt omgezet: die van de dag van de aanvraag, tenzij de overeenkomst anders zegt. -/
@[artikel "7:126" 3]
def art7_126_lid3_koers (koers : Dag → Nat) (aangevraagd : Dag) (bedongen : Option Nat) : Nat := bedongen.getD (koers aangevraagd)

/-- Art. 7:126 lid 5: moet de kredietgever waarschuwen, omdat de waarde meer dan 20 procent afwijkt van die bij de koers van het sluiten? -/
@[artikel "7:126" 5]
def art7_126_lid5_waarschuwen (waardeBijSluiten waardeNu : Nat) : Bool := decide (20 * waardeBijSluiten < 100 * (waardeNu - waardeBijSluiten)) || decide (20 * waardeBijSluiten < 100 * (waardeBijSluiten - waardeNu))

/-- Art. 7:126 lid 6: moet het model een voorbeeld van een koersschommeling van 20 procent bevatten? Als de overeenkomst het risico niet tot 20 procent beperkt. -/
@[artikel "7:126" 6]
def art7_126_lid6_voorbeeld (beperktTotProcent : Option Nat) : Bool := !beperktTotProcent.any (· ≤ 20)

/-- **Leent een grensarbeider in Zwitserse franken en stijgt de frank meer dan 20%, dan moet de bank hem waarschuwen**, en hij moet naar euro's kunnen omzetten of een bovengrens hebben. Ook een daling telt. -/
theorem art7_126_franken (k : Dag → Nat) (d : Dag) : let p : Valutapositie := ⟨"EUR", "EUR", "EUR"⟩
    p.vreemd "CHF" = true ∧ p.vreemd "EUR" = false ∧ p.omzettenNaar "CHF" = ["EUR"] ∧ (Valutapositie.mk "EUR" "EUR" "SEK").omzettenNaar "EUR" = ["SEK"] ∧ (Valutapositie.mk "CHF" "EUR" "CHF").vreemd "CHF" = false ∧ (Valutapositie.mk "CHF" "EUR" "EUR").vreemd "CHF" = true ∧ p.omzettenNaar "EUR" = [] ∧
    art7_126_lid5_waarschuwen 10000000 12000000 = false ∧ art7_126_lid5_waarschuwen 10000000 12000001 = true ∧ art7_126_lid5_waarschuwen 10000000 8000000 = false ∧ art7_126_lid5_waarschuwen 10000000 7999999 = true ∧ [Koersmaatregel.omzetten, .bovengrens, .waarschuwen true, .waarschuwen false].map (·.genoeg) = [true, true, true, false] ∧
    art7_126_lid3_koers k d none = k d ∧ art7_126_lid3_koers k d (some 95) = 95 ∧ art7_126_lid6_voorbeeld (some 20) = false ∧ art7_126_lid6_voorbeeld (some 21) = true ∧ art7_126_lid6_voorbeeld none = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩

/-- De waarschuwing over de wisselkoers (art. 7:126 lid 5). -/
@[artikel "7:126" 5]
structure Koerswaarschuwing where
  duurzameDrager : Bool := true
  /-- Informatie over de stijging van het totale te betalen bedrag. -/
  stijgingVermeld : Bool := true
  /-- Het recht om de overeenkomst in een andere valuta om te zetten, met de voorwaarden. -/
  omzettingUitgelegd : Bool := false
  /-- Uitleg over elk ander toepasselijk mechanisme dat het risico beperkt, zoals een bovengrens. -/
  anderMechanismeUitgelegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:126 lid 5, tweede zin: staat in de waarschuwing wat bij deze maatregelen (lid 1 en 4) hoort? Het recht om te zetten alleen als de consument dat heeft ("in voorkomend geval"). -/
@[artikel "7:126" 5]
def Koerswaarschuwing.volledig (w : Koerswaarschuwing) (maatregelen : List Koersmaatregel) : Bool :=
  w.duurzameDrager && w.stijgingVermeld && (!maatregelen.contains .omzetten || w.omzettingUitgelegd) && (!maatregelen.contains .bovengrens || w.anderMechanismeUitgelegd)

/-- Art. 7:126 lid 6, eerste zin: zijn alle toepasselijke regelingen meegedeeld, zowel in het model van art. 7:122 lid 2 als in de kredietovereenkomst? -/
@[artikel "7:126" 6]
def art7_126_lid6_meegedeeld (maatregelen inModel inOvereenkomst : List Koersmaatregel) : Bool := maatregelen.all fun m => inModel.contains m && inOvereenkomst.contains m

/-- **"De frank is gestegen" is niet genoeg: de bank moet erbij zeggen dat de klant naar euro's kan omzetten, en hoe.** Heeft hij in plaats daarvan een bovengrens, dan legt zij die uit. Wat alleen in het formulier staat en niet in het contract, is niet goed meegedeeld. -/
theorem art7_126_lid5_inhoud : let w : Koerswaarschuwing := {}
    w.volledig [.omzetten] = false ∧ { w with omzettingUitgelegd := true }.volledig [.omzetten] = true ∧ { w with omzettingUitgelegd := true }.volledig [.omzetten, .bovengrens] = false ∧ { w with anderMechanismeUitgelegd := true }.volledig [.bovengrens] = true ∧ w.volledig [.waarschuwen true] = true ∧
    { w with stijgingVermeld := false }.volledig [] = false ∧ { w with duurzameDrager := false }.volledig [] = false ∧ art7_126_lid6_meegedeeld [.omzetten] [.omzetten] [.omzetten] = true ∧ art7_126_lid6_meegedeeld [.omzetten] [.omzetten] [] = false ∧ art7_126_lid6_meegedeeld [.omzetten] [] [.omzetten] = false ∧
    art7_126_lid6_meegedeeld [.omzetten, .bovengrens] [.omzetten] [.omzetten] = false := by decide

/-! ## Vervroegd aflossen (art. 7:127) -/

/-- De voorwaarden die in de overeenkomst staan (art. 7:127 lid 2). -/
@[artikel "7:127" 2]
structure Aflosvoorwaarden where
  /-- De dagen waarop het mag; leeg: altijd. -/
  data : List Dag := []
  /-- Zoveel dagen vooraf melden. -/
  termijn : Nat := 0
  minimum : Nat := 0
  /-- Er is een vergoeding afgesproken. -/
  vergoeding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:127 lid 1 en 2: mag de consument op dag `d` dit bedrag aflossen? -/
@[artikel "7:127" 1, artikel "7:127" 2]
def Aflosvoorwaarden.magAflossen (v : Aflosvoorwaarden) (gemeld d : Dag) (bedrag : Nat) : Bool := (v.data.isEmpty || v.data.contains d) && decide (gemeld + v.termijn ≤ d) && decide (v.minimum ≤ bedrag)

/-- Art. 7:127 lid 3: de vergoeding die de kredietgever mag rekenen: eerlijk en objectief verantwoord (`kosten`), nooit meer dan zijn financiële nadeel, en alleen als zij is afgesproken. -/
@[artikel "7:127" 3]
def Aflosvoorwaarden.aflosvergoeding (v : Aflosvoorwaarden) (kosten nadeel : Nat) : Nat := if v.vergoeding then min kosten nadeel else 0

/-- Art. 7:127 lid 4: is de consument die wil aflossen goed ingelicht: onmiddellijk, op een duurzame drager, met een berekening en redelijke hypothesen? -/
@[artikel "7:127" 4]
def art7_127_lid4_berekening (onmiddellijk duurzameDrager metBerekening hypothesenRedelijkEnVermeld : Bool) : Bool := onmiddellijk && duurzameDrager && metBerekening && hypothesenRedelijkEnVermeld

/-- **Bij een hypotheek is er geen maximum van 1%, maar de boete mag nooit hoger zijn dan wat de bank echt misloopt.** De bank mag wel eisen dat je op vaste dagen of in een keer een flink bedrag aflost, wat bij consumentenkrediet niet kan (art. 7:68 lid 1). -/
theorem art7_127_boete (n k : Nat) (v : Aflosvoorwaarden) : v.aflosvergoeding k n ≤ n ∧ ({ vergoeding := true } : Aflosvoorwaarden).aflosvergoeding 900000 800000 = 800000 ∧ ({} : Aflosvoorwaarden).aflosvergoeding 900000 800000 = 0 ∧
    ({ bedrag := 10000000, op := 100, einde := 10000, kosten := 900000, krediet := 7500000, resterendeRente := 5000000 } : VervroegdeAflossing).vergoeding = 100000 ∧ ({ data := [200] } : Aflosvoorwaarden).magAflossen 100 150 5000 = false ∧ ({ data := [200] } : Aflosvoorwaarden).magAflossen 100 200 5000 = true ∧ ({ termijn := 30 } : Aflosvoorwaarden).magAflossen 100 129 5000 = false ∧
    ({ termijn := 30 } : Aflosvoorwaarden).magAflossen 100 130 5000 = true ∧ ({ minimum := 5000 } : Aflosvoorwaarden).magAflossen 100 100 4999 = false ∧ ({ minimum := 5000 } : Aflosvoorwaarden).magAflossen 100 100 5000 = true := by
  refine ⟨?_, by decide, by decide, by decide +kernel, by decide, by decide, by decide, by decide, by decide, by decide⟩
  unfold Aflosvoorwaarden.aflosvergoeding; split
  · exact Nat.min_le_right ..
  · exact Nat.zero_le _

/-- **Wie zijn hypotheek eerder aflost, is de rente en kosten over de resterende tijd niet meer kwijt**, net als bij consumentenkrediet (art. 7:68 lid 1). Van € 900 kredietkosten, waarvan € 300 nog moest komen, blijft € 600 over; een afgesproken vergoeding komt daar bovenop, hoogstens het nadeel van de bank. -/
theorem art7_127_lid1_vermindering (totaal rest : Nat) (h : rest ≤ totaal) : art7_68_lid1_kosten totaal rest + rest = totaal ∧ art7_68_lid1_kosten 90000 30000 = 60000 ∧ art7_68_lid1_kosten 90000 30000 + ({ vergoeding := true } : Aflosvoorwaarden).aflosvergoeding 15000 10000 = 70000 :=
  ⟨Nat.sub_add_cancel h, by decide, by decide⟩

/-- De berekening moet meteen komen, op een duurzame drager, compleet en met redelijke aannames. -/
theorem art7_127_lid4_compleet (a b c d : Bool) : art7_127_lid4_berekening a b c d = true ↔ a = true ∧ b = true ∧ c = true ∧ d = true := by simp [art7_127_lid4_berekening, and_assoc]

/-! ## Achterstand en executie (art. 7:128a–7:128aa) -/

/-- De bank wil de woning laten veilen (art. 7:128a lid 1). -/
@[artikel "7:128a" 1]
structure Hypotheekexecutie where
  /-- De consument is in verzuim. -/
  verzuim : Bool := true
  /-- De dag waarop de vordering opeisbaar werd. -/
  opeisbaar : Dag
  aangezegd : Dag
  /-- De bank nodigde de consument persoonlijk uit om te overleggen. -/
  persoonlijkUitgenodigd : Bool := true
  /-- In redelijkheid kan niet van haar worden gevergd dat zij wacht of overlegt. -/
  nietTeVergen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:128a lid 1: mag zij de executie aanzeggen (art. 544 Rv)? Pas als ten minste twee maanden zijn verstreken en na een uitnodiging tot overleg. -/
@[artikel "7:128a" 1]
def Hypotheekexecutie.magAanzeggen (h : Hypotheekexecutie) : Bool := h.verzuim && (h.nietTeVergen || (decide (maandenLater h.opeisbaar 2 < h.aangezegd) && h.persoonlijkUitgenodigd))

vereist WetboekVanBurgerlijkeRechtsvordering art "544" voor Hypotheekexecutie.magAanzeggen omdat "art. 7:128a lid 1: de aanzegging van de executie"

/-- Art. 7:128a lid 1 en 7:128aa lid 1: mag zij de veiling ook echt in gang zetten? Voor "een procedure tot executoriale verkoop" moet zij eerst respijt hebben geprobeerd waar dat passend is, op de dag van de aanzegging. Leeskeuze: de aanzegging leidt die procedure in, want art. 7:128a lid 1 noemt haar als eerste stap van de executie. Andere lezing: de procedure begint pas met de bekendmaking van de veiling, en dan is een regeling die na de aanzegging maar daarvoor wordt geprobeerd, nog op tijd. -/
@[artikel "7:128a" 1, artikel "7:128aa" 1]
def Hypotheekexecutie.magVeilen (h : Hypotheekexecutie) (respijt : Invordering) : Bool := h.magAanzeggen && { respijt with op := h.aangezegd }.magBeginnen

/-- **Twee maanden wachten en een gesprek aanbieden is niet genoeg: de bank moet eerst een passende regeling proberen.** Is geen regeling passend, dan mag zij verder, en met een regeling moet nog steeds aan art. 7:128a zijn voldaan. -/
theorem art7_128aa_veiling : let h : Hypotheekexecutie := { opeisbaar := Datum.nr ⟨2026, 3, 1⟩, aangezegd := Datum.nr ⟨2026, 5, 2⟩ }; let i : Invordering := { op := 0 }; let uitstel (d : Datum) : Invordering := { i with getroffen := [(.uitstelVanBetaling, some { ontvangen := some d.nr })] }
    h.magAanzeggen = true ∧ h.magVeilen i = false ∧ h.magVeilen { i with passend := false } = true ∧ h.magVeilen (uitstel ⟨2026, 4, 1⟩) = true ∧ h.magVeilen (uitstel ⟨2026, 5, 2⟩) = false ∧ { h with persoonlijkUitgenodigd := false }.magVeilen (uitstel ⟨2026, 4, 1⟩) = false := by decide +kernel

/-- Art. 7:128a lid 2: wat de consument voor de wanbetaling betaalt: de wettelijke rente, en een vergoeding die niet hoger is dan nodig voor de schade. -/
@[artikel "7:128a" 2]
def art7_128a_lid2_vergoeding (wettelijkeRente bedongen schade : Nat) : Nat := wettelijkeRente + min bedongen schade

/-- **De bank kan je huis niet na één gemiste maand laten veilen.** Opeisbaar op 1 maart 2026: aanzeggen kan vanaf 2 mei, en niet zonder dat zij je heeft uitgenodigd. Eerst moet zij bovendien waar passend respijt geven (art. 7:128aa, `Hypotheekexecutie.magVeilen`). -/
theorem art7_128a_veiling (d s : Nat) : let h : Hypotheekexecutie := { opeisbaar := Datum.nr ⟨2026, 3, 1⟩, aangezegd := Datum.nr ⟨2026, 5, 2⟩ }
    h.magAanzeggen = true ∧ { h with aangezegd := Datum.nr ⟨2026, 5, 1⟩ }.magAanzeggen = false ∧ { h with persoonlijkUitgenodigd := false }.magAanzeggen = false ∧ { h with aangezegd := Datum.nr ⟨2026, 3, 10⟩, nietTeVergen := true }.magAanzeggen = true ∧ { h with verzuim := false }.magAanzeggen = false ∧
    ({ op := d } : Invordering).magBeginnen = false ∧ art7_128a_lid2_vergoeding 1000 5000 2000 = 3000 ∧ art7_128a_lid2_vergoeding s 0 2000 = s := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide, by simp [art7_128a_lid2_vergoeding]⟩

/-! ## Kosten en dwingend recht (art. 7:128b en 7:128c) -/

/-- Art. 7:128b: wat de consument betaalt voor de informatie die hij volgens de afdeling krijgt: niets. -/
@[artikel "7:128b"]
def art7_128b_kosten (w : Woningkrediet) (gerekend : Nat) : Nat := if w.geldt then 0 else gerekend

/-- Art. 7:128c lid 1: het gevolg van een beding dat ten nadele van de consument van de afdeling afwijkt. -/
@[artikel "7:128c" 1]
def Woningkrediet.beding (w : Woningkrediet) (tenNadele : Bool) : Geldigheid := if w.geldt then halfdwingend tenNadele false else .geldig

/-- Art. 7:128c lid 2: de bescherming geldt voor wat het krediet werkelijk is, niet voor de vorm die ervoor is gekozen. -/
@[artikel "7:128c" 2]
def art7_128c_lid2_geldt (werkelijk vermomming : Woningkrediet) (ontwijkt : Bool) : Bool := if ontwijkt then werkelijk.geldt else vermomming.geldt

/-- **"Voor dit formulier rekenen wij € 25" mag niet, en ook niet als het contract anders is ingekleed.** Een ondernemer heeft deze bescherming niet. -/
theorem art7_128b_formulier (k : Nat) : art7_128b_kosten {} k = 0 ∧ art7_128b_kosten { nemer := ⟨true, true⟩ } k = k ∧ ({} : Woningkrediet).beding true = .vernietigbaar ∧ ({} : Woningkrediet).beding false = .geldig ∧ ({ nemer := ⟨true, true⟩ } : Woningkrediet).beding true = .geldig ∧
    art7_128c_lid2_geldt {} { doelen := [.anders] } true = true ∧ art7_128c_lid2_geldt {} { doelen := [.anders] } false = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
