import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtEinde

/-!
# Burgerlijk Wetboek Boek 7, titel 5: het voorkeursrecht van de pachter (art. 7:378–7:384)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

7:395 tot en met 7:397 sluiten al deze artikelen uit; daarom vraagt elke regel een `Pachtregime`.

**Lezingen.**
1. *Een jaar vrij verkopen (7:378 lid 4 en 7:379 lid 3).* Het jaar begint na de laatste dag van de maand waarin de pachter kon antwoorden. Eindigt die maand in een weekend of op een feestdag, dan de werkdag erna (Algemene termijnenwet).
2. *Prijs in de vrije periode.* De ondergrens van 7:378 lid 5 geldt niet bij vervreemding in het openbaar, en via "van overeenkomstige toepassing" ook niet bij 7:379 lid 3.
3. *Gevolg van een schending (7:383).* De verkrijger kan pas na twaalf jaar wegens eigen gebruik opzeggen. Andere gronden blijven open. Andere lezing: hij kan in die twaalf jaar helemaal niet opzeggen, en daarna alleen op die grond.
4. *Vergoeding na doorverkoop (7:384 lid 4).* Voor elk vol jaar na de verkrijging gaat er een tiende af.

5. *Doorgeven in de familie (7:384 lid 5 onder b).* Een kleinkind is ook zelf bloedverwant van de pachter. Kreeg het de grond van het kind van de pachter, dan is het een van de "laatstgenoemden", en is elke verdere vervreemding binnen de
   periode belast. Andere lezing: het kan onder b opnieuw vrij doorgeven.

**Invoer.** Taxaties, het oordeel over een ernstige reden, en of een vervreemding is opgezet om de vergoeding te ontlopen (7:384 lid 6).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer de pachter voorgaat (art. 7:378 lid 1, 7:380 en 7:381) -/

/-- Art. 7:390: de wettelijke duur in maanden. Is art. 7:389 toegepast, dan zes jaar voor een hoeve en voor los land, "in afwijking in zoverre" van art. 7:325. Is 7:325 zelf uitgesloten, dan is er geen wettelijke duur om van af te wijken. -/
@[artikel "7:390"]
def art7_390_duur (r : Pachtregime) (reservaatpacht : Bool) (p : Pachtgoed) (hoeveregels : Bool := false) : Option Nat :=
  (art7_325_lid1_minimumMaanden (if hoeveregels then .gewoon else r) p hoeveregels).map fun m => if reservaatpacht then 72 else m

/-- Een voorgenomen vervreemding van het verpachte (art. 7:378 lid 1). -/
@[artikel "7:378" 1]
structure Pachtvervreemding where
  regime : Pachtregime := .gewoon
  /-- Art. 7:313 lid 3: door een tweede overeenkomst over gebouwen gelden de bepalingen over hoeven. -/
  hoeveregels : Bool := false
  /-- Art. 7:389 is toegepast; dan is de wettelijke duur zes jaar (art. 7:390). -/
  reservaatpacht : Bool := false
  goed : Pachtgoed := { land := true, landbouw := true }
  /-- De grondkamer heeft de pachtovereenkomst goedgekeurd. -/
  goedgekeurd : Bool := true
  /-- De duur in maanden waarvoor zij is aangegaan. -/
  duur : Nat := 72
  /-- Met hoeveel maanden een kortere overeenkomst daarna is verlengd. -/
  daarnaVerlengd : Nat := 0
  /-- Het recht dat wordt overgedragen of gevestigd. -/
  recht : Recht := .eigendom
  deriving DecidableEq, Repr

/-- Art. 7:378 lid 1: heeft deze pachter in beginsel voorkeur? Bij een goedgekeurde overeenkomst voor ten minste de wettelijke duur, of korter en daarna met ten minste zes jaar verlengd, en bij overdracht van de eigendom of vestiging of overdracht van
erfpacht, opstal of vruchtgebruik. -/
@[artikel "7:378" 1]
def Pachtvervreemding.voorkeur (p : Pachtvervreemding) : Bool :=
  (if p.hoeveregels then Pachtregime.gewoon else p.regime).geldt { artikel := 378 } && p.goedgekeurd && ((art7_390_duur p.regime p.reservaatpacht p.goed p.hoeveregels).any (decide <| · ≤ p.duur) || decide (72 ≤ p.daarnaVerlengd)) &&
    (p.recht == .eigendom || p.recht == .erfpacht || p.recht == .opstal || p.recht == .vruchtgebruik)

/-- Wanneer de verplichting toch niet bestaat (art. 7:380 en 7:381). -/
@[artikel "7:380" 1, artikel "7:380" 2, artikel "7:381" 1, artikel "7:381" 2, artikel "7:381" 3]
inductive Voorkeursuitzondering where
  /-- 7:380 lid 1 onder a: verkoop krachtens de wet of een bevel van de rechter, of executoriale verkoop. -/
  | gedwongenVerkoop
  /-- Onder b: aan familie van de verpachter. -/
  | aanFamilie (p : Pachtrelatie)
  /-- Onder c: een rechtshandeling die als verdeling van een gemeenschap is aan te merken. -/
  | verdeling
  /-- Onder d: de rechter oordeelt op vordering van de verpachter dat hij een ernstige reden heeft. -/
  | ernstigeRedenRechter
  /-- Onder e: de verkrijger verklaart aan de pachter dat hij afziet van opzegging voor eigen gebruik (7:370 lid 1 onder b). `tevoren`: vóór de vervreemding. -/
  | verkrijgerZietAf (vorm : Verklaringsvorm) (tevoren : Bool)
  /-- 7:380 lid 2: de grondkamer stelt op verzoek van de verpachter een ernstige reden vast. `andereReden`: het oordeel als de pachter geen slecht landgebruiker is; dat is altijd een ernstige reden. -/
  | ernstigeRedenGrondkamer (slechtLandgebruiker andereReden : Bool)
  /-- 7:381 lid 1: voor zover het geldende omgevingsplan een andere dan landbouwkundige functie geeft. `voorDitDeel`: dat geldt voor het deel dat wordt vervreemd. -/
  | andereFunctie (voorDitDeel : Bool)
  /-- 7:381 lid 2: aan een derde, en de grondkamer stelt op verzoek vast dat hij het aannemelijk voor andere dan landbouwkundige doeleinden zal gebruiken. `gezamenlijk`: het verzoek kwam van de verpachter en die derde samen. -/
  | derdeAnderGebruik (gezamenlijk vastgesteld : Bool)
  /-- 7:381 lid 3: in een gebied met een gemeentelijke omgevingsvisie (art. 3.1 lid 1 Omgevingswet), wegens een voorkeursrecht van art. 9.1 lid 1 onder b van die wet, volgens de regels van hoofdstuk 9, aan de gemeente, de provincie of de Staat. -/
  | voorkeursrechtOverheid (omgevingsvisie voorkeursrecht volgensHoofdstuk9 aanOverheid : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:380 lid 1 onder b: partner, bloed- of aanverwant in de rechte lijn of in de zijlijn tot in de tweede graad, of pleegkind. -/
@[artikel "7:380" 1]
def Pachtrelatie.magVoorgaan : Pachtrelatie → Bool
  | .bloedverwant v | .aanverwant v => v.rechteLijn || (v.zijlijn && decide (v.graad ≤ 2))
  | p => p.naaste

/-- Art. 7:380 en 7:381: doet deze uitzondering zich voor? -/
@[artikel "7:380" 1, artikel "7:380" 2, artikel "7:381" 1, artikel "7:381" 2, artikel "7:381" 3]
def Voorkeursuitzondering.geldt : Voorkeursuitzondering → Bool
  | .gedwongenVerkoop | .verdeling | .ernstigeRedenRechter => true
  | .aanFamilie p => p.magVoorgaan
  | .verkrijgerZietAf vorm tevoren => vorm.voldoet true && tevoren
  | .ernstigeRedenGrondkamer slecht ander => slecht || ander
  | .andereFunctie deel => deel
  | .derdeAnderGebruik gezamenlijk vastgesteld => gezamenlijk && vastgesteld
  | .voorkeursrechtOverheid visie recht regels overheid => visie && recht && regels && overheid

vereist Omgevingswet art "3.1" lid 1 voor Voorkeursuitzondering.geldt omdat "de gemeentelijke omgevingsvisie van 7:381 lid 3"
vereist Omgevingswet art "9.1" lid 1 voor Voorkeursuitzondering.geldt omdat "het voorkeursrecht van 7:381 lid 3"

/-- Art. 7:378 lid 1, 7:380 en 7:381: moet de verpachter het verpachte eerst aan de pachter aanbieden? -/
@[artikel "7:378" 1, artikel "7:380" 1, artikel "7:380" 2, artikel "7:381" 1]
def Pachtvervreemding.moetAanbieden (p : Pachtvervreemding) (uitzonderingen : List Voorkeursuitzondering) : Bool := p.voorkeur && !uitzonderingen.any (·.geldt)

/-- Art. 7:381 lid 1, tweede zin: moeten burgemeester en wethouders schriftelijk verklaren of het verpachte een landbouwkundige functie heeft? Op verzoek van de verpachter, wat de uitkomst ook is. -/
@[artikel "7:381" 1]
def art7_381_lid1_verklaring (r : Pachtregime) (verzoekVerpachter : Bool) : Bool := r.geldt { artikel := 381 } && verzoekVerpachter

/-- **De verpachter moet het land eerst aan de pachter aanbieden, ook als hij er alleen erfpacht op vestigt.** Bij een korte pacht die niet is verlengd, zonder goedkeuring, of op los land van 7:395 tot en met 7:397 hoeft dat niet. -/
theorem art7_378_lid1_wie :
    ({} : Pachtvervreemding).moetAanbieden [] = true ∧ (∀ x ∈ [Recht.erfpacht, .opstal, .vruchtgebruik], ({ recht := x } : Pachtvervreemding).moetAanbieden [] = true) ∧ ({ recht := .hypotheek } : Pachtvervreemding).moetAanbieden [] = false ∧
    ({ goedgekeurd := false } : Pachtvervreemding).moetAanbieden [] = false ∧ ({ duur := 71 } : Pachtvervreemding).moetAanbieden [] = false ∧ ({ duur := 36, daarnaVerlengd := 72 } : Pachtvervreemding).moetAanbieden [] = true ∧
    ({ duur := 36, daarnaVerlengd := 71 } : Pachtvervreemding).moetAanbieden [] = false ∧ ({ goed := { land := true, landbouw := true, gebouwen := true } } : Pachtvervreemding).moetAanbieden [] = false ∧
    ({ goed := { land := true, landbouw := true, gebouwen := true }, reservaatpacht := true } : Pachtvervreemding).moetAanbieden [] = true ∧ ({ hoeveregels := true } : Pachtvervreemding).moetAanbieden [] = false ∧ ({ hoeveregels := true, duur := 144 } : Pachtvervreemding).moetAanbieden [] = true ∧ ({ goed := {} } : Pachtvervreemding).moetAanbieden [] = false ∧
    ({ regime := { klein := true }, hoeveregels := true, duur := 144 } : Pachtvervreemding).moetAanbieden [] = true ∧ ({ regime := { klein := true }, duur := 144 } : Pachtvervreemding).moetAanbieden [] = false ∧
    (∀ r ∈ [({ klein := true } : Pachtregime), { teelt := true }, { hoogstensZes := true }, { langerDanZes := true }], ({ regime := r, daarnaVerlengd := 72 } : Pachtvervreemding).moetAanbieden [] = false) ∧
    art7_381_lid1_verklaring .gewoon true = true ∧ art7_381_lid1_verklaring .gewoon false = false ∧ art7_381_lid1_verklaring { klein := true } true = false := by decide

/-- **Aan zijn broer of kleinkind mag de verpachter rechtstreeks verkopen, aan zijn neef niet.** Ook niet nodig is aanbieden als de koper vooraf schriftelijk belooft niet voor eigen gebruik op te zeggen, of als de grondkamer
vaststelt dat de pachter een slecht landgebruiker is of dat er een andere ernstige reden is. -/
theorem art7_380_381_uitzonderingen :
    [Pachtrelatie.partner, pachtkind, .bloedverwant ⟨2, 0⟩, .bloedverwant ⟨1, 1⟩, .aanverwant ⟨1, 1⟩, .bloedverwant ⟨2, 1⟩, .aanverwant ⟨3, 0⟩, .medepachter, .geen, .pleegkind true true true].map (fun p => (Voorkeursuitzondering.aanFamilie p).geldt) =
      [true, true, true, true, true, false, true, false, false, true] ∧
    (Voorkeursuitzondering.verkrijgerZietAf .schriftelijk true).geldt = true ∧ (Voorkeursuitzondering.verkrijgerZietAf .mondeling true).geldt = false ∧ (Voorkeursuitzondering.verkrijgerZietAf .schriftelijk false).geldt = false ∧
    (Voorkeursuitzondering.ernstigeRedenGrondkamer true false).geldt = true ∧ (Voorkeursuitzondering.ernstigeRedenGrondkamer false true).geldt = true ∧ (Voorkeursuitzondering.ernstigeRedenGrondkamer false false).geldt = false ∧
    (Voorkeursuitzondering.andereFunctie true).geldt = true ∧ (Voorkeursuitzondering.andereFunctie false).geldt = false ∧
    (Voorkeursuitzondering.derdeAnderGebruik true true).geldt = true ∧ (Voorkeursuitzondering.derdeAnderGebruik false true).geldt = false ∧ (Voorkeursuitzondering.derdeAnderGebruik true false).geldt = false ∧
    (Voorkeursuitzondering.voorkeursrechtOverheid true true true true).geldt = true ∧ (Voorkeursuitzondering.voorkeursrechtOverheid false true true true).geldt = false ∧ (Voorkeursuitzondering.voorkeursrechtOverheid true false true true).geldt = false ∧
    (Voorkeursuitzondering.voorkeursrechtOverheid true true false true).geldt = false ∧ (Voorkeursuitzondering.voorkeursrechtOverheid true true true false).geldt = false ∧
    ({} : Pachtvervreemding).moetAanbieden [.gedwongenVerkoop] = false ∧ ({} : Pachtvervreemding).moetAanbieden [.verdeling] = false ∧ ({} : Pachtvervreemding).moetAanbieden [.ernstigeRedenRechter] = false ∧
    ({} : Pachtvervreemding).moetAanbieden [.andereFunctie false] = true := by decide

/-! ## Aanbieden, taxeren en vrij verkopen (art. 7:378 lid 2 tot en met 5 en 7:379) -/

/-- De tweede ronde: na een taxatie door de grondkamer biedt de verpachter het aan voor de getaxeerde waarde of minder (art. 7:379). -/
@[artikel "7:379" 1, artikel "7:379" 2, artikel "7:379" 4]
structure Taxatieaanbod where
  /-- De dag waarop onherroepelijk op het taxatieverzoek is beslist. -/
  beslist : Dag
  getaxeerd : Nat
  op : Dag
  prijs : Nat
  vorm : Pachtbericht := .aangetekendeBrief
  /-- De aanvaarding door de pachter. -/
  aanvaard : Option (Dag × Pachtbericht) := none
  deriving DecidableEq, Repr

/-- Wat er rond het voorkeursrecht is gebeurd (art. 7:378 lid 2 tot en met 5 en 7:379). -/
@[artikel "7:378" 2, artikel "7:378" 3, artikel "7:379"]
structure Voorkeursronde where
  /-- De kennisgeving van het voornemen. -/
  kennisgeving : Dag
  vorm : Pachtbericht := .aangetekendeBrief
  /-- De prijs die daarin staat; `none`: er staat geen prijs in. -/
  prijs : Option Nat
  /-- Het bericht dat de pachter bereid is, als partijen het over de prijs eens worden. -/
  bereid : Option (Dag × Pachtbericht) := none
  taxatie : Option Taxatieaanbod := none
  deriving DecidableEq, Repr

/-- Een periode waarin vrij mag worden verkocht, met de laagste prijs. -/
@[artikel "7:378" 4, artikel "7:378" 5, artikel "7:379" 3]
structure Vrijeperiode where
  van : Dag
  tot : Dag
  minimum : Nat
  deriving DecidableEq, Repr

/-- De vrije periode van een jaar na een bericht waarop binnen een maand geen goed antwoord kwam (lezing 1). -/
@[artikel "7:378" 3, artikel "7:378" 4, artikel "7:379" 3]
def vrijNaStilte (bericht : Dag) (minimum : Nat) (antwoord : Option (Dag × Pachtbericht)) : Option Vrijeperiode :=
  if antwoord.any fun (d, v) => v.formeel && binnenPachtmaanden bericht 1 d then none
  else let maand := pachttermijnEinde bericht 1; some ⟨maand + 1, termijnEinde maand 1, minimum⟩

/-- Art. 7:378 lid 2 tot en met 5: de vrije periode als de pachter zich niet op tijd bereid verklaart. De kennisgeving moet de prijs noemen en bij exploot of aangetekende brief zijn gedaan. -/
@[artikel "7:378" 2, artikel "7:378" 3, artikel "7:378" 4]
def Voorkeursronde.naKennisgeving (v : Voorkeursronde) : Option Vrijeperiode := if v.vorm.formeel then v.prijs.bind fun p => vrijNaStilte v.kennisgeving p v.bereid else none

/-- Art. 7:379 lid 2 tot en met 4: is het aanbod na de taxatie goed? Voor hoogstens de getaxeerde waarde, bij exploot of aangetekende brief, en binnen een jaar nadat onherroepelijk is beslist. Is het later, dan begint alles opnieuw. -/
@[artikel "7:379" 2, artikel "7:379" 4]
def Taxatieaanbod.goed (t : Taxatieaanbod) : Bool := decide (t.prijs ≤ t.getaxeerd) && t.vorm.formeel && decide (t.beslist ≤ t.op) && decide (t.op ≤ termijnEinde t.beslist 1)

/-- Art. 7:379 lid 1: kan de verpachter om een taxatie vragen? Als de pachter zich op tijd bereid verklaarde, maar zij het over de prijs niet eens worden. Zweeg de pachter, dan geldt al art. 7:378 lid 4. -/
@[artikel "7:379" 1]
def Voorkeursronde.magTaxatieVragen (v : Voorkeursronde) (eensOverPrijs : Bool) : Bool := v.vorm.formeel && v.prijs.isSome && v.naKennisgeving.isNone && !eensOverPrijs

/-- Art. 7:379 lid 1 tot en met 3: de vrije periode als de pachter het aanbod na de taxatie niet op tijd aanvaardt. -/
@[artikel "7:379" 1, artikel "7:379" 2, artikel "7:379" 3]
def Voorkeursronde.naTaxatie (v : Voorkeursronde) : Option Vrijeperiode :=
  if v.magTaxatieVragen false then v.taxatie.bind fun t => if t.goed && v.bereid.any (fun (d, _) => decide (d ≤ t.beslist)) then vrijNaStilte t.op t.prijs t.aanvaard else none else none

/-- Art. 7:378 en 7:379: mag de verpachter op dag `d` voor deze prijs aan een ander vervreemden? Als hij niet hoeft aan te bieden, of in een vrije periode en niet te goedkoop. In het openbaar geldt de ondergrens niet (lezing 2). -/
@[artikel "7:378" 1, artikel "7:378" 4, artikel "7:378" 5, artikel "7:379" 3]
def Voorkeursronde.magVervreemden (v : Option Voorkeursronde) (moetAanbieden : Bool) (d : Dag) (prijs : Nat) (inHetOpenbaar : Bool) : Bool :=
  !moetAanbieden || v.any fun w => [w.naKennisgeving, w.naTaxatie].any fun p => p.any fun q => decide (q.van ≤ d) && decide (d ≤ q.tot) && (inHetOpenbaar || decide (q.minimum ≤ prijs))

/-- **Zegt de pachter een maand niets, dan mag het land een jaar lang naar een ander, maar niet goedkoper.** Zegt hij op tijd ja, dan is de verpachter nog niet vrij. Een kennisgeving zonder prijs of met een gewone brief telt niet. -/
theorem art7_378_ronde :
    let v : Voorkeursronde := { kennisgeving := Datum.nr ⟨2026, 3, 2⟩, prijs := some 100 }
    let mag (w : Voorkeursronde) (d : Datum) (p : Nat) (o : Bool) := Voorkeursronde.magVervreemden (some w) true d.nr p o
    mag v ⟨2026, 4, 3⟩ 100 false = true ∧ mag v ⟨2026, 4, 2⟩ 100 false = false ∧ mag v ⟨2026, 4, 3⟩ 99 false = false ∧ mag v ⟨2026, 4, 3⟩ 99 true = true ∧ mag v ⟨2027, 4, 2⟩ 100 false = true ∧ mag v ⟨2027, 4, 3⟩ 100 false = false ∧
    mag { v with bereid := some (Datum.nr ⟨2026, 4, 2⟩, .aangetekendeBrief) } ⟨2026, 5, 1⟩ 100 false = false ∧ mag { v with bereid := some (Datum.nr ⟨2026, 4, 3⟩, .aangetekendeBrief) } ⟨2026, 5, 1⟩ 100 false = true ∧
    mag { v with bereid := some (Datum.nr ⟨2026, 3, 9⟩, .anders) } ⟨2026, 5, 1⟩ 100 false = true ∧ mag { v with prijs := none } ⟨2026, 5, 1⟩ 100 false = false ∧ mag { v with vorm := .anders } ⟨2026, 5, 1⟩ 100 false = false ∧
    Voorkeursronde.magVervreemden none true 5 100 false = false ∧ Voorkeursronde.magVervreemden none false 5 100 false = true := by decide +kernel

/-- **Worden zij het niet eens over de prijs, dan taxeert de grondkamer.** De verpachter mag daarna niet meer vragen dan de taxatie. Laat de pachter dat aanbod een maand liggen, dan is het land een jaar vrij voor die prijs of meer. Wacht de verpachter na de taxatie langer dan
een jaar, dan moet hij opnieuw beginnen. -/
theorem art7_379_taxatie :
    let t : Taxatieaanbod := { beslist := Datum.nr ⟨2026, 6, 1⟩, getaxeerd := 90, op := Datum.nr ⟨2026, 9, 1⟩, prijs := 90 }
    let v (t : Taxatieaanbod) : Voorkeursronde := { kennisgeving := Datum.nr ⟨2026, 3, 2⟩, prijs := some 100, bereid := some (Datum.nr ⟨2026, 3, 9⟩, .exploot), taxatie := some t }
    let mag (t : Taxatieaanbod) (d : Datum) (p : Nat) := Voorkeursronde.magVervreemden (some (v t)) true d.nr p false
    mag t ⟨2026, 10, 2⟩ 90 = true ∧ mag t ⟨2026, 10, 1⟩ 90 = false ∧ mag t ⟨2026, 10, 2⟩ 89 = false ∧ mag t ⟨2027, 10, 1⟩ 90 = true ∧ mag t ⟨2027, 10, 2⟩ 90 = false ∧
    Voorkeursronde.magVervreemden (some { v t with bereid := none }) true (Datum.nr ⟨2026, 11, 2⟩) 90 false = false ∧ mag { t with beslist := Datum.nr ⟨2026, 3, 8⟩ } ⟨2026, 11, 2⟩ 90 = false ∧ mag { t with beslist := Datum.nr ⟨2026, 3, 9⟩ } ⟨2026, 11, 2⟩ 90 = true ∧ mag { t with op := t.beslist } ⟨2026, 8, 3⟩ 90 = true ∧ (v t).magTaxatieVragen true = false ∧
    mag { t with prijs := 91 } ⟨2026, 11, 2⟩ 91 = false ∧ mag { t with aanvaard := some (Datum.nr ⟨2026, 10, 1⟩, .aangetekendeBrief) } ⟨2026, 11, 2⟩ 90 = false ∧ mag { t with aanvaard := some (Datum.nr ⟨2026, 10, 2⟩, .aangetekendeBrief) } ⟨2026, 11, 2⟩ 90 = true ∧
    mag { t with op := Datum.nr ⟨2027, 6, 1⟩ } ⟨2027, 8, 2⟩ 90 = true ∧ mag { t with op := Datum.nr ⟨2027, 6, 2⟩ } ⟨2027, 8, 2⟩ 90 = false ∧ mag { t with op := Datum.nr ⟨2026, 5, 1⟩ } ⟨2026, 8, 3⟩ 90 = false ∧ mag { t with vorm := .anders } ⟨2026, 11, 2⟩ 90 = false := by decide +kernel

/-! ## Openbare verkoop en een schending (art. 7:382 en 7:383) -/

/-- Art. 7:382: is de pachter op tijd ingelicht over een openbare verkoop? Ten minste een maand ervoor (teruggerekend vanaf de verkoop, dus zonder verlenging), bij exploot of aangetekende brief. Bij executoriale verkoop hoeft het niet. -/
@[artikel "7:382"]
def art7_382_ingelicht (r : Pachtregime) (executoriaal : Bool) (kennisgeving : Option (Dag × Pachtbericht)) (verkoop : Dag) : Bool :=
  !r.geldt { artikel := 382 } || executoriaal || kennisgeving.any fun (d, v) => v.formeel && decide (d ≤ maandenEerder verkoop 1)

/-- Art. 7:383 en 7:380 lid 1 onder e: kan de verkrijger onder bijzondere titel, zoals een koper, op dag `d` op deze grond opzeggen (lezing 3)? Handelde de verpachter in strijd met 7:378 lid 1 of 5 of 7:379 lid 3 (`geschonden`), dan voor eigen gebruik pas twaalf jaar na het einde van het pachtjaar waarin de verkrijger hem opvolgde. Deed hij vooraf afstand van
deze grond (`deedAfstand`), dan nooit. Een erfgenaam (`bijzondereTitel` onwaar) valt niet onder 7:383. -/
@[artikel "7:383", artikel "7:380" 1]
def art7_383_magOpzeggen (r : Pachtregime) (geschonden : Bool) (eindePachtjaar : Dag) (g : Pachtgrond) (d : Dag) (bijzondereTitel : Bool := true) (deedAfstand : Bool := false) : Bool := match g with
  | .eigenGebruik _ => !deedAfstand && (!(r.geldt { artikel := 383 } && geschonden && bijzondereTitel) || decide (termijnEinde eindePachtjaar 12 < d))
  | _ => true

/-- **Is het land buiten de pachter om verkocht, dan kan de nieuwe eigenaar hem twaalf jaar lang niet voor eigen gebruik opzeggen.** Een veiling moet de pachter een maand vooraf weten. -/
theorem art7_382_383 : let g := Pachtregime.gewoon; let e := Datum.nr ⟨2026, 10, 31⟩; let verkoop := Datum.nr ⟨2026, 6, 1⟩
    art7_383_magOpzeggen g true e (.eigenGebruik {}) (Datum.nr ⟨2038, 10, 31⟩) = false ∧ art7_383_magOpzeggen g true e (.eigenGebruik {}) (Datum.nr ⟨2038, 11, 1⟩) = true ∧ art7_383_magOpzeggen g false e (.eigenGebruik {}) (Datum.nr ⟨2027, 1, 1⟩) = true ∧
    art7_383_magOpzeggen g true e (.belangen true) (Datum.nr ⟨2027, 1, 1⟩) = true ∧ art7_383_magOpzeggen { teelt := true } true e (.eigenGebruik {}) (Datum.nr ⟨2027, 1, 1⟩) = true ∧
    art7_383_magOpzeggen g (!Voorkeursronde.magVervreemden none (({} : Pachtvervreemding).moetAanbieden []) e 100 false) e (.eigenGebruik {}) (Datum.nr ⟨2030, 1, 1⟩) = false ∧
    art7_383_magOpzeggen g true e (.eigenGebruik {}) (Datum.nr ⟨2027, 1, 1⟩) false = true ∧ art7_383_magOpzeggen g false e (.eigenGebruik {}) (Datum.nr ⟨2050, 1, 1⟩) true true = false ∧ art7_383_magOpzeggen g false e (.belangen true) (Datum.nr ⟨2027, 1, 1⟩) true true = true ∧
    art7_382_ingelicht g false (some (Datum.nr ⟨2026, 2, 28⟩, .exploot)) (Datum.nr ⟨2026, 3, 28⟩) = true ∧ art7_382_ingelicht g false (some (Datum.nr ⟨2026, 1, 29⟩, .exploot)) (Datum.nr ⟨2026, 2, 28⟩) = false ∧
    art7_382_ingelicht g false (some (Datum.nr ⟨2026, 5, 1⟩, .exploot)) verkoop = true ∧ art7_382_ingelicht g false (some (Datum.nr ⟨2026, 5, 2⟩, .exploot)) verkoop = false ∧ art7_382_ingelicht g false (some (Datum.nr ⟨2026, 4, 1⟩, .anders)) verkoop = false ∧
    art7_382_ingelicht g false none verkoop = false ∧ art7_382_ingelicht g true none verkoop = true ∧ art7_382_ingelicht { klein := true } false none verkoop = true := by decide +kernel

/-! ## Doorverkoop door de pachter (art. 7:384) -/

/-- Wie het met voorkeur gekochte vervreemdt (art. 7:384 lid 1 en 5). -/
@[artikel "7:384" 1, artikel "7:384" 5]
inductive Doorverkoper where
  | pachter
  /-- Iemand die het van de pachter kreeg. `p`: wat hij van de pachter is. -/
  | vanPachter (p : Pachtrelatie)
  /-- Iemand die het van zo iemand kreeg (lid 5 onder b, "laatstgenoemden"). `eerste`: wat de vorige van de pachter was; `p`: wat hij van die vorige is. -/
  | daarna (eerste p : Pachtrelatie)
  deriving DecidableEq, Repr

/-- Art. 7:384 lid 5: is de vervreemding aan deze persoon vrij? Onder a: van de pachter aan zijn partner, naaste familie, pleegkind of medepachter. Onder b: van een bloed- of aanverwant in de rechte lijn of pleegkind van de pachter aan zijn eigen bloedverwant in de rechte lijn
of pleegkind. Wie zo verkreeg, is de vergoeding schuldig als hij binnen de periode zelf aan een ander verkoopt. -/
@[artikel "7:384" 5]
def Doorverkoper.vrijAan : Doorverkoper → Pachtrelatie → Bool
  | .pachter, p => p.naaste || p == .medepachter
  | .vanPachter q, p => (match q with
      | .bloedverwant _ | .aanverwant _ | .pleegkind .. => q.naaste
      | _ => false) && (match p with
      | .bloedverwant _ | .pleegkind .. => p.naaste
      | _ => false)
  | .daarna .., _ => false

/-- Art. 7:384 lid 1 en 5: kan deze verkoper de vergoeding schuldig zijn? De pachter, en wie zo vrij van hem of van zijn familie verkreeg. Een buitenstaander is niets schuldig: bij de verkoop aan hem betaalde de pachter al. -/
@[artikel "7:384" 1, artikel "7:384" 5]
def Doorverkoper.plichtig : Doorverkoper → Bool
  | .pachter => true
  | .vanPachter q => Doorverkoper.pachter.vrijAan q
  | .daarna eerste p => (Doorverkoper.vanPachter eerste).vrijAan p

/-- Een doorverkoop (art. 7:384). Bedragen in euro. -/
@[artikel "7:384" 1, artikel "7:384" 2, artikel "7:384" 3, artikel "7:384" 4, artikel "7:384" 6]
structure Doorverkoop where
  regime : Pachtregime := .gewoon
  verkoper : Doorverkoper := .pachter
  /-- Wat de verkrijger van de verkoper is. -/
  aan : Pachtrelatie := .geen
  /-- De dag waarop de pachter met zijn voorkeur verkreeg, en die van de doorverkoop. -/
  verkregen : Dag
  op : Dag
  /-- Lid 6: het is geen overdracht, maar een andere handeling die ertoe strekt dat het verkregene overgaat. `omDeVergoeding`: aangenomen moet worden dat zij zonder de vergoeding niet zou zijn verricht. `none`: een gewone vervreemding. -/
  andereHandeling : Option Bool := none
  betaald : Nat
  /-- De waarde in pachtvrije staat bij de verkrijging en bij de vervreemding. -/
  waardeToen : Nat
  waardeNu : Nat
  /-- Het vervreemde deel, als breuk: `deel` van `geheel`. -/
  deel : Nat := 1
  geheel : Nat := 1
  deriving DecidableEq, Repr

/-- Het aantal volle jaren sinds de verkrijging, tot tien. -/
@[artikel "7:384" 4]
def Doorverkoop.jaren (v : Doorverkoop) : Nat := ((List.range 10).filter fun n => decide (termijnEinde v.verkregen (n + 1) ≤ v.op)).length

/-- Art. 7:384 lid 1, 5 en 6: is er een vergoeding verschuldigd? -/
@[artikel "7:384" 1, artikel "7:384" 5, artikel "7:384" 6]
def Doorverkoop.verschuldigd (v : Doorverkoop) : Bool :=
  v.regime.geldt { artikel := 384 } && v.verkoper.plichtig && decide (v.op ≤ termijnEinde v.verkregen 10) && !v.verkoper.vrijAan v.aan && v.andereHandeling.all id

/-- Art. 7:384 lid 2 tot en met 4: de vergoeding aan de verpachter: het verschil tussen de betaalde prijs en de pachtvrije waarde bij de verkrijging, of die bij de vervreemding als die lager is; een tiende minder voor elk jaar, en naar verhouding bij een deel. -/
@[artikel "7:384" 2, artikel "7:384" 3, artikel "7:384" 4]
def Doorverkoop.vergoeding (v : Doorverkoop) : Nat :=
  if v.verschuldigd then (min v.waardeToen v.waardeNu - v.betaald) * (10 - v.jaren) * v.deel / (10 * v.geheel) else 0

/-- **Een pachter die het land goedkoop koopt en snel doorverkoopt, draagt zijn voordeel af.** Elk jaar scheelt een tiende, en na tien jaar is het voorbij. Is het land intussen minder waard, dan telt die lagere waarde. -/
theorem art7_384_doorverkoop :
    let v : Doorverkoop := { verkregen := Datum.nr ⟨2026, 3, 1⟩, op := Datum.nr ⟨2027, 2, 28⟩, betaald := 50000, waardeToen := 100000, waardeNu := 120000 }
    v.vergoeding = 50000 ∧ { v with op := Datum.nr ⟨2027, 3, 1⟩ }.vergoeding = 45000 ∧ { v with waardeNu := 80000 }.vergoeding = 30000 ∧ { v with waardeNu := 40000 }.vergoeding = 0 ∧ { v with deel := 1, geheel := 4 }.vergoeding = 12500 ∧
    { v with op := Datum.nr ⟨2036, 2, 29⟩ }.vergoeding = 5000 ∧ { v with op := Datum.nr ⟨2036, 3, 1⟩ }.verschuldigd = true ∧ { v with op := Datum.nr ⟨2036, 3, 1⟩ }.vergoeding = 0 ∧ { v with op := Datum.nr ⟨2036, 3, 2⟩ }.verschuldigd = false ∧
    { v with andereHandeling := some true }.vergoeding = 50000 ∧ { v with andereHandeling := some false }.vergoeding = 0 ∧ { v with regime := { hoogstensZes := true } }.vergoeding = 0 ∧ { v with verkoper := .vanPachter .geen }.vergoeding = 0 ∧ { v with verkoper := .vanPachter pachtkind }.vergoeding = 50000 := by decide +kernel

/-- **Aan zijn dochter mag de pachter doorverkopen, en zij aan haar zoon, maar de zoon niet meer vrij aan zíjn kind.** Verkoopt de dochter aan een buitenstaander, dan is zij de vergoeding schuldig. Zijn partner mag het niet vrij doorgeven, en de dochter niet aan haar man. -/
theorem art7_384_lid5_familie :
    Doorverkoper.pachter.vrijAan pachtkind = true ∧ Doorverkoper.pachter.vrijAan .medepachter = true ∧ Doorverkoper.pachter.vrijAan (.bloedverwant ⟨1, 1⟩) = false ∧ (Doorverkoper.vanPachter pachtkind).vrijAan pachtkind = true ∧
    (Doorverkoper.vanPachter pachtkind).vrijAan .partner = false ∧ (Doorverkoper.vanPachter pachtkind).vrijAan (.aanverwant ⟨1, 0⟩) = false ∧ (Doorverkoper.vanPachter pachtkind).vrijAan .geen = false ∧ (Doorverkoper.vanPachter .partner).vrijAan pachtkind = false ∧
    (Doorverkoper.vanPachter .medepachter).vrijAan pachtkind = false ∧ (Doorverkoper.vanPachter (.aanverwant ⟨1, 0⟩)).vrijAan (.pleegkind true true true) = true ∧ (Doorverkoper.daarna pachtkind pachtkind).vrijAan pachtkind = false ∧
    (Doorverkoper.vanPachter pachtkind).plichtig = true ∧ (Doorverkoper.vanPachter .medepachter).plichtig = true ∧ (Doorverkoper.vanPachter .geen).plichtig = false ∧ (Doorverkoper.vanPachter (.bloedverwant ⟨1, 1⟩)).plichtig = false ∧
    (Doorverkoper.daarna pachtkind pachtkind).plichtig = true ∧ (Doorverkoper.daarna .partner pachtkind).plichtig = false ∧ (Doorverkoper.daarna pachtkind .geen).plichtig = false ∧ Doorverkoper.pachter.plichtig = true := by decide

end Wetgeving.BurgerlijkWetboek
