import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Geldschulden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ToetsingVoorwaarden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Consumentenkoop
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopAflevering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopWoning

/-!
# Burgerlijk Wetboek Boek 7, titel 1, afdeling 4–7: de koper, zijn verzuim en de schade (art. 7:26–7:38)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De betaling bij een huis (art. 7:26 lid 3–6) staat in `KoopWoning.lean`. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Betalen (art. 7:26–7:28) -/

/-- Art. 7:26 lid 1 en 2: wanneer de prijs opeisbaar is: bij de aflevering, als niets anders is afgesproken. `none`: nog niet afgeleverd. -/
@[artikel "7:26" 1, artikel "7:26" 2]
def art7_26_opeisbaar (afgeleverd afgesproken : Option Dag) : Option Dag := afgesproken.or afgeleverd

/-- Art. 7:26 lid 2, eerste zin: waar de koper moet betalen: "ter plaatse van de aflevering", als partijen niets anders afspraken. Dat is een plaats die volgens de wet geldt in plaats van de woonplaats van de schuldeiser (art. 6:115 en 6:116). -/
@[artikel "7:26" 2]
def art7_26_plaats (verkoper : Geldschuldplaats) (aflevering : Betaalplek) (afgesproken : Option Betaalplek) : Betaalplek := { verkoper with andersBepaald := some (afgesproken.getD aflevering) }.plaats

/-- **De koper rekent af waar hij de zaak krijgt, niet bij de verkoper thuis.** Zonder deze regel zou hij in de woonplaats van de verkoper moeten betalen (art. 6:116), en ook een plaats die de verkoper zelf aanwijst, verandert niets. -/
theorem art7_26_lid2_plaats (v a p : Betaalplek) (z : Geldschuldplaats) : art7_26_plaats z a none = a ∧ art7_26_plaats z a (some p) = p ∧ ({ woonplaatsBijOntstaan := v, woonplaatsNu := v } : Geldschuldplaats).plaats = v := ⟨rfl, rfl, rfl⟩

/-- Art. 7:26 lid 2, tweede zin, en lid 6: wijkt een beding over vooruitbetaling ten nadele van de koper af? Bij consumentenkoop als het meer dan "de helft van de koopprijs" vraagt, behalve als de koop ook een timeshare, vakantieproduct of uitwisselingsovereenkomst is; daar geldt tijdens de bedenktijd een strenger verbod (art. 7:50f), en daarna geen van beide. -/
@[artikel "7:26" 2, artikel "7:26" 6]
def art7_26_meerDanHelft (consumentenkoop : Bool) (deeltijd : Option Deeltijdsoort) (prijs bedongen : Nat) : Bool :=
  consumentenkoop && !(deeltijd == some .gebruikInDeeltijd || deeltijd == some .vakantieproduct || deeltijd == some .uitwisseling) && decide (prijs < 2 * bedongen)

/-- Art. 7:26 lid 2 met 7:6 lid 2: hoeveel de koper vooruit moet betalen als `bedongen` is afgesproken. `vernietigd`: het beding is met recht vernietigd, bijvoorbeeld omdat het in algemene voorwaarden staat en meer dan de helft vraagt (`art7_26_meerDanHelft`, art. 7:6 lid 2 en 6:233 onder a), of op een andere
grond. Leeskeuze: dan vervalt het hele beding, want de wet merkt "bedingen" als bezwarend aan, niet het deel boven de helft. De eerste zin geldt weer: betalen bij de aflevering, dus niets vooruit. Andere lezing: volgens art. 3:41 blijft het beding tot de helft in stand. -/
@[artikel "7:26" 2, artikel "7:6" 2]
def art7_26_vooruit (vernietigd : Bool) (bedongen : Nat) : Nat := if vernietigd then 0 else bedongen

/-- **Staat "alles vooruit" in de kleine letters van de keukenzaak en vernietigt de klant dat, dan hoeft hij niets vooruit te betalen, ook niet de helft.** Vroeg het beding precies de helft en sneuvelt het op een andere grond, dan blijft er evenmin iets over. Doet hij niets, dan geldt het. Zonder afspraak betaal
je bij de levering. -/
theorem art7_26_helftVooruit (d : Dag) (b : Nat) : art7_26_vooruit true 1000000 = 0 ∧ art7_26_vooruit true 500000 = 0 ∧ art7_26_vooruit false b = b ∧ art7_26_opeisbaar none none = none ∧ art7_26_opeisbaar (some d) none = some d ∧ art7_26_opeisbaar none (some d) = some d := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Vraagt een winkel meer dan de helft vooruit, al is het een cent, dan wijkt zij af ten nadele van de klant**; in algemene voorwaarden is dat bezwarend, apart afgesproken mag het (`art7_26_lid2_kleineLetters`). Een bedrijf dat koopt, heeft deze grens niet, en bij een timeshare, vakantieproduct of uitwisseling geldt zij ook niet (art. 7:26 lid 6). -/
theorem art7_26_lid2_grens : art7_26_meerDanHelft true none 1000000 500000 = false ∧ art7_26_meerDanHelft true none 1000000 500001 = true ∧ art7_26_meerDanHelft false none 1000000 1000000 = false ∧
    [Deeltijdsoort.gebruikInDeeltijd, .vakantieproduct, .uitwisseling, .bijstandBijVerhandelen].map (fun s => art7_26_meerDanHelft true (some s) 1000000 1000000) = [false, false, false, true] := by decide

/-- **Meer dan de helft vooruit is apart afgesproken geldig, en in de voorwaarden bezwarend omdat de wet het zegt** (art. 7:6 lid 2). Vraagt het beding hoogstens de helft, dan beslist het gewone oordeel. -/
theorem art7_26_lid2_kleineLetters : let b (bedongen : Nat) : Koopbeding := { artikel := some "26", tenNadeleKoper := art7_26_meerDanHelft true none 1000000 bedongen }
    (b 1000000).geldigheid = .geldig ∧ (b 1000000).toets (.openNorm false) = .andereWet ∧ (b 500000).toets (.openNorm false) = .openNorm false := by decide

/-- Art. 7:27: mag de koper de betaling opschorten omdat een ander de zaak opeist of er een recht op beweert dat er niet op had mogen rusten? Ook als hij daar goede grond voor vreest, tenzij de verkoper genoeg zekerheid stelt. -/
@[artikel "7:27"]
def art7_27_opschorten (gestoord goedeVrees uitwinning : Bool) (last : Option Koopbelasting) (voldoendeZekerheid : Bool) : Bool :=
  (gestoord || goedeVrees) && (uitwinning || last.any (·.magNiet)) && !voldoendeZekerheid

/-- **Dreigt een ander de gekochte auto terug te halen, dan hoeft de koper nog niet te betalen, ook al is er nog niets mis.** Zekerheid van de verkoper maakt daar een eind aan; bij een gewone opschorting wegens niet-nakoming doet zekerheid dat niet (art. 6:264). Wordt hij om iets anders lastiggevallen dan de zaak of een last daarop, dan moet hij gewoon betalen. -/
theorem art7_27_dreiging (l : Option Koopbelasting) (g u : Bool) : art7_27_opschorten false true true l false = true ∧ art7_27_opschorten g true true l true = false ∧ (Opschortingsgrond.nietNagekomen true false false).magOpschorten { zekerheidGesteld := true } = true ∧
    art7_27_opschorten false false u l false = false ∧ art7_27_opschorten true false false (some { uitdrukkelijkAanvaard := true }) false = false ∧ art7_27_opschorten true false false (some {}) false = true ∧ art7_27_opschorten true true false none false = false := by
  cases g <;> cases u <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 7:28: de laatste dag om de prijs te vorderen: bij consumentenkoop twee jaar na de opeisbaarheid, anders vijf (art. 3:307). -/
@[artikel "7:28"]
def art7_28_prijsTot (consumentenkoop : Bool) (opeisbaar : Dag) : Option Dag := if consumentenkoop then some ({ feit := opeisbaar, jaren := 2 } : Verjaringstermijn).laatsteDag else (Vordering.nakomingOvereenkomst opeisbaar).laatsteDag

/-- **Een winkel die twee jaar niets laat horen, is zijn geld kwijt, en zijn eigendomsvoorbehoud ook** (art. 3:92 lid 3). Tussen bedrijven duurt het vijf jaar. -/
theorem art7_28_vergeten : let d := Datum.nr ⟨2026, 3, 2⟩
    art7_28_prijsTot true d = some (Datum.nr ⟨2028, 3, 2⟩) ∧ art7_28_prijsTot false d = some (Datum.nr ⟨2031, 3, 2⟩) ∧ isVerjaard (art7_28_prijsTot true d) (Datum.nr ⟨2028, 3, 3⟩) = true ∧ isVerjaard (art7_28_prijsTot true d) (Datum.nr ⟨2028, 3, 2⟩) = false ∧
    Voorbehoudafloop.vorderingVerjaard.eigendomOver = true := by decide +kernel

/-! ## De koper weigert de zaak (art. 7:29, 7:30 en 7:32) -/

/-- Een zaak die de koper heeft ontvangen, wil weigeren of niet in ontvangst neemt (art. 7:29, 7:30 en 7:32). -/
@[artikel "7:29" 1, artikel "7:29" 2, artikel "7:30", artikel "7:32"]
structure GeweigerdeZaak where
  ontvangen : Bool := true
  /-- Hij is van plan haar te weigeren. -/
  wilWeigeren : Bool := true
  /-- Art. 7:32: hij is in verzuim met de inontvangstneming. -/
  inOntvangstnemingVerzuim : Bool := false
  /-- Art. 7:29 lid 2: zij is verzonden en op de plaats van bestemming tot zijn beschikking gesteld. -/
  verzonden : Bool := false
  /-- Lid 2: aannemen betekent hier dat hij de prijs moet betalen. -/
  vergtBetaling : Bool := false
  /-- Lid 2: in ontvangst nemen geeft ernstige bezwaren of onredelijke kosten. -/
  ontvangstBezwaarlijk : Bool := false
  /-- Art. 7:30: haar bewaren geeft ernstige bezwaren of onredelijke kosten. -/
  bewaringBezwaarlijk : Bool := false
  /-- Lid 2: de verkoper is ter plaatse, of iemand die voor hem voor de zaak mag zorgen. -/
  verkoperTerPlaatse : Bool := false
  /-- Art. 7:30: zij kan snel tenietgaan of achteruitgaan. -/
  bederfelijk : Bool := false
  /-- De redelijke kosten die de koper maakte. -/
  redelijkeKosten : Nat := 0
  deriving DecidableEq, Repr

namespace GeweigerdeZaak

/-- Art. 7:29 lid 2: moet de koper de zaak toch in ontvangst nemen? -/
@[artikel "7:29" 2]
def moetOntvangen (z : GeweigerdeZaak) : Bool := z.wilWeigeren && z.verzonden && !z.vergtBetaling && !z.ontvangstBezwaarlijk && !z.verkoperTerPlaatse

/-- Art. 7:29 lid 1: moet hij als een zorgvuldig schuldenaar voor de zaak zorgen? -/
@[artikel "7:29" 1]
def moetZorgen (z : GeweigerdeZaak) : Bool := z.wilWeigeren && z.ontvangen

/-- Art. 7:29 lid 1: zijn retentierecht (art. 3:290) voor de redelijke kosten. -/
@[artikel "7:29" 1]
def retentie (z : GeweigerdeZaak) (sinds : Dag) : Retentie := { wettelijkGeval := z.moetZorgen, inMacht := z.ontvangen, openstaand := z.redelijkeKosten, vorderingOntstaan := sinds, inMachtSinds := sinds }

/-- Art. 7:30 en 7:32: moet de zaak op een geschikte wijze worden verkocht? In de gevallen van art. 7:29 door de koper; bij verzuim met de inontvangstneming geldt hetzelfde, maar dan heeft de verkoper de zaak. -/
@[artikel "7:30", artikel "7:32"]
def moetVerkopen (z : GeweigerdeZaak) : Bool := (z.moetZorgen || z.moetOntvangen || z.inOntvangstnemingVerzuim) && (z.bederfelijk || z.bewaringBezwaarlijk)

end GeweigerdeZaak

/-- **Wie een lading rotte tomaten weigert, moet er toch voor zorgen, en ze zo nodig snel verkopen.** Tot de verkoper zijn kosten betaalt, mag hij ze houden. Is de verkoper zelf aanwezig of moet er eerst worden betaald, dan hoeft hij de lading niet aan te nemen. -/
theorem art7_29_tomaten (d : Dag) : let z : GeweigerdeZaak := { redelijkeKosten := 5000 }; let v : GeweigerdeZaak := { ontvangen := false, verzonden := true }
    z.moetZorgen = true ∧ (z.retentie d).magOpschorten = true ∧ (({ redelijkeKosten := 0 } : GeweigerdeZaak).retentie d).magOpschorten = false ∧ { z with bederfelijk := true }.moetVerkopen = true ∧ z.moetVerkopen = false ∧ v.moetOntvangen = true ∧ { v with verkoperTerPlaatse := true }.moetOntvangen = false ∧
    { v with vergtBetaling := true }.moetOntvangen = false ∧ { v with ontvangstBezwaarlijk := true }.moetOntvangen = false ∧ { v with bederfelijk := true }.moetVerkopen = true ∧ ({ wilWeigeren := false } : GeweigerdeZaak).moetZorgen = false ∧ v.moetZorgen = false ∧
    ({ wilWeigeren := false, ontvangen := false, inOntvangstnemingVerzuim := true, bewaringBezwaarlijk := true } : GeweigerdeZaak).moetVerkopen = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Is een lading makkelijk aan te nemen maar duur om te bewaren, dan moet de koper haar toch aannemen, en daarna verkopen.** Dat aannemen lastig is, is nog geen reden om te verkopen: de twee artikelen vragen naar verschillende bezwaren. -/
theorem art7_30_duurBewaren : let v : GeweigerdeZaak := { ontvangen := false, verzonden := true }
    { v with bewaringBezwaarlijk := true }.moetOntvangen = true ∧ { v with bewaringBezwaarlijk := true }.moetVerkopen = true ∧ { v with ontvangstBezwaarlijk := true, bewaringBezwaarlijk := true }.moetVerkopen = false ∧ ({ ontvangstBezwaarlijk := true } : GeweigerdeZaak).moetVerkopen = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 7:31: welke specificatie geldt? Die van de koper, of, als hij daarmee in verzuim is, die van de verkoper, die rekening houdt met de behoeften van de koper die hij kent. -/
@[artikel "7:31"]
def art7_31_specificatie {α : Type} (vanKoper vanVerkoper : Option α) (koperInVerzuim metBekendeBehoeften : Bool) : Option α := vanKoper.or (if koperInVerzuim && metBekendeBehoeften then vanVerkoper else none)

/-- **Wie maar niet zegt welke maat hij wil, krijgt de maat die de verkoper kiest**, mits die past bij wat de verkoper weet. -/
theorem art7_31_maat (k v : String) (b : Bool) : art7_31_specificatie none (some v) true true = some v ∧ art7_31_specificatie none (some v) false b = none ∧ art7_31_specificatie none (some v) b false = none ∧ art7_31_specificatie (some k) (some v) b b = some k := by cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Bijzondere gronden om te ontbinden (art. 7:33–7:35) -/

/-- Art. 7:33: het niet in ontvangst nemen op de essentiële dag als tekortkoming van de koper: een termijn die verstrijkt (art. 6:83 onder a), zodat de verkoper volgens art. 6:265 kan ontbinden. -/
@[artikel "7:33"]
def art7_33_tekortkoming (zaak : Object) (dag : Dag) (essentieel : Bool) (inOntvangst : Option Dag) : Tekortkoming :=
  { opeisbaar := dag, nagekomen := inOntvangst, oorzaak := { krachtensWet := true }, gronden := if art3_3_lid2_roerend zaak && essentieel then [.termijn dag] else [] }

/-- **De bruidstaart die op de dag zelf niet wordt opgehaald, mag de bakker aan een ander verkopen.** Was de dag niet essentieel, dan moet hij de klant eerst aanmanen. -/
theorem art7_33_bruidstaart : (art7_33_tekortkoming {} 100 true none).magOntbinden 101 true = true ∧ (art7_33_tekortkoming {} 100 true none).magOntbinden 100 true = false ∧ (art7_33_tekortkoming {} 100 false none).magOntbinden 101 true = false ∧ (art7_33_tekortkoming {} 100 true (some 100)).magOntbinden 101 true = false ∧
    (art7_33_tekortkoming voorbeeldWoning 100 true none).magOntbinden 101 true = false := by decide

/-- Art. 7:34: ontbindt de verkoper geldig omdat de koper de zaak niet in ontvangst neemt en hij daardoor goede grond heeft te vrezen dat hij niet wordt betaald? Dat gaat schriftelijk (art. 3:37); een rechter is niet nodig. -/
@[artikel "7:34"]
def art7_34_ontbonden (nietInOntvangst goedeVrees : Bool) (vorm : Verklaringsvorm) : Bool := nietInOntvangst && goedeVrees && vorm.voldoet true

/-- Een prijsverhoging na het sluiten van een consumentenkoop (art. 7:35). -/
@[artikel "7:35" 1, artikel "7:35" 2]
structure Prijsverhoging where
  gesloten : Dag
  /-- De prijs bij het sluiten, ook als die voorlopig was, onder voorbehoud van wijziging (lid 2). -/
  prijsBijSluiten : Nat
  nieuwePrijs : Nat
  /-- De dag waarop volgens de afspraak wordt afgeleverd. -/
  afleveringBedongen : Dag
  deriving DecidableEq, Repr

/-- Art. 7:35: mag de koper vanwege de verhoging schriftelijk ontbinden? Niet als is afgesproken dat de aflevering meer dan drie maanden na de koop komt. -/
@[artikel "7:35" 1, artikel "7:35" 2]
def Prijsverhoging.magOntbinden (p : Prijsverhoging) (vorm : Verklaringsvorm) : Bool := decide (p.prijsBijSluiten < p.nieuwePrijs) && !decide (maandenLater p.gesloten 3 < p.afleveringBedongen) && vorm.voldoet true

/-- **Wordt de bestelde bank duurder, dan kan de klant ervan af, tenzij er een levertijd van meer dan drie maanden was afgesproken.** Een "voorlopige" prijs telt gewoon mee. Een verhoging binnen drie maanden zonder recht om te ontbinden, staat ook op de zwarte lijst (art. 6:236 onder i). -/
theorem art7_35_bank : let p (a : Datum) : Prijsverhoging := ⟨Datum.nr ⟨2026, 3, 2⟩, 100000, 110000, a.nr⟩
    (p ⟨2026, 6, 2⟩).magOntbinden .schriftelijk = true ∧ (p ⟨2026, 6, 3⟩).magOntbinden .schriftelijk = false ∧ (p ⟨2026, 6, 2⟩).magOntbinden .mondeling = false ∧ { p ⟨2026, 6, 2⟩ with nieuwePrijs := 100000 }.magOntbinden .schriftelijk = false ∧ (ZwartBeding.i_prijsverhoging 2 false).onredelijkBezwarend = true ∧
    art7_34_ontbonden true true .schriftelijk = true ∧ art7_34_ontbonden true true .mondeling = false ∧ art7_34_ontbonden true false .schriftelijk = false ∧ art7_34_ontbonden false true .schriftelijk = false := by decide +kernel

/-! ## Schadevergoeding na ontbinding (art. 7:36–7:38) -/

/-- Wie door de tekortkoming van de ander schade heeft (art. 7:36 en 7:37). -/
@[artikel "7:36" 1, artikel "7:37"]
inductive Koopbenadeelde where
  /-- Hij moet elders duurder kopen. -/
  | koper
  /-- Hij moet elders goedkoper verkopen. -/
  | verkoper
  deriving DecidableEq, Repr

/-- Art. 7:36 lid 1 en 7:37: het nadelige verschil tussen de afgesproken prijs en een andere prijs. -/
@[artikel "7:36" 1, artikel "7:37"]
def Koopbenadeelde.verschil (b : Koopbenadeelde) (prijs andere : Nat) : Nat := match b with
  | .koper => andere - prijs
  | .verkoper => prijs - andere

/-- Art. 7:36 lid 2: welke dagprijs telt: die van de markt waar de koop plaatsvond op de dag van de niet-nakoming, of anders van een markt die haar redelijkerwijs vervangt, waarbij "rekening gehouden" wordt "met verschillen in de kosten van vervoer". `vervoerEigen` en `vervoerVervangend`: wat het vervoer van en naar elke markt kost. Voor de koper maakt duurder vervoer de vervangende markt duurder, voor de verkoper brengt zij dan minder op; is het vervoer goedkoper, dan andersom. -/
@[artikel "7:36" 1, artikel "7:36" 2]
def art7_36_dagprijs (b : Koopbenadeelde) (eigenMarkt : Option Nat) (bezwaarlijk : Bool) (vervangendeMarkt : Option Nat) (vervoerEigen vervoerVervangend : Nat) : Option Nat :=
  if bezwaarlijk || eigenMarkt.isNone then vervangendeMarkt.map fun p => match b with
    | .koper => p + vervoerVervangend - vervoerEigen
    | .verkoper => p + vervoerEigen - vervoerVervangend
  else eigenMarkt

/-- Art. 7:36–7:38: de vergoeding na ontbinding. Een redelijke dekkingskoop geeft het echte verschil, anders telt de dagprijs. Wie meer schade had, krijgt die ook (art. 7:38). -/
@[artikel "7:36" 1, artikel "7:37", artikel "7:38"]
def Koopbenadeelde.vergoeding (b : Koopbenadeelde) (prijs : Nat) (dagprijs dekkingskoop : Option Nat) (dekkingRedelijk : Bool) (werkelijkeSchade : Nat) : Nat :=
  max werkelijkeSchade (match if dekkingRedelijk then dekkingskoop else none with
    | some p => b.verschil prijs p
    | none => dagprijs.elim 0 (b.verschil prijs))

/-- **Levert de verkoper de tarwe van € 200 niet en kost zij die dag € 260, dan krijgt de koper € 60, ook als hij niets anders kocht.** Kocht hij redelijk elders voor € 250, dan € 50. Hogere schade mag hij bewijzen. Daalt de prijs, dan heeft juist de verkoper schade als de koper afhaakt. -/
theorem art7_36_tarwe : Koopbenadeelde.koper.vergoeding 20000 (some 26000) none false 0 = 6000 ∧ Koopbenadeelde.koper.vergoeding 20000 (some 26000) (some 25000) true 0 = 5000 ∧ Koopbenadeelde.koper.vergoeding 20000 (some 26000) (some 40000) false 0 = 6000 ∧ Koopbenadeelde.koper.vergoeding 20000 (some 26000) none false 9000 = 9000 ∧ Koopbenadeelde.koper.vergoeding 20000 none none true 0 = 0 ∧
    Koopbenadeelde.verkoper.vergoeding 20000 (some 15000) none false 0 = 5000 ∧ Koopbenadeelde.verkoper.vergoeding 20000 (some 26000) none false 0 = 0 ∧ Koopbenadeelde.koper.vergoeding 20000 (some 15000) none false 0 = 0 ∧
    art7_36_dagprijs .koper (some 26000) false (some 24000) 500 1500 = some 26000 ∧ art7_36_dagprijs .koper none false (some 24000) 500 1500 = some 25000 ∧ art7_36_dagprijs .verkoper (some 26000) true (some 24000) 500 1500 = some 23000 ∧ art7_36_dagprijs .koper none false none 0 0 = none := by decide

/-- **Ligt de vervangende markt dichterbij, dan telt het voordeel in vervoer ook mee**: voor de koper is de dagprijs dan lager, voor de verkoper hoger. Is het vervoer even duur, dan telt de marktprijs zelf. -/
theorem art7_36_lid2_dichterbij (p v : Nat) (b : Koopbenadeelde) : art7_36_dagprijs .koper none false (some 24000) 1500 500 = some 23000 ∧ art7_36_dagprijs .verkoper none false (some 24000) 1500 500 = some 25000 ∧ art7_36_dagprijs b none false (some p) v v = some p := by
  refine ⟨by decide, by decide, ?_⟩
  cases b <;> simp [art7_36_dagprijs]

/-- **De sommen van art. 7:36 en 7:37 zijn een ondergrens, geen maximum** (art. 7:38): de benadeelde krijgt nooit minder dan het verschil met de dagprijs of met zijn redelijke dekkingskoop, en ook nooit minder dan zijn volle schade volgens art. 6:277. -/
theorem art7_38_minimum (b : Koopbenadeelde) (p n o s x : Nat) (d k : Option Nat) (r : Bool) : b.verschil p x ≤ b.vergoeding p (some x) k false s ∧ b.verschil p x ≤ b.vergoeding p d (some x) true s ∧
    art6_277_vergoeding true n o 0 ≤ b.vergoeding p d k r (art6_277_vergoeding true n o 0) := ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_left _ _⟩

end Wetgeving.BurgerlijkWetboek
