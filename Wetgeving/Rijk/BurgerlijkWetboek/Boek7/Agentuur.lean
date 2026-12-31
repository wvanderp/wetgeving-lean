import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Bemiddeling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.WettelijkeVerdeling

/-!
# Burgerlijk Wetboek Boek 7, titel 7, afdeling 4: de agentuurovereenkomst (art. 7:428 tot en met 7:445)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De handelsagent bemiddelt bij de totstandkoming van overeenkomsten voor een principaal en sluit die eventueel op diens naam en voor diens
rekening (art. 7:428 lid 1). Dit bestand bevat: de stukken en de aansprakelijkheid (7:428 tot en met 7:429), de verplichtingen van de
principaal en de provisie (7:430 tot en met 7:432), de opgave, de beloning en de opzegging (7:433 tot en met 7:437), het einde door overlijden
en de beëindiging zonder reden (7:438 tot en met 7:441), de klantenvergoeding en het concurrentiebeding (7:442 tot en met 7:444) en het dwingend
recht (7:445).

De agentuur is een bemiddelingsovereenkomst (art. 7:425) zonder ondergeschiktheid en met een duur (`art7_428_lid1_is_425_met_duur`).
Open normen ("redelijke termijn", "kennelijke wanverhouding", "dringende reden", "billijk", "onbillijk", "aanmerkelijk", "in aanzienlijk
geringere mate") zijn invoer. Bedragen zijn in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De agentuurovereenkomst en de stukken (art. 7:428) -/

/-- Art. 7:428 lid 1: de agentuurovereenkomst is een overeenkomst waarbij de handelsagent "bemiddeling te verlenen" bij de totstandkoming van
overeenkomsten, "voor een bepaalde of een onbepaalde tijd", "tegen beloning" en "zonder aan deze ondergeschikt te zijn". Een losse klus zonder
duur is dus geen agentuur. Ondergeschikt is hier "in dienst" (zie 7:610; lezing, zie README).
`bemiddelingBijTotstandkoming`: die werkzaamheid is de inhoud van de prestatie (invoer). Het sluiten op naam en voor rekening van de principaal is
"eventueel" en geen eis. -/
@[artikel "7:428" 1]
def art7_428_lid1_agentuur (c : Contract) (bemiddelingBijTotstandkoming : Bool) : Bool :=
  art7_425_bemiddeling c bemiddelingBijTotstandkoming &&
    (match c.prestatie with
    | .werk _ inDienst duur => !inDienst && duur != .geen
    | _ => false)

/-- **Een agentuur is precies een bemiddelingsovereenkomst van 7:425 die niet in dienst is en een duur heeft, bepaald of onbepaald.** Wie één keer
bemiddelt, zoals een makelaar bij één huis, is dus geen handelsagent. -/
theorem art7_428_lid1_is_425_met_duur : ∀ (s : Werksoort) (d : Bool) (z : Werkduur) (t : Tegenprestatie) (b : Bool),
    art7_428_lid1_agentuur ⟨.werk s d z, t⟩ b = (art7_425_bemiddeling ⟨.werk s d z, t⟩ b && !d && (z == .bepaald || z == .onbepaald)) := by
  intro s d z t b
  cases s <;> cases d <;> cases z <;> cases t <;> cases b <;> decide

/-- Art. 7:428 lid 2: deze afdeling is niet van toepassing op een agentuurovereenkomst waarop de Wet op het financieel toezicht van toepassing is. -/
@[artikel "7:428" 2]
def art7_428_lid2_afdelingGeldt (agentuur wftVanToepassing : Bool) : Bool := agentuur && !wftVanToepassing

vereist WetOpHetFinancieelToezicht voor art7_428_lid2_afdelingGeldt omdat "7:428 lid 2: of de Wet op het financieel toezicht op de agentuurovereenkomst van toepassing is"

/-- Art. 7:428 lid 3: ieder der partijen is verplicht de wederpartij op haar verzoek een ondertekend geschrift te verschaffen dat de dan geldende
inhoud van de agentuurovereenkomst weergeeft. Is er verzocht, dan moet het geschrift er zijn, ondertekend en met die inhoud. -/
@[artikel "7:428" 3]
def art7_428_lid3_geschrift (verzoekGedaan geschriftVerstrekt ondertekend inhoudDanGeldend : Bool) : Bool :=
  !verzoekGedaan || (geschriftVerstrekt && ondertekend && inhoudDanGeldend)

/-- **Getalvoorbeelden van 7:428 lid 1: een agent zonder ondergeschiktheid die tegen loon bemiddelt, heeft een agentuur en geen arbeidsovereenkomst; een
agent in dienst niet. De algemene koppeling met 7:425 staat in `art7_428_lid1_is_425_met_duur`.** -/
theorem art7_428_voorbeelden : art7_428_lid1_agentuur ⟨.werk .dienst false .bepaald, .geld⟩ true = true ∧
    art7_428_lid1_agentuur ⟨.werk .dienst true .bepaald, .geld⟩ true = false ∧
    art7_428_lid1_agentuur ⟨.werk .dienst false .bepaald, .geen⟩ true = false ∧
    art7_428_lid1_agentuur ⟨.werk .dienst false .bepaald, .geld⟩ false = false ∧
    art7_610_arbeidsovereenkomst ⟨.werk .dienst true .bepaald, .geld⟩ = true ∧
    art7_610_arbeidsovereenkomst ⟨.werk .dienst false .bepaald, .geld⟩ = false ∧
    art7_428_lid2_afdelingGeldt true false = true ∧ art7_428_lid2_afdelingGeldt true true = false ∧
    art7_428_lid3_geschrift true true true true = true ∧ art7_428_lid3_geschrift true true false true = false ∧
    art7_428_lid3_geschrift false false false false = true ∧
    art7_428_lid1_agentuur ⟨.zaakGeven, .geld⟩ true = false ∧ art7_428_lid1_agentuur ⟨.werk .stoffelijkWerk false .bepaald, .geld⟩ true = false := by decide

/-! ## Aansprakelijkheid van de handelsagent (art. 7:429) -/

/-- Art. 7:429 lid 1: de handelsagent kan zich voor verplichtingen die voor derden uit een door hem bemiddelde of afgesloten overeenkomst
voortvloeien, "uitsluitend schriftelijk" aansprakelijk stellen. `zichAansprakelijkStellend`: hij wil dat. -/
@[artikel "7:429" 1]
def art7_429_lid1_aansprakelijk (zichAansprakelijkStellend schriftelijk : Bool) : Bool := zichAansprakelijkStellend && schriftelijk

/-- Wat een delcredere-beding van de handelsagent inhoudt (art. 7:429 lid 2). `schriftelijkAnders`: er is schriftelijk iets anders
afgesproken; de omvang daarvan is hier niet gemodelleerd. -/
inductive Delcredere where
  | geenBeding
  | gegoedheidAlleen
  | schriftelijkAnders
  deriving DecidableEq, Repr

/-- Art. 7:429 lid 2: tenzij schriftelijk anders is overeengekomen, is de handelsagent krachtens een beding van delcredere slechts aansprakelijk
voor de gegoedheid van de derde. -/
@[artikel "7:429" 2]
def art7_429_lid2_omvang (delcredereBeding schriftelijkAnders : Bool) : Delcredere :=
  if !delcredereBeding then .geenBeding else if schriftelijkAnders then .schriftelijkAnders else .gegoedheidAlleen

/-- Art. 7:429 lid 3: de handelsagent kan zich niet aansprakelijk stellen tot een hoger bedrag dan de overeengekomen provisie, tenzij het beding
betrekking heeft op een bepaalde overeenkomst of op overeenkomsten die hij zelf in naam van de principaal sluit. `aansprakelijkVoorgesteld`:
het bedrag waarvoor hij zich aansprakelijk stelt. -/
@[artikel "7:429" 3]
def art7_429_lid3_maximum (aansprakelijkVoorgesteld provisie : Nat) (bepaaldeOvereenkomstOfInNaamVanPrincipaal : Bool) : Nat :=
  if bepaaldeOvereenkomstOfInNaamVanPrincipaal then aansprakelijkVoorgesteld else min aansprakelijkVoorgesteld provisie

/-- Art. 7:429 lid 4: bij een kennelijke wanverhouding tussen het risico van de handelsagent en de bedongen provisie, kan de rechter het bedrag
waarvoor hij aansprakelijk is matigen, voor zover dat de provisie te boven gaat. Het deel tot de provisie blijft staan. `overschotNaMatiging`: wat
de rechter van het deel boven de provisie laat (invoer). Zonder wanverhouding of zonder deel boven de provisie verandert er niets. -/
@[artikel "7:429" 4]
def art7_429_lid4_matiging (kennelijkeWanverhouding : Bool) (bedrag provisie overschotNaMatiging : Nat) : Nat :=
  if kennelijkeWanverhouding && provisie < bedrag then provisie + min (bedrag - provisie) overschotNaMatiging else bedrag

/-- **Getalvoorbeelden van 7:429 lid 1 tot en met 4. De algemene grenzen staan in `art7_429_lid3_begrensd`, `art7_429_lid3_uitzondering` en
`art7_429_lid4_grenzen`.** -/
theorem art7_429_voorbeelden :art7_429_lid1_aansprakelijk true false = false ∧ art7_429_lid1_aansprakelijk true true = true ∧
    art7_429_lid2_omvang true false = .gegoedheidAlleen ∧ art7_429_lid2_omvang true true = .schriftelijkAnders ∧
    art7_429_lid2_omvang false true = .geenBeding ∧
    art7_429_lid3_maximum 50000 20000 false = 20000 ∧ art7_429_lid3_maximum 50000 20000 true = 50000 ∧
    art7_429_lid3_maximum 10000 20000 false = 10000 ∧
    art7_429_lid4_matiging true 50000 20000 25000 = 45000 ∧ art7_429_lid4_matiging true 50000 20000 60000 = 50000 ∧
    art7_429_lid4_matiging false 50000 20000 25000 = 50000 ∧ art7_429_lid4_matiging true 15000 20000 0 = 15000 ∧
    art7_429_lid4_matiging true 50000 20000 0 = 20000 := by decide

/-- **Zonder de uitzondering van lid 3 is de aansprakelijkheid nooit hoger dan de provisie, bij elk bedrag.** -/
theorem art7_429_lid3_begrensd (voorgesteld provisie : Nat) : art7_429_lid3_maximum voorgesteld provisie false ≤ provisie := by
  unfold art7_429_lid3_maximum
  simp only [Bool.false_eq_true, ite_false]
  exact Nat.min_le_right _ _

/-- **Met de uitzondering van lid 3 (een bepaalde overeenkomst, of overeenkomsten die hij in naam van de principaal sluit) geldt het voorgestelde
bedrag, bij elk bedrag.** -/
theorem art7_429_lid3_uitzondering (voorgesteld provisie : Nat) : art7_429_lid3_maximum voorgesteld provisie true = voorgesteld := rfl

/-- **De rechter matigt alleen het deel boven de provisie: het bedrag blijft tussen de provisie en het oorspronkelijke bedrag, bij elk bedrag, als de
provisie niet hoger is dan het bedrag.** -/
theorem art7_429_lid4_grenzen (kennelijk : Bool) (b p o : Nat) (h : p ≤ b) :
    p ≤ art7_429_lid4_matiging kennelijk b p o ∧ art7_429_lid4_matiging kennelijk b p o ≤ b := by
  unfold art7_429_lid4_matiging
  split <;> omega

/-! ## Verplichtingen van de principaal (art. 7:430) -/

/-- Art. 7:430 lid 1: de principaal doet alles wat in de gegeven omstandigheden van zijn kant nodig is om de handelsagent in staat te stellen
zijn werkzaamheden te verrichten. `nodigInDeOmstandigheden`: invoer. -/
@[artikel "7:430" 1]
def art7_430_lid1_medewerking (nodigInDeOmstandigheden gedaan : Bool) : Bool := !nodigInDeOmstandigheden || gedaan

/-- Art. 7:430 lid 2: de principaal stelt het nodige documentatiemateriaal ter beschikking, "en" verschaft alle inlichtingen die voor de uitvoering nodig zijn. Dat zijn twee plichten. -/
@[artikel "7:430" 2]
def art7_430_lid2_documentatie (documentatieNodig documentatieVerstrekt inlichtingenNodig inlichtingenVerschaft : Bool) : Bool :=
  (!documentatieNodig || documentatieVerstrekt) && (!inlichtingenNodig || inlichtingenVerschaft)

/-- Art. 7:430 lid 3: voorziet de principaal dat in een uitgesproken geringere mate dan de handelsagent mocht verwachten overeenkomsten zullen of
mogen worden afgesloten, dan waarschuwt hij die onverwijld. -/
@[artikel "7:430" 3]
def art7_430_lid3_waarschuwing (voorziet uitgesprokenGeringereMate gewaarschuwdOnverwijld : Bool) : Bool :=
  !(voorziet && uitgesprokenGeringereMate) || gewaarschuwdOnverwijld

/-- Art. 7:430 lid 4: de principaal stelt de handelsagent binnen een redelijke termijn op de hoogte van zijn aanvaarding of weigering van een aangebrachte overeenkomst (`beslissingTijdigGemeld`), en ook van de
niet-uitvoering, als het zover komt (`nietUitgevoerd`, `nietUitvoeringTijdigGemeld`). De redelijke termijn is invoer. -/
@[artikel "7:430" 4]
def art7_430_lid4_mededeling (aangebracht beslissingTijdigGemeld nietUitgevoerd nietUitvoeringTijdigGemeld : Bool) : Bool :=
  !aangebracht || (beslissingTijdigGemeld && (!nietUitgevoerd || nietUitvoeringTijdigGemeld))

/-- **Een principaal die de agent niet waarschuwt, of die niet op tijd meldt dat hij een aangebrachte overeenkomst weigert of later niet uitvoert, schiet tekort.** -/
theorem art7_430_voorbeelden : art7_430_lid1_medewerking true false = false ∧ art7_430_lid1_medewerking false false = true ∧
    art7_430_lid2_documentatie true false true true = false ∧ art7_430_lid2_documentatie true true true false = false ∧
    art7_430_lid2_documentatie true true true true = true ∧ art7_430_lid2_documentatie false false false false = true ∧
    art7_430_lid3_waarschuwing true true false = false ∧ art7_430_lid3_waarschuwing true true true = true ∧
    art7_430_lid3_waarschuwing false true false = true ∧
    art7_430_lid3_waarschuwing true false false = true ∧
    art7_430_lid4_mededeling true false false false = false ∧ art7_430_lid4_mededeling true true false false = true ∧
    art7_430_lid4_mededeling true true true false = false ∧ art7_430_lid4_mededeling true true true true = true ∧
    art7_430_lid4_mededeling false false false false = true := by decide

/-! ## De provisie (art. 7:431 en 7:432) -/

/-- De band tussen de handelsagent en een overeenkomst (art. 7:431 lid 1 onder a, b en c). -/
@[artikel "7:431" 1]
structure Provisiegrond where
  /-- a: de overeenkomst kwam door zijn tussenkomst tot stand. -/
  tussenkomst : Bool := false
  /-- b: zij is met iemand die hij al eerder voor een dergelijke overeenkomst had aangebracht. -/
  eerderAangebracht : Bool := false
  /-- c: zij is met iemand uit de klantenkring of het gebied dat hem is toegewezen. -/
  klantenkringOfGebied : Bool := false
  /-- c, slot: uitdrukkelijk is overeengekomen dat hij daar niet het alleenrecht heeft. -/
  geenAlleenrecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:431 lid 1 onder a, b en c: één van de drie is genoeg. -/
@[artikel "7:431" 1]
def Provisiegrond.vervuld (g : Provisiegrond) : Bool := g.tussenkomst || g.eerderAangebracht || (g.klantenkringOfGebied && !g.geenAlleenrecht)

/-- Art. 7:431 lid 1: de handelsagent heeft recht op provisie voor de overeenkomsten die tijdens de duur van de agentuurovereenkomst tot stand zijn
gekomen, op een van de gronden a, b en c. -/
@[artikel "7:431" 1]
def art7_431_lid1_recht (tijdensDuur : Bool) (g : Provisiegrond) : Bool := tijdensDuur && g.vervuld

/-- Art. 7:431 lid 2: provisie voor overeenkomsten die na het einde tot stand komen, (a) als ze hoofdzakelijk aan zijn werkzaamheden tijdens de duur
zijn te danken en binnen een redelijke termijn na het einde zijn afgesloten, of (b) als hij of de principaal de bestelling voor het einde heeft
ontvangen, "overeenkomstig de voorwaarden bepaald in het eerste lid" (`g`). -/
@[artikel "7:431" 2]
def art7_431_lid2_naEinde (naEindeTotStand hoofdzakelijkDankzijWerkzaamheden binnenRedelijkeTermijn bestellingVoorEinde : Bool) (g : Provisiegrond) : Bool :=
  naEindeTotStand && ((hoofdzakelijkDankzijWerkzaamheden && binnenRedelijkeTermijn) || (bestellingVoorEinde && g.vervuld))

/-- Art. 7:431 lid 3: geen provisie als die krachtens lid 2 aan zijn voorganger is verschuldigd, tenzij uit de omstandigheden voortvloeit dat het
billijk is de provisie tussen hen te verdelen. `eigenRecht`: het recht dat hij zelf uit lid 1 of lid 2 heeft; `voorganger`: diens recht volgens `art7_431_lid2_naEinde`; `billijkVerdeeld`: invoer. -/
@[artikel "7:431" 3]
def art7_431_lid3_recht (eigenRecht voorganger billijkVerdeeld : Bool) : Bool := eigenRecht && (!voorganger || billijkVerdeeld)

/-- Art. 7:432 lid 1: heeft de rol van de handelsagent zich beperkt tot bemiddeling bij de totstandkoming, dan wordt de order die hij aan de
principaal heeft doen toekomen, voor het recht op provisie geacht aanvaard te zijn, tenzij de principaal binnen de redelijke termijn van art. 7:430
lid 4 weigert of een voorbehoud maakt. `reactie`: de dag waarop hij dat meedeelde (`none`: niet); `uiterlijk`: de laatste dag van de termijn (zie `art7_432_lid1_uiterlijk`).
Op dag `op` staat de aanvaarding pas vast als de termijn voorbij is. -/
@[artikel "7:432" 1]
def art7_432_lid1_geachtAanvaard (rolBeperktTotBemiddeling : Bool) (reactie : Option Dag) (uiterlijk op : Dag) : Bool :=
  rolBeperktTotBemiddeling && decide (uiterlijk < op) && !reactie.any (decide <| · ≤ uiterlijk)

/-- Art. 7:432 lid 1, slot: de termijn is de in de agentuurovereenkomst bepaalde termijn (`overeengekomen`, invoer als dag), en bij gebreke daarvan
een maand vanaf het tijdstip waarop de order is medegedeeld. -/
@[artikel "7:432" 1]
def art7_432_lid1_uiterlijk (orderMedegedeeld : Dag) (overeengekomen : Option Dag) : Dag :=
  overeengekomen.getD (maandenLater orderMedegedeeld 1)

/-- Art. 7:432 lid 2: het beding dat het recht op provisie doet afhangen van de uitvoering van de overeenkomst, moet uitdrukkelijk zijn gemaakt. -/
@[artikel "7:432" 2]
def art7_432_lid2_uitdrukkelijk (uitvoeringsbeding uitdrukkelijkGemaakt : Bool) : Bool := !uitvoeringsbeding || uitdrukkelijkGemaakt

/-- Art. 7:432 lid 3: is het beding van lid 2 gemaakt, dan ontstaat het recht op provisie uiterlijk wanneer de derde zijn deel van de overeenkomst
heeft uitgevoerd, of had moeten doen als de principaal zijn deel had uitgevoerd. Deze regel is de eis: is het beding er en is de derde zover,
dan bestaat het recht (`rechtBestaat`). -/
@[artikel "7:432" 3]
def art7_432_lid3_uiterlijk (uitvoeringsbeding derdeKlaar rechtBestaat : Bool) : Bool :=
  !(uitvoeringsbeding && derdeKlaar) || rechtBestaat

/-- **Een principaal die zwijgt, of pas na de uiterste dag weigert, zit voor de provisie aan de order vast.** Weigert hij op of vóór die dag, dan niet. -/
theorem art7_432_lid1_te_laat (reactieDag uiterlijk op : Dag) (h : uiterlijk < op) : art7_432_lid1_geachtAanvaard true none uiterlijk op = true ∧
    (uiterlijk < reactieDag → art7_432_lid1_geachtAanvaard true (some reactieDag) uiterlijk op = true) ∧
    (reactieDag ≤ uiterlijk → art7_432_lid1_geachtAanvaard true (some reactieDag) uiterlijk op = false) ∧
    art7_432_lid1_geachtAanvaard false none uiterlijk op = false := by
  refine ⟨by simp [art7_432_lid1_geachtAanvaard, h], fun h2 => ?_, fun h2 => ?_, by simp [art7_432_lid1_geachtAanvaard]⟩
  · simp [art7_432_lid1_geachtAanvaard, h, Nat.not_le.mpr h2]
  · simp [art7_432_lid1_geachtAanvaard, h2]

/-- **Zolang de termijn loopt, is er nog niets aanvaard, ook niet op de laatste dag.** -/
theorem art7_432_lid1_termijnLoopt (rol : Bool) (reactie : Option Dag) (uiterlijk op : Dag) (h : op ≤ uiterlijk) :
    art7_432_lid1_geachtAanvaard rol reactie uiterlijk op = false := by simp [art7_432_lid1_geachtAanvaard, Nat.not_lt.mpr h]

/-- **Een beding op de uitvoering moet uitdrukkelijk zijn; bij een gemaakt beding bestaat het recht zodra de derde klaar is.** -/
theorem art7_432_voorbeelden : art7_432_lid2_uitdrukkelijk true false = false ∧ art7_432_lid2_uitdrukkelijk true true = true ∧
    art7_432_lid3_uiterlijk true true false = false ∧ art7_432_lid3_uiterlijk true true true = true ∧
    art7_432_lid3_uiterlijk true false false = true ∧ art7_432_lid3_uiterlijk false true false = true ∧
    art7_432_lid1_uiterlijk (Datum.nr ⟨2027, 1, 31⟩) none = Datum.nr ⟨2027, 2, 28⟩ ∧
    art7_432_lid1_uiterlijk (Datum.nr ⟨2027, 1, 31⟩) (some 100) = 100 := by decide +kernel

/-- **Provisie tijdens de duur volgt uit tussenkomst, eerder aanbrengen of het eigen gebied (tenzij uitdrukkelijk zonder alleenrecht); na het einde alleen bij
werk of een bestelling van vóór het einde.** -/
theorem art7_431_voorbeelden : let c : Provisiegrond := { klantenkringOfGebied := true }
    art7_431_lid1_recht true { tussenkomst := true } = true ∧ art7_431_lid1_recht true { eerderAangebracht := true } = true ∧ art7_431_lid1_recht true c = true ∧
    art7_431_lid1_recht true { c with geenAlleenrecht := true } = false ∧ art7_431_lid1_recht true {} = false ∧ art7_431_lid1_recht false { tussenkomst := true } = false ∧
    art7_431_lid2_naEinde true true true false {} = true ∧ art7_431_lid2_naEinde true false false true c = true ∧
    art7_431_lid2_naEinde true false false true {} = false ∧ art7_431_lid2_naEinde false true true true c = false ∧
    art7_431_lid2_naEinde true true false false c = false ∧ art7_431_lid2_naEinde true false true false c = false := by decide

/-- **Een nieuwe agent krijgt provisie voor de orders in zijn tijd die onder lid 1 vallen, tenzij zijn voorganger er nog recht op heeft; dan alleen als delen billijk is.** Zijn eigen recht komt uit lid 1, dat van de voorganger uit lid 2. -/
theorem art7_431_lid3_opvolger (g : Provisiegrond) (hg : g.vervuld = true) (b : Bool) :
    art7_431_lid3_recht (art7_431_lid1_recht true g) (art7_431_lid2_naEinde true false false false {}) b = true ∧
    art7_431_lid3_recht (art7_431_lid1_recht true g) (art7_431_lid2_naEinde true true true false {}) b = b ∧
    art7_431_lid3_recht (art7_431_lid1_recht false g) false b = false := by
  cases b <;> simp [art7_431_lid3_recht, art7_431_lid1_recht, art7_431_lid2_naEinde, hg]

/-! ## De opgave en de inzage (art. 7:433 en 7:434) -/

/-- De laatste dag van de kalendermaand waarin dag `d` valt. Rekenhulp; de tekst kent de kalender niet anders. -/
def kalendermaandEinde (d : Dag) : Dag :=
  let x := Kalender.datumVan d
  Datum.nr ⟨x.jaar, x.maand, Kalender.maandLengte x.jaar x.maand⟩

/-- Art. 7:433 lid 1: de opgave van de over een maand verschuldigde provisie geschiedt schriftelijk. Partijen kunnen schriftelijk twee- of
driemaandelijks overeenkomen. `schriftelijkAfgesproken`: dat is gebeurd. -/
@[artikel "7:433" 1]
def art7_433_lid1_periodeGeldig (periodeMaanden : Nat) (schriftelijkAfgesproken : Bool) : Bool :=
  periodeMaanden == 1 || (schriftelijkAfgesproken && (periodeMaanden == 2 || periodeMaanden == 3))

/-- Art. 7:433 lid 1, deadline: de opgave moet worden verstrekt voor het einde van de volgende maand. `periodeEindigt`: de dag waarop de periode
eindigt. Lezing: voor de twee- en driemaandelijkse opgave geldt dezelfde deadline, na het einde van de periode (zie README). -/
@[artikel "7:433" 1]
def art7_433_lid1_uiterlijk (periodeEindigt : Dag) : Dag := kalendermaandEinde (maandenLater periodeEindigt 1)

/-- Art. 7:433 lid 1: voldoet de opgave? Zij is schriftelijk, vermeldt de gegevens waarop de berekening berust, en is op tijd (`art7_433_lid1_tijdig`). -/
@[artikel "7:433" 1]
def art7_433_lid1_opgave (schriftelijk metGegevensBerekening tijdig : Bool) : Bool := schriftelijk && metGegevensBerekening && tijdig

/-- Art. 7:433 lid 1: de opgave is tijdig als zij op of vóór de deadline is verstrekt. -/
@[artikel "7:433" 1]
def art7_433_lid1_tijdig (opgaveDag periodeEindigt : Dag) : Bool := opgaveDag ≤ art7_433_lid1_uiterlijk periodeEindigt

/-- Wat de handelsagent met de bewijsstukken wil (art. 7:433 lid 2). -/
@[artikel "7:433" 2]
inductive Stukkenverzoek where
  | inzage
  | afgifte
  deriving DecidableEq, Repr

/-- Art. 7:433 lid 2: de handelsagent kan inzage verlangen van de nodige bewijsstukken, "echter zonder afgifte te kunnen verlangen". Vraagt hij beide, dan houdt hij het recht op inzage. -/
@[artikel "7:433" 2]
def Stukkenverzoek.toewijsbaar : Stukkenverzoek → Bool
  | .inzage => true
  | .afgifte => false

/-- Art. 7:433 lid 2, deskundige: hij kan zich op zijn kosten laten bijstaan door een deskundige die de principaal aanvaardt, of, bij afwijzing,
die de voorzieningenrechter op zijn verzoek benoemt. -/
@[artikel "7:433" 2]
def art7_433_lid2_deskundige (aanvaardDoorPrincipaal afgewezen benoemdDoorVoorzieningenrechter : Bool) : Bool :=
  aanvaardDoorPrincipaal || (afgewezen && benoemdDoorVoorzieningenrechter)

/-- Wie de bewijsstukken mag inzien (art. 7:433 lid 2 en 3). -/
@[artikel "7:433" 3]
inductive Inzagegerechtigde where
  | handelsagent
  | derde
  /-- Aangewezen door de voorzieningenrechter. -/
  | plaatsvervanger
  deriving DecidableEq, Repr

/-- Art. 7:433 lid 3: partijen kunnen schriftelijk afspreken dat de inzage geschiedt aan een derde, in plaats van aan de handelsagent. Vervult die zijn taak niet, dan wijst de
voorzieningenrechter een plaatsvervanger aan. -/
@[artikel "7:433" 3]
def art7_433_lid3_inzageAan (derdeAfgesproken schriftelijk derdeVervultTaak : Bool) : Inzagegerechtigde :=
  if derdeAfgesproken && schriftelijk then (if derdeVervultTaak then .derde else .plaatsvervanger) else .handelsagent

/-- Art. 7:433 lid 4: de overlegging geschiedt onder geheimhouding door de handelsagent en door de deskundige of derde van lid 2 en 3. Die laatsten
zijn niet gebonden tegenover de handelsagent voor een gegeven uit lid 1. Het resultaat is `true` als er geheimhouding is ten opzichte van die
ontvanger. Voor de handelsagent zelf is die er altijd (`deskundigeOfDerde` false). -/
@[artikel "7:433" 4]
def art7_433_lid4_geheimhouding (deskundigeOfDerde tegenoverHandelsagent gegevenUitLid1 : Bool) : Bool :=
  !(deskundigeOfDerde && tegenoverHandelsagent && gegevenUitLid1)

/-- Art. 7:434: de provisie wordt uiterlijk opeisbaar op het tijdstip waarop de opgave moet worden verstrekt. `opeisbaarVanaf`: het tijdstip van
opeisbaarheid. -/
@[artikel "7:434"]
def art7_434_opeisbaar (opgaveUiterlijk opeisbaarVanaf : Dag) : Bool := opeisbaarVanaf ≤ opgaveUiterlijk

/-- **Getalvoorbeelden van de deadline van 7:433 lid 1: na een periode die op 31 januari 2027 eindigt, is de opgave uiterlijk 28 februari 2027 (geen
schrikkeljaar); na 31 december 2027 is dat 31 januari 2028; na 30 november 2027 31 december 2027. Ook de opgave op de deadline is tijdig, de dag erna
niet. `art7_433_lid1_uiterlijk` rekent de kalendermaand uit; de algemene regel staat in die definitie.** -/
theorem art7_433_kalender : art7_433_lid1_uiterlijk (Datum.nr ⟨2027, 1, 31⟩) = Datum.nr ⟨2027, 2, 28⟩ ∧
    art7_433_lid1_uiterlijk (Datum.nr ⟨2027, 12, 31⟩) = Datum.nr ⟨2028, 1, 31⟩ ∧
    art7_433_lid1_uiterlijk (Datum.nr ⟨2027, 11, 30⟩) = Datum.nr ⟨2027, 12, 31⟩ ∧
    art7_433_lid1_uiterlijk (Datum.nr ⟨2027, 4, 30⟩) = Datum.nr ⟨2027, 5, 31⟩ ∧
    art7_433_lid1_tijdig (Datum.nr ⟨2027, 2, 28⟩) (Datum.nr ⟨2027, 1, 31⟩) = true ∧
    art7_433_lid1_tijdig (Datum.nr ⟨2027, 3, 1⟩) (Datum.nr ⟨2027, 1, 31⟩) = false ∧
    art7_434_opeisbaar (art7_433_lid1_uiterlijk (Datum.nr ⟨2027, 1, 31⟩)) (Datum.nr ⟨2027, 2, 28⟩) = true ∧
    art7_434_opeisbaar (art7_433_lid1_uiterlijk (Datum.nr ⟨2027, 1, 31⟩)) (Datum.nr ⟨2027, 3, 1⟩) = false := by decide +kernel

/-- **Alleen één, twee of drie maanden zijn een geldige opgaveperiode; de twee en drie maanden alleen bij schriftelijke afspraak. Inzage ja, afgifte
nee. Een schriftelijk afgesproken derde ziet de stukken in plaats van de agent, en wordt vervangen als hij zijn taak niet vervult. Geheimhouding geldt ook voor de deskundige, behalve tegenover de handelsagent bij
zijn eigen provisiegegevens.** -/
theorem art7_433_voorbeelden : art7_433_lid1_periodeGeldig 1 false = true ∧ art7_433_lid1_periodeGeldig 2 false = false ∧
    art7_433_lid1_periodeGeldig 2 true = true ∧ art7_433_lid1_periodeGeldig 4 true = false ∧
    art7_433_lid1_periodeGeldig 3 true = true ∧
    art7_433_lid1_opgave true true true = true ∧ art7_433_lid1_opgave false true true = false ∧ art7_433_lid1_opgave true false true = false ∧
    art7_433_lid1_opgave true true false = false ∧
    Stukkenverzoek.inzage.toewijsbaar = true ∧ Stukkenverzoek.afgifte.toewijsbaar = false ∧
    art7_433_lid2_deskundige true false false = true ∧ art7_433_lid2_deskundige false true true = true ∧
    art7_433_lid2_deskundige false true false = false ∧ art7_433_lid2_deskundige false false true = false ∧
    art7_433_lid3_inzageAan true true true = .derde ∧ art7_433_lid3_inzageAan true true false = .plaatsvervanger ∧
    art7_433_lid3_inzageAan true false false = .handelsagent ∧ art7_433_lid3_inzageAan false true true = .handelsagent ∧
    art7_433_lid4_geheimhouding true true true = false ∧ art7_433_lid4_geheimhouding true true false = true ∧ art7_433_lid4_geheimhouding true false true = true ∧
    art7_433_lid4_geheimhouding false true true = true := by decide

/-! ## De beloning bij niet-gebruik (art. 7:435) en de duur (art. 7:436 en 7:437) -/

/-- Art. 7:435 lid 1: de handelsagent heeft recht op een beloning als hij bereid is zijn verplichtingen na te komen of ze al is nagekomen, maar de
principaal van zijn diensten geen of aanzienlijk minder gebruik maakt dan normaal mag worden verwacht, tenzij dat voortvloeit uit omstandigheden die
redelijkerwijs niet voor rekening van de principaal komen. -/
@[artikel "7:435" 1]
def art7_435_lid1_beloning (bereidOfNagekomen geringerGebruik buitenRekeningPrincipaal : Bool) : Bool :=
  bereidOfNagekomen && geringerGebruik && !buitenRekeningPrincipaal

/-- Art. 7:435 lid 2: bij de beloning wordt rekening gehouden met de in de voorafgaande tijd verdiende provisie en met "alle andere ter zake in acht te nemen factoren". De onkosten die de handelsagent
bespaart, zijn daarvan een voorbeeld ("zoals"). De tekst geeft geen formule; het bedrag is invoer. -/
@[artikel "7:435" 2]
def art7_435_lid2_factoren (verdiendeProvisieMeegewogen alleAndereFactorenMeegewogen : Bool) : Bool :=
  verdiendeProvisieMeegewogen && alleAndereFactorenMeegewogen

/-- **Een agent die klaarstaat maar niet wordt gebruikt, heeft recht op een beloning, tenzij dat redelijkerwijs niet voor rekening van de principaal komt.** -/
theorem art7_435_voorbeelden : art7_435_lid1_beloning true true false = true ∧ art7_435_lid1_beloning true true true = false ∧
    art7_435_lid1_beloning true false false = false ∧ art7_435_lid1_beloning false true false = false ∧
    art7_435_lid2_factoren true true = true ∧ art7_435_lid2_factoren true false = false ∧ art7_435_lid2_factoren false true = false := by decide

/-- Art. 7:436: een agentuurovereenkomst die na het verstrijken van de termijn door beide partijen wordt voortgezet, bindt partijen voor onbepaalde
tijd op dezelfde voorwaarden. -/
@[artikel "7:436"]
def art7_436_onbepaald (verstreken doorBeideVoortgezet : Bool) : Bool := verstreken && doorBeideVoortgezet

/-- Art. 7:437 lid 1: is de overeenkomst voor onbepaalde tijd aangegaan, of voor bepaalde tijd met recht van tussentijdse opzegging, dan is ieder
bevoegd haar te doen eindigen met inachtneming van de termijn. -/
@[artikel "7:437" 1]
def art7_437_lid1_bevoegd (onbepaaldeTijd tussentijdsOpzegRecht : Bool) : Bool := onbepaaldeTijd || tussentijdsOpzegRecht

/-- Art. 7:437 lid 1, termijn in maanden: de overeengekomen termijn; anders vier maanden, "vermeerderd met een maand na drie jaren looptijd van de overeenkomst en met twee maanden na zes jaren": dus vier, vijf of
zes maanden. Elke vermeerdering hoort bij de vier maanden. `looptijdJaren`: de volle jaren van de overeenkomst op het moment van opzegging. -/
@[artikel "7:437" 1]
def art7_437_lid1_termijnMaanden (overeengekomen : Option Nat) (looptijdJaren : Nat) : Nat :=
  overeengekomen.getD (4 + (if 6 ≤ looptijdJaren then 2 else if 3 ≤ looptijdJaren then 1 else 0))

/-- Art. 7:437 lid 2, eerste zin: de termijn van opzegging is niet korter dan een maand in het eerste jaar, twee maanden in het tweede en drie maanden
in de volgende jaren. `jaarVanOpzegging`: het jaar van de overeenkomst waarin de opzegging wordt gedaan (1 is het eerste jaar; lezing, zie README). -/
@[artikel "7:437" 2]
def art7_437_lid2_minimum (jaarVanOpzegging termijnMaanden : Nat) : Bool :=
  (if jaarVanOpzegging ≤ 1 then 1 else if jaarVanOpzegging = 2 then 2 else 3) ≤ termijnMaanden

/-- Art. 7:437 lid 2: zijn deze overeengekomen termijnen toegestaan? Geen van beide is korter dan het minimum, en een langere termijn mag voor de principaal niet korter zijn dan voor de handelsagent. Is de termijn van
de agent langer dan die van de principaal, dan is zij vanzelf ook langer dan het minimum. -/
@[artikel "7:437" 2]
def art7_437_lid2_toegestaan (jaarVanOpzegging principaalMaanden handelsagentMaanden : Nat) : Bool :=
  art7_437_lid2_minimum jaarVanOpzegging principaalMaanden && art7_437_lid2_minimum jaarVanOpzegging handelsagentMaanden &&
    decide (handelsagentMaanden ≤ principaalMaanden)

/-- Art. 7:437 lid 3: opzegging behoort plaats te vinden tegen het einde van een kalendermaand. `eindDag`: de dag waarop de overeenkomst door de opzegging eindigt; het
resultaat is `true` als dat de laatste dag van een kalendermaand is. -/
@[artikel "7:437" 3]
def art7_437_lid3_eindeKalendermaand (eindDag : Dag) : Bool := kalendermaandEinde eindDag == eindDag

/-- **Een overeenkomst voor onbepaalde tijd is opzegbaar; de termijn is zonder afspraak vier maanden, na drie jaar vijf en na zes jaar zes. De principaal mag nooit sneller af dan de agent. Bij
voortzetting na het verstrijken van de termijn is de overeenkomst onbepaald.** -/
theorem art7_437_voorbeelden : art7_437_lid1_bevoegd true false = true ∧ art7_437_lid1_bevoegd false false = false ∧ art7_437_lid1_bevoegd false true = true ∧
    art7_437_lid1_termijnMaanden none 0 = 4 ∧ art7_437_lid1_termijnMaanden none 2 = 4 ∧
    art7_437_lid1_termijnMaanden none 3 = 5 ∧ art7_437_lid1_termijnMaanden none 5 = 5 ∧
    art7_437_lid1_termijnMaanden none 6 = 6 ∧ art7_437_lid1_termijnMaanden none 20 = 6 ∧ art7_437_lid1_termijnMaanden (some 3) 6 = 3 ∧
    art7_437_lid2_minimum 1 1 = true ∧ art7_437_lid2_minimum 1 0 = false ∧
    art7_437_lid2_minimum 2 1 = false ∧ art7_437_lid2_minimum 2 2 = true ∧
    art7_437_lid2_minimum 3 2 = false ∧ art7_437_lid2_minimum 3 3 = true ∧
    art7_437_lid2_toegestaan 3 3 6 = false ∧ art7_437_lid2_toegestaan 3 6 3 = true ∧ art7_437_lid2_toegestaan 3 3 3 = true ∧
    art7_437_lid2_toegestaan 1 1 6 = false ∧ art7_437_lid2_toegestaan 3 6 2 = false ∧ art7_437_lid2_toegestaan 3 2 2 = false ∧
    art7_436_onbepaald true true = true ∧ art7_436_onbepaald true false = false ∧
    art7_437_lid1_bevoegd (art7_436_onbepaald true true) false = true := by decide

/-- **De opzegging eindigt aan het einde van een kalendermaand; een andere dag is niet de regel.** -/
theorem art7_437_lid3_kalender : art7_437_lid3_eindeKalendermaand (Datum.nr ⟨2027, 1, 31⟩) = true ∧
    art7_437_lid3_eindeKalendermaand (Datum.nr ⟨2027, 1, 15⟩) = false := by decide +kernel

/-! ## Einde door overlijden (art. 7:438) -/

/-- Wie na het overlijden van de principaal de overeenkomst kan opzeggen (art. 7:438 lid 2). -/
@[artikel "7:438" 2]
inductive BevoegdeNaOverlijden where
  | handelsagent
  | erfgenamen
  | partnerVanPrincipaal
  deriving DecidableEq, Repr

/-- Art. 7:438 lid 1: de agentuurovereenkomst eindigt door het overlijden van de handelsagent. -/
@[artikel "7:438" 1]
def art7_438_lid1_eindigt (doodHandelsagent : Bool) : Bool := doodHandelsagent

/-- Art. 7:438 lid 2, eerste zin: na het overlijden van de principaal kunnen de erfgenamen en de handelsagent de overeenkomst doen eindigen,
mits binnen negen maanden na het overlijden (de dag van de opzegging moet niet later zijn dan de negende maand na het overlijden; lezing, zie README). -/
@[artikel "7:438" 2]
def art7_438_lid2_tijdig (overlijden opzegDag : Dag) : Bool := opzegDag ≤ maandenLater overlijden 9

/-- Art. 7:438 lid 2, eerste zin: de opzeggingstermijn is vier maanden. -/
@[artikel "7:438" 2]
def art7_438_lid2_opzegtermijn : Nat := 4

/-- Art. 7:438 lid 2: "zowel zijn erfgenamen als de handelsagent" zijn bevoegd. Wordt de nalatenschap van de principaal ingevolge art. 4:13 van Boek 4 verdeeld, dan komt de bevoegdheid van de
erfgenamen toe aan de echtgenoot of geregistreerde partner. De verdeling zelf is de regel van art. 4:13 (`art4_13_vanToepassing`). -/
@[artikel "7:438" 2]
def art7_438_lid2_bevoegden (echtgenootErft : Bool) (relatie : Relatie) (ervendeKinderen : Nat) (afdelingUitgesloten : Bool) : List BevoegdeNaOverlijden :=
  [.handelsagent, if art4_13_vanToepassing echtgenootErft relatie ervendeKinderen afdelingUitgesloten then .partnerVanPrincipaal else .erfgenamen]

/-- **Door de dood van de handelsagent eindigt de overeenkomst; de opzegging na overlijden van de principaal kan tot negen maanden later, met vier
maanden. Wordt de nalatenschap wettelijk verdeeld, dan gaat de bevoegdheid van de erfgenamen naar de partner; na scheiding van tafel en bed niet.** -/
theorem art7_438_voorbeelden : art7_438_lid1_eindigt true = true ∧
    art7_438_lid2_opzegtermijn = art7_437_lid1_termijnMaanden none 0 ∧
    art7_438_lid2_tijdig (Datum.nr ⟨2027, 1, 1⟩) (Datum.nr ⟨2027, 10, 1⟩) = true ∧
    art7_438_lid2_tijdig (Datum.nr ⟨2027, 1, 1⟩) (Datum.nr ⟨2027, 10, 2⟩) = false ∧
    art7_438_lid2_bevoegden true .geregistreerd 1 false = [.handelsagent, .partnerVanPrincipaal] ∧
    art7_438_lid2_bevoegden true .tafelEnBedGescheiden 1 false = [.handelsagent, .erfgenamen] := by decide +kernel

/-! ## Beëindiging zonder reden en de dringende reden (art. 7:439 tot en met 7:441) -/

/-- Art. 7:439 lid 1: de partij die de overeenkomst beëindigt zonder eerbiediging van de duur of zonder inachtneming van de opzeggingstermijn, en
zonder toestemming van de wederpartij, is schadeplichtig, tenzij zij een dringende reden heeft die zij onverwijld aan de wederpartij heeft
medegedeeld. `dringendeReden`: art. 7:439 lid 2 is vervuld. -/
@[artikel "7:439" 1]
def art7_439_lid1_schadeplichtig (zonderDuurOfTermijn toestemming dringendeReden onverwijldGemeld : Bool) : Bool :=
  zonderDuurOfTermijn && !toestemming && !(dringendeReden && onverwijldGemeld)

/-- Art. 7:439 lid 2: dringende redenen zijn omstandigheden van zodanige aard dat van de partij die beëindigt redelijkerwijs niet kan worden gevergd
de overeenkomst, zelfs tijdelijk, in stand te laten. Open norm: `nietRedelijkerwijsGevergd` is invoer. -/
@[artikel "7:439" 2]
def art7_439_lid2_dringend (nietRedelijkerwijsGevergd : Bool) : Bool := nietRedelijkerwijsGevergd

/-- Art. 7:439 lid 3: is de beëindiging wegens een dringende reden gegrond op omstandigheden waarvoor de wederpartij een verwijt treft, dan is de
wederpartij schadeplichtig. -/
@[artikel "7:439" 3]
def art7_439_lid3_wederpartijSchadeplichtig (dringendeReden verwijtWederpartij : Bool) : Bool := dringendeReden && verwijtWederpartij

/-- Art. 7:439 lid 4: een beding waardoor aan een der partijen de beslissing wordt overgelaten of er een dringende reden is, is nietig. -/
@[artikel "7:439" 4]
def art7_439_lid4_beding (beslissingAanEenPartij : Bool) : Geldigheid := if beslissingAanEenPartij then .nietig else .geldig

/-- **Beëindigen zonder reden kost schadevergoeding; een dringende reden die onverwijld is gemeld niet. Een beding dat die beslissing aan een partij
geeft, is nietig.** -/
theorem art7_439_voorbeelden : art7_439_lid1_schadeplichtig true false (art7_439_lid2_dringend false) true = true ∧
    art7_439_lid1_schadeplichtig true false (art7_439_lid2_dringend true) true = false ∧
    art7_439_lid1_schadeplichtig true false (art7_439_lid2_dringend true) false = true ∧
    art7_439_lid1_schadeplichtig true true false true = false ∧
    art7_439_lid3_wederpartijSchadeplichtig true true = true ∧ art7_439_lid3_wederpartijSchadeplichtig true false = false ∧
    art7_439_lid4_beding true = .nietig ∧ art7_439_lid4_beding false = .geldig := by decide

/-- Art. 7:440 lid 1: ieder der partijen kan de kantonrechter verzoeken de overeenkomst te ontbinden op grond van (a) omstandigheden die een
dringende reden opleveren in de zin van art. 7:439 lid 2, of (b) een verandering in de omstandigheden die de billijkheid doet eisen dat er dadelijk
of na korte tijd een einde komt. `dringendeReden` is het resultaat van `art7_439_lid2_dringend`. -/
@[artikel "7:440" 1]
def art7_440_lid1_verzoek (dringendeReden veranderdeOmstandigheden billijkheidEistEinde : Bool) : Bool :=
  dringendeReden || (veranderdeOmstandigheden && billijkheidEistEinde)

/-- Art. 7:440 lid 2: spreekt de rechter ontbinding uit op grond van lid 1 onder a, en kan van die omstandigheid de verweerder een verwijt worden gemaakt,
dan is de verweerder schadeplichtig. -/
@[artikel "7:440" 2]
def art7_440_lid2_schadeplicht (ontbondenOpA verwijtVerweerder : Bool) : Bool := ontbondenOpA && verwijtVerweerder

/-- Art. 7:440 lid 3: spreekt de rechter ontbinding uit op grond van lid 1 onder b, dan kan hij een vergoeding toekennen, en die in termijnen laten
betalen. Het resultaat is `true` als de beslissing binnen die regel blijft: geen vergoeding zonder ontbinding op b, en geen termijnen zonder
vergoeding. -/
@[artikel "7:440" 3]
def art7_440_lid3_toegestaan (ontbondenOpB toegekend inTermijnen : Bool) : Bool :=
  (!toegekend || ontbondenOpB) && (!inTermijnen || toegekend)

/-- Art. 7:440 lid 4: de behandeling vangt niet later aan dan in de vierde week volgende op die waarin het verzoekschrift is ingediend. `weekAanvang`:
het aantal weken na de week van indiening (die week zelf telt als 0; lezing, zie README). -/
@[artikel "7:440" 4]
def art7_440_lid4_aanvang (weekAanvang : Nat) : Bool := weekAanvang ≤ 4

/-- Art. 7:440 lid 5: spreekt de rechter ontbinding uit, dan bepaalt hij op welk tijdstip de overeenkomst eindigt. -/
@[artikel "7:440" 5]
def art7_440_lid5_eindtijdstip (ontbonden : Bool) (eindTijdstip : Option Dag) : Bool := !ontbonden || eindTijdstip.isSome

/-- **De kantonrechter ontbindt op een dringende reden of op een verandering die de billijkheid eist; bij ontbinding bepaalt hij de eindedatum en
mag hij een vergoeding in termijnen toekennen.** -/
theorem art7_440_voorbeelden : art7_440_lid1_verzoek (art7_439_lid2_dringend true) false false = true ∧
    art7_440_lid1_verzoek false true false = false ∧ art7_440_lid1_verzoek false true true = true ∧
    art7_440_lid1_verzoek false false false = false ∧
    art7_440_lid2_schadeplicht true true = true ∧ art7_440_lid2_schadeplicht true false = false ∧
    art7_440_lid3_toegestaan false true false = false ∧ art7_440_lid3_toegestaan true true true = true ∧
    art7_440_lid3_toegestaan true false true = false ∧ art7_440_lid3_toegestaan true false false = true ∧
    art7_440_lid4_aanvang 4 = true ∧ art7_440_lid4_aanvang 5 = false ∧ art7_440_lid4_aanvang 0 = true ∧
    art7_440_lid5_eindtijdstip true none = false ∧ art7_440_lid5_eindtijdstip true (some 100) = true ∧
    art7_440_lid5_eindtijdstip false none = true := by decide

/-- Art. 7:441 lid 1: de schadeplichtige partij (art. 7:439 of art. 7:440 lid 2) is aan de wederpartij een som verschuldigd gelijk aan de beloning over
de tijd dat de overeenkomst bij regelmatige beëindiging had behoren voort te duren, met inachtneming van de verdiende provisie en andere factoren.
`beloningOverRestTijd`: die beloning, in centen; invoer, want de tekst geeft geen formule. -/
@[artikel "7:441" 1]
def art7_441_lid1_som (schadeplichtig : Bool) (beloningOverRestTijd : Nat) : Nat :=
  if schadeplichtig then beloningOverRestTijd else 0

/-- Art. 7:441 lid 2: de rechter kan die som verminderen als zij hem te hoog voorkomt. `verminderdTot`: het bedrag na vermindering (invoer). -/
@[artikel "7:441" 2]
def art7_441_lid2_verminderen (som : Nat) (teHoog : Bool) (verminderdTot : Nat) : Nat :=
  if teHoog then min som verminderdTot else som

/-- Art. 7:441 lid 1 tot en met 3: wat de schadeplichtige betaalt. "In plaats van" de som kan de benadeelde "volledige vergoeding van haar schade vorderen, onder gehoudenheid de omvang daarvan te bewijzen": dan telt alleen de
bewezen schade (`volledigeSchade`, `none` als zij daar niet voor kiest). -/
@[artikel "7:441" 3]
def art7_441_vergoeding (schadeplichtig : Bool) (som : Nat) (volledigeSchade : Option Nat) : Nat :=
  if schadeplichtig then volledigeSchade.getD som else 0

/-- **De som is nooit meer dan de beloning over de resterende tijd, bij elk bedrag.** -/
theorem art7_441_lid1_begrensd (schadeplichtig : Bool) (beloning : Nat) : art7_441_lid1_som schadeplichtig beloning ≤ beloning := by
  unfold art7_441_lid1_som
  split <;> omega

/-- **De rechter kan de som alleen verlagen: het bedrag na lid 2 is nooit hoger dan de som, bij elk bedrag en elke vermindering.** -/
theorem art7_441_lid2_begrensd (som : Nat) (teHoog : Bool) (verminderdTot : Nat) : art7_441_lid2_verminderen som teHoog verminderdTot ≤ som := by
  unfold art7_441_lid2_verminderen
  split <;> omega

/-- **Getalvoorbeelden van 7:441: schadeplicht geeft de beloning over de resterende tijd en zonder schadeplicht niets; de rechter kan de som verlagen,
en wie volledige schade vordert, krijgt in plaats daarvan wat zij bewijst, ook als dat minder is. De algemene grenzen staan in `art7_441_lid1_begrensd` en `art7_441_lid2_begrensd`.** -/
theorem art7_441_voorbeelden :art7_441_lid1_som true 100000 = 100000 ∧ art7_441_lid1_som false 100000 = 0 ∧
    art7_441_lid1_som (art7_439_lid1_schadeplichtig true false true true) 50000 = 0 ∧
    art7_441_lid1_som (art7_439_lid1_schadeplichtig true false false true) 50000 = 50000 ∧
    art7_441_lid2_verminderen 100000 true 60000 = 60000 ∧ art7_441_lid2_verminderen 100000 false 60000 = 100000 ∧
    art7_441_lid2_verminderen 100000 true 150000 = 100000 ∧
    art7_441_lid1_som (art7_440_lid2_schadeplicht true true) 50000 = 50000 ∧ art7_441_lid1_som (art7_440_lid2_schadeplicht true false) 50000 = 0 ∧
    art7_441_vergoeding true 50000 none = 50000 ∧ art7_441_vergoeding true 50000 (some 80000) = 80000 ∧ art7_441_vergoeding true 50000 (some 0) = 0 ∧
    art7_441_vergoeding false 50000 (some 80000) = 0 := by decide

/-! ## Klantenvergoeding en concurrentiebeding (art. 7:442 tot en met 7:444) -/

/-- Art. 7:442 lid 1: bij het einde heeft de handelsagent recht op een klantenvergoeding, voor zover (a) hij nieuwe klanten heeft aangebracht of de
overeenkomsten met bestaande klanten aanmerkelijk heeft uitgebreid, en de principaal daar nog aanzienlijke voordelen van heeft, en (b) betaling billijk is, gelet op
alle omstandigheden, in het bijzonder op de verloren provisie. Dit gaat naast het recht op schadevergoeding. -/
@[artikel "7:442" 1]
def art7_442_lid1_recht (nieuweOfUitgebreideKlanten voordelenPrincipaal billijk : Bool) : Bool :=
  nieuweOfUitgebreideKlanten && voordelenPrincipaal && billijk

/-- Art. 7:442 lid 2: de vergoeding is niet hoger dan de beloning van één jaar, "berekend naar het gemiddelde van de laatste vijf jaren of, indien de overeenkomst korter heeft geduurd, naar het gemiddelde van de gehele duur".
`beloning`: wat hij in die periode verdiende, in centen; `duurMaanden`: hoe lang de overeenkomst duurde, ten minste één maand gerekend. Naar beneden afgerond. -/
@[artikel "7:442" 2]
def art7_442_lid2_maximum (vergoeding beloning duurMaanden : Nat) : Nat := min vergoeding (beloning * 12 / max 1 (min duurMaanden 60))

/-- Art. 7:442 lid 3: het recht vervalt als de handelsagent de principaal niet uiterlijk een jaar na het einde heeft medegedeeld dat hij vergoeding
verlangt. Lezing: een mededeling op de dag één jaar na het einde telt nog mee (zie README). -/
@[artikel "7:442" 3]
def art7_442_lid3_tijdig (einde medegedeeld : Dag) : Bool := medegedeeld ≤ jarenLater einde 1

/-- Hoe de agentuurovereenkomst is beëindigd, voor zover art. 7:442 lid 4 ernaar vraagt. -/
@[artikel "7:442" 4]
inductive Agentuureinde where
  /-- a: door de principaal. `dringendeReden` en `verwijtHandelsagent`: de omstandigheden van art. 7:439 lid 3. -/
  | doorPrincipaal (dringendeReden verwijtHandelsagent : Bool)
  /-- b: door de handelsagent. `principaalToerekenbaar`: omstandigheden die de principaal kunnen worden toegerekend; `leeftijdOfZiekte`: leeftijd, invaliditeit of ziekte van de agent; `nietMeerTeVergen`: op grond waarvan
  redelijkerwijs niet meer van hem kan worden gevergd dat hij zijn werkzaamheden voortzet. -/
  | doorHandelsagent (principaalToerekenbaar leeftijdOfZiekte nietMeerTeVergen : Bool)
  /-- c: door de handelsagent, die volgens afspraak met de principaal zijn rechten en verplichtingen aan een derde overdraagt. -/
  | overdracht
  /-- Anders, bijvoorbeeld door het verstrijken van de tijd. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:442 lid 4: in deze gevallen is geen klantenvergoeding verschuldigd. -/
@[artikel "7:442" 4]
def Agentuureinde.geenVergoeding : Agentuureinde → Bool
  | .doorPrincipaal dringend verwijt => art7_439_lid3_wederpartijSchadeplichtig dringend verwijt
  | .doorHandelsagent principaal ziek nietTeVergen => !(principaal || (ziek && nietTeVergen))
  | .overdracht => true
  | .anders => false

/-- Art. 7:443 lid 1: een beding dat de handelsagent na het einde beperkt, is slechts geldig voor zover (a) het op schrift is gesteld, en (b) het
betrekking heeft op het soort goederen of diensten waarvan hij de vertegenwoordiging had, "en op het gebied, of de klantenkring en het gebied", aan
hem toevertrouwd. Het gebied is dus altijd nodig. `klantenkring`: noemt het beding ook een klantenkring, was die hem dan toevertrouwd? -/
@[artikel "7:443" 1]
def art7_443_lid1_geldig (opSchrift soortGoederen gebied : Bool) (klantenkring : Option Bool := none) : Bool :=
  opSchrift && soortGoederen && gebied && klantenkring.getD true

/-- Art. 7:443 lid 2: het beding is geldig "gedurende ten hoogste twee jaren na het einde". Een langer beding geldt dus die twee jaar wel. Geldt het op dag `op`? `eindeBeding`: de dag tot en met welke het volgens de afspraak loopt. -/
@[artikel "7:443" 2]
def art7_443_lid2_geldtOp (eindeOvereenkomst eindeBeding op : Dag) : Bool :=
  decide (op ≤ eindeBeding) && decide (op ≤ jarenLater eindeOvereenkomst 2)

/-- Hoe de overeenkomst is geëindigd, voor zover art. 7:443 lid 3 ernaar vraagt. -/
@[artikel "7:443" 3]
inductive Bedingeinde where
  /-- a: de principaal beëindigde haar. `zonderTermijn`: zonder inachtneming van de wettelijke of overeengekomen termijn. -/
  | doorPrincipaal (zonderTermijn toestemmingAgent dringendeReden onverwijldGemeld : Bool)
  /-- b: de handelsagent beëindigde haar. -/
  | doorHandelsagent (dringendeReden onverwijldGemeld verwijtPrincipaal : Bool)
  /-- c: door een rechterlijke uitspraak. `verwijtPrincipaal`: gegrond op omstandigheden waarvan de principaal een verwijt treft, zoals bij art. 7:440 lid 2. -/
  | doorRechter (verwijtPrincipaal : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:443 lid 3: in deze gevallen kan de principaal aan het beding geen rechten ontlenen. Onder a rekent met art. 7:439 lid 1, maar noemt alleen de opzegtermijn en niet het einde vóór de afgesproken duur; onder b moet de dringende reden onverwijld aan de principaal zijn gemeld en moet hem een
verwijt treffen (art. 7:439 lid 3). -/
@[artikel "7:443" 3]
def Bedingeinde.geenRechten : Bedingeinde → Bool
  | .doorPrincipaal zonderTermijn toestemming dringend gemeld => art7_439_lid1_schadeplichtig zonderTermijn toestemming dringend gemeld
  | .doorHandelsagent dringend gemeld verwijt => gemeld && art7_439_lid3_wederpartijSchadeplichtig dringend verwijt
  | .doorRechter verwijt => verwijt
  | .anders => false

/-- Art. 7:443 lid 4: de rechter kan, op verzoek van de handelsagent, het beding geheel of gedeeltelijk teniet doen, als de handelsagent er in verhouding
tot het te beschermen belang van de principaal onbillijk door wordt benadeeld. -/
@[artikel "7:443" 4]
def art7_443_lid4_tenietDoen (verzoekHandelsagent onbillijkBenadeeld : Bool) : Bool := verzoekHandelsagent && onbillijkBenadeeld

/-- **Een concurrentiebeding van drie jaar geldt twee jaar, en niet nul.** Op de dag twee jaar na het einde nog wel (als het beding dan nog loopt), een dag later niet; een korter beding houdt eerder op. -/
theorem art7_443_lid2_twee_jaar (e : Dag) :
    art7_443_lid2_geldtOp e (jarenLater e 3) (jarenLater e 2 + 1) = false ∧ (jarenLater e 2 ≤ jarenLater e 3 → art7_443_lid2_geldtOp e (jarenLater e 3) (jarenLater e 2) = true) ∧
    (∀ b op, b < op → art7_443_lid2_geldtOp e b op = false) := by
  refine ⟨?_, fun h => ?_, fun b op h => ?_⟩
  · simp [art7_443_lid2_geldtOp, Nat.not_succ_le_self]
  · simp [art7_443_lid2_geldtOp, h]
  · simp [art7_443_lid2_geldtOp, Nat.not_le.mpr h]

/-- **Wie zonder reden en zonder de opzegtermijn wordt weggestuurd, is van zijn concurrentiebeding af; wie zelf opzegt alleen met een dringende, onverwijld gemelde reden die de principaal te verwijten is.** -/
theorem art7_443_lid3_onverwijld (t d g v : Bool) : (Bedingeinde.doorPrincipaal true false false g).geenRechten = true ∧ (Bedingeinde.doorPrincipaal true false true true).geenRechten = false ∧
    (Bedingeinde.doorPrincipaal true false true false).geenRechten = true ∧ (Bedingeinde.doorPrincipaal true true d g).geenRechten = false ∧ (Bedingeinde.doorPrincipaal false t d g).geenRechten = false ∧
    ((Bedingeinde.doorHandelsagent d g v).geenRechten = true ↔ d = true ∧ g = true ∧ v = true) ∧
    (Bedingeinde.doorRechter (art7_440_lid2_schadeplicht true v)).geenRechten = v ∧ Bedingeinde.anders.geenRechten = false := by
  cases t <;> cases d <;> cases g <;> cases v <;> decide

/-- Art. 7:444: rechtsvorderingen op grond van art. 7:439 en 7:440 verjaren door verloop van één jaar na het feit dat de vordering deed ontstaan.
Het is de termijn van Boek 3 die de dag van het feit niet meetelt. Stuiting is niet gemodelleerd. -/
@[artikel "7:444"]
def art7_444_verjaard (feit op : Dag) : Bool := isVerjaard (some ({ feit := feit, jaren := 1 } : Verjaringstermijn).laatsteDag) op

/-- **Getalvoorbeelden van 7:442 lid 1 en lid 4: geen klantenvergoeding als de agent zonder rechtvaardiging beëindigt, als de principaal wegens een
dringende reden die aan de agent te wijten is beëindigt, of bij overdracht volgens afspraak; wel als de agent nieuwe klanten bracht, de principaal daar
nog aanzienlijke voordelen van heeft en het billijk is. Een griep is geen reden om te stoppen mét vergoeding; een ziekte waardoor hij niet verder kan wel. De duur van het concurrentiebeding staat in `art7_443_lid2_twee_jaar`.** -/
theorem art7_442_voorbeelden : art7_442_lid1_recht true true true = true ∧ art7_442_lid1_recht true true false = false ∧
    art7_442_lid1_recht true false true = false ∧
    art7_442_lid1_recht false true true = false ∧
    art7_442_lid2_maximum 5000000 12000000 60 = 2400000 ∧ art7_442_lid2_maximum 5000000 12000000 120 = 2400000 ∧
    art7_442_lid2_maximum 5000000 6000000 24 = 3000000 ∧ art7_442_lid2_maximum 200000 12000000 60 = 200000 ∧ art7_442_lid2_maximum 5000000 100000 0 = 1200000 ∧
    art7_442_lid3_tijdig (Datum.nr ⟨2027, 3, 1⟩) (Datum.nr ⟨2028, 3, 1⟩) = true ∧
    art7_442_lid3_tijdig (Datum.nr ⟨2027, 3, 1⟩) (Datum.nr ⟨2028, 3, 2⟩) = false ∧
    (Agentuureinde.doorPrincipaal true true).geenVergoeding = true ∧ (Agentuureinde.doorPrincipaal true false).geenVergoeding = false ∧
    (Agentuureinde.doorHandelsagent false false false).geenVergoeding = true ∧ (Agentuureinde.doorHandelsagent true false false).geenVergoeding = false ∧
    (Agentuureinde.doorHandelsagent false true false).geenVergoeding = true ∧ (Agentuureinde.doorHandelsagent false true true).geenVergoeding = false ∧
    (Agentuureinde.doorHandelsagent false false true).geenVergoeding = true ∧
    Agentuureinde.overdracht.geenVergoeding = true ∧ Agentuureinde.anders.geenVergoeding = false ∧
    art7_443_lid1_geldig true true true = true ∧ art7_443_lid1_geldig false true true = false ∧
    art7_443_lid1_geldig true false true = false ∧ art7_443_lid1_geldig true true false (some true) = false ∧
    art7_443_lid1_geldig true true true (some true) = true ∧ art7_443_lid1_geldig true true true (some false) = false ∧
    art7_443_lid4_tenietDoen true true = true ∧ art7_443_lid4_tenietDoen false true = false ∧
    art7_443_lid4_tenietDoen true false = false ∧
    art7_444_verjaard (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2027, 3, 1⟩) = false ∧
    art7_444_verjaard (Datum.nr ⟨2026, 3, 1⟩) (Datum.nr ⟨2027, 3, 2⟩) = true := by decide +kernel

/-! ## Dwingend recht (art. 7:445) -/

/-- De artikelen van deze afdeling en van afdelingen 1 en 3 waarvan partijen niet mogen afwijken (art. 7:445 lid 1). Artikelen 7:401, 7:402 en 7:403
staan in afdeling 1 (`Opdracht.lean`); 7:426 lid 2 in afdeling 3 (`Bemiddeling.lean`). -/
inductive AgentuurAbsoluut where
  | art401
  | art402
  | art403
  | art426Lid2
  | art428Lid3
  | art429
  | art430
  | art431Lid2
  | art432Lid2
  | art433
  | art437Lid2
  | art439
  | art440
  | art441
  | art443
  | art444
  deriving DecidableEq, Repr

/-- De artikelen waarvan ten nadele van de handelsagent niet mag worden afgeweken (art. 7:445 lid 2). Artikel 7:442 geldt alleen vóór het einde van
de overeenkomst. -/
inductive AgentuurHalf where
  | art432Lid3
  | art434
  | art442
  deriving DecidableEq, Repr

/-- Art. 7:445 lid 1: partijen kunnen niet afwijken van de artikelen in `AgentuurAbsoluut`. `afgeweken` is de lijst van artikelen waarvan toch is
afgeweken; een afwijking is strijdig met een dwingende wetsbepaling en dus nietig (art. 3:40 lid 2 van Boek 3); het verbod geldt voor beide partijen en beschermt er niet één. -/
@[artikel "7:445" 1]
def art7_445_lid1 (afgeweken : List AgentuurAbsoluut) : Geldigheid :=
  if afgeweken.isEmpty then .geldig else ({} : Wetsstrijd).gevolg .meerzijdig

/-- Art. 7:445 lid 2: geldt het verbod voor deze afspraak? Voor art. 7:442 alleen "vóór het einde van de overeenkomst": wat daarna wordt afgesproken is vrij, maar een beding van daarvoor wordt door het einde niet alsnog geldig. -/
@[artikel "7:445" 2]
def AgentuurHalf.verbodGeldt (afgesprokenNaEinde : Bool) : AgentuurHalf → Bool
  | .art442 => !afgesprokenNaEinde
  | _ => true

/-- Art. 7:445 lid 2: ten nadele van de handelsagent kan niet worden afgeweken van art. 7:432 lid 3 en 7:434, en vóór het einde van de overeenkomst
van art. 7:442. Een afwijking die niet kan, is vernietigbaar (art. 3:40 lid 2; zoals `halfdwingend`). -/
@[artikel "7:445" 2]
def art7_445_lid2 (afgeweken : List AgentuurHalf) (tenNadeleHandelsagent afgesprokenNaEinde : Bool) : Geldigheid :=
  halfdwingend (tenNadeleHandelsagent && afgeweken.any (AgentuurHalf.verbodGeldt afgesprokenNaEinde)) false

/-- **Afwijken van de dwingende artikelen is nietig; ten nadele van de handelsagent is vernietigbaar, en over de klantenvergoeding mag na het einde vrij worden afgesproken. Een hogere klantenvergoeding afspreken mag altijd.** -/
theorem art7_445_voorbeelden : art7_445_lid1 [] = .geldig ∧ art7_445_lid1 [.art439] = .nietig ∧
    art7_445_lid1 [.art426Lid2, .art444] = .nietig ∧
    art7_445_lid2 [] true false = .geldig ∧ art7_445_lid2 [.art434] true false = .vernietigbaar ∧
    art7_445_lid2 [.art432Lid3] true true = .vernietigbaar ∧
    art7_445_lid2 [.art442] true false = .vernietigbaar ∧ art7_445_lid2 [.art442] true true = .geldig ∧
    art7_445_lid2 [.art442] false false = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
