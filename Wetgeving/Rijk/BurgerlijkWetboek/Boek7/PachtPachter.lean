import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurHuurder
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurOvergang
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.PachtVerpachter

/-!
# Burgerlijk Wetboek Boek 7, titel 5: verplichtingen van de pachter en een nieuwe verpachter (art. 7:346–7:362)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Veel van deze artikelen zeggen hetzelfde als bij huur. Dan rekent de regel met die van titel 4, en laat een stelling het verschil zien. Art. 7:351 staat bij de verpachter (`kleinePachterHerstelling`), want 7:339 en 7:340
rekenen ermee.

**Lezingen.**
1. *De last om op te ruimen (7:349 lid 2).* De tekst noemt "de bevoegdheid van de rechter … op de voet van artikel 348 lid 4", maar dat lid geeft haar aan de grondkamer. De rechter heeft
   haar bij een verbetering waartoe hij machtigt (7:350 lid 3 en 4). Wij lezen lid 2 voor allebei: wie machtigde, kan de last opleggen.
2. *Vergoeding voor verbeteringen (7:350 lid 2).* Eerst het billijke bedrag, hoogstens de waardestijging, en daarvan gaat af wat de pachter al aan vruchten genoot. De tekst zegt niet hoeveel lager de vergoeding daardoor wordt; het bedrag
   is invoer. De vergoeding is er pas "bij het einde"; een vordering van vóór die dag is te vroeg. Andere lezing: eerder vorderen kan ook.
3. *Opleveren (7:358).* Lid 2 geldt alleen voor gebouwen waarvan een beschrijving is opgemaakt. Daarbuiten geldt lid 1: "weer in goede staat", met het vermoeden van 7:352 lid 3 dat het gepachte in goede staat is ontvangen. De
   uitzondering voor ouderdom staat alleen in lid 2.
4. *Een klein perceel zonder 7:350.* Is 7:350 uitgesloten (7:395), dan geldt ook lid 6 niet, en kan de pachter een vergoeding wegens ongerechtvaardigde verrijking (6:212) vorderen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Betalen en goed gebruiken (art. 7:346 en 7:347) -/

/-- Art. 7:346: een pachttermijn die uiterlijk op `dag` betaald moet zijn. Alleen een betaling "op de overeengekomen wijze" telt. Te laat of anders betalen is een tekortkoming, net als bij huur (art. 7:212). -/
@[artikel "7:346"]
def art7_346_pachttermijn (dag : Dag) (betaald : Option Dag := none) (opOvereengekomenWijze : Bool := true) : Tekortkoming := huurtermijn dag (if opOvereengekomenWijze then betaald else none)

/-- Hoe een pachter zich gedraagt (art. 7:346 en 7:347). -/
@[artikel "7:346", artikel "7:347"]
structure Pachtersgedrag where
  termijnen : List Tekortkoming := []
  /-- Art. 7:347: hij gedraagt zich bij het gebruik als een goed pachter. -/
  goedPachter : Bool := true
  deriving DecidableEq, Repr

/-- Komt de pachter op dag `d` art. 7:346 of 7:347 niet na? -/
@[artikel "7:346", artikel "7:347"]
def Pachtersgedrag.tekort (p : Pachtersgedrag) (d : Dag) : Bool := p.termijnen.any (·.inVerzuim d) || !p.goedPachter

/-- **De pachter moet op tijd en op de afgesproken manier betalen, en het land goed gebruiken.** Wie op de dag zelf betaalt, is op tijd; wie dan graan brengt in plaats van geld, niet. -/
theorem art7_346_347_tekort (d : Dag) :
    ({ termijnen := [art7_346_pachttermijn d (some d)] } : Pachtersgedrag).tekort (d + 1) = false ∧ ({ termijnen := [art7_346_pachttermijn d (some d) false] } : Pachtersgedrag).tekort (d + 1) = true ∧
    ({ termijnen := [art7_346_pachttermijn d] } : Pachtersgedrag).tekort (d + 1) = true ∧ ({ termijnen := [art7_346_pachttermijn d] } : Pachtersgedrag).tekort d = false ∧
    ({ goedPachter := false } : Pachtersgedrag).tekort d = true ∧ ({ termijnen := [art7_346_pachttermijn d (some d), art7_346_pachttermijn d] } : Pachtersgedrag).tekort (d + 1) = true ∧ ({} : Pachtersgedrag).tekort d = false := by
  simp [Pachtersgedrag.tekort, art7_346_pachttermijn, (art7_212_verzuim d).1, (art7_212_verzuim d).2.1, (art7_212_verzuim d).2.2]

/-! ## Veranderingen door de pachter (art. 7:348 en 7:349) -/

/-- Een verandering van bestemming, inrichting of gedaante van het gepachte door de pachter (art. 7:348). -/
@[artikel "7:348" 1, artikel "7:348" 3]
structure Pachtverandering where
  /-- Lid 1: bij het einde "zonder noemenswaardige kosten" ongedaan te maken en te verwijderen. -/
  makkelijkOngedaan : Bool := false
  /-- De toestemming van de verpachter; `none`: niet gegeven. -/
  toestemming : Option Verklaringsvorm := none
  /-- Lid 2: de grondkamer heeft de pachter gemachtigd. -/
  machtiging : Pachtmachtiging := .geen
  /-- Art. 7:350 lid 3: de rechter heeft de pachter gemachtigd tot het aanbrengen van deze verbetering. -/
  machtigingRechter : Pachtmachtiging := .geen
  /-- Lid 3: noodzakelijk voor een doelmatig gebruik van het gepachte door de pachter. -/
  noodzakelijkVoorDoelmatigGebruik : Bool := false
  /-- Lid 3: zwaarwichtige bezwaren aan de zijde van de verpachter verzetten zich. -/
  zwaarwichtigBezwaarVerpachter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:348 lid 2 en 3: mag de grondkamer de pachter op zijn verzoek machtigen? Alleen als de verpachter geen (schriftelijke) toestemming gaf en aan beide eisen van lid 3 is voldaan. Voor een perceel tot een hectare geldt dit niet (7:395). -/
@[artikel "7:348" 2, artikel "7:348" 3]
def Pachtverandering.magMachtigen (v : Pachtverandering) (r : Pachtregime) (verzoek : Bool) : Bool :=
  r.geldt { artikel := 348, lid := some 2 } && r.geldt { artikel := 348, lid := some 3 } && verzoek && !v.toestemming.any (·.voldoet true) && v.noodzakelijkVoorDoelmatigGebruik && !v.zwaarwichtigBezwaarVerpachter

/-- Art. 7:348 lid 1 en 2 en 7:350 lid 3: is de verandering geoorloofd? -/
@[artikel "7:348" 1, artikel "7:348" 2, artikel "7:350" 3]
def Pachtverandering.geoorloofd (v : Pachtverandering) (r : Pachtregime) : Bool :=
  v.makkelijkOngedaan || v.toestemming.any (·.voldoet true) || (r.geldt { artikel := 348, lid := some 2 } && v.machtiging.werkt) || (r.geldt { artikel := 350 } && v.machtigingRechter.werkt)

/-- Art. 7:348 lid 2, tweede en derde zin, en 7:350 lid 4: wie de verpachter tijdig in het geding moet laten roepen. `verpachter`: het recht dat hij zelf op de zaak heeft. Is hij geen eigenaar, vruchtgebruiker of erfpachter, dan diegene; en
altijd de hypotheekhouder. -/
@[artikel "7:348" 2, artikel "7:350" 4]
def art7_348_lid2_oproepen (r : Pachtregime) (verpachter : Recht) (rechtenOpZaak : List Recht) : List Recht :=
  if r.geldt { artikel := 348, lid := some 2 } then art7_215_oproepen verpachter rechtenOpZaak else []

/-- Art. 7:348 lid 4, tweede zin: de pachtprijs na de machtiging. De grondkamer kan haar op verzoek van de verpachter verhogen, als de veranderingen daartoe aanleiding geven. `verhoging`: wat zij toekent. -/
@[artikel "7:348" 4]
def art7_348_lid4_pachtprijs (r : Pachtregime) (m : Pachtmachtiging) (verzoekVerpachter aanleiding : Bool) (oud verhoging : Nat) : Nat :=
  if r.geldt { artikel := 348, lid := some 4 } && m != .geen && verzoekVerpachter && aanleiding then oud + verhoging else oud

/-- **De pachter mag alleen verbouwen met een brief van de verpachter, tenzij het zo weer weg is.** Weigert de verpachter, dan kan de grondkamer helpen als het nodig is en de verpachter geen zwaar bezwaar heeft. Bij een perceel tot een hectare kan
dat niet. -/
theorem art7_348_veranderen (r : Pachtregime) : let g := Pachtregime.gewoon; let klein : Pachtregime := { klein := true }; let nodig : Pachtverandering := { noodzakelijkVoorDoelmatigGebruik := true }
    ({ toestemming := some .schriftelijk } : Pachtverandering).geoorloofd r = true ∧ ({ makkelijkOngedaan := true } : Pachtverandering).geoorloofd r = true ∧ ({ toestemming := some .mondeling } : Pachtverandering).geoorloofd r = false ∧
    ({ machtiging := .verleend true } : Pachtverandering).geoorloofd g = true ∧ ({ machtiging := .verleend true } : Pachtverandering).geoorloofd klein = false ∧ ({ machtiging := .verleend false } : Pachtverandering).geoorloofd g = false ∧
    nodig.magMachtigen g true = true ∧ nodig.magMachtigen g false = false ∧ nodig.magMachtigen klein true = false ∧ ({} : Pachtverandering).magMachtigen g true = false ∧
    { nodig with zwaarwichtigBezwaarVerpachter := true }.magMachtigen g true = false ∧ { nodig with toestemming := some .schriftelijk }.magMachtigen g true = false ∧ { nodig with toestemming := some .mondeling }.magMachtigen g true = true ∧
    nodig.magMachtigen { teelt := true, hoogstensZes := true } true = true := by
  refine ⟨?_, ?_, ?_, by decide⟩ <;> simp [Pachtverandering.geoorloofd, Verklaringsvorm.voldoet, Pachtmachtiging.werkt]

/-- **Een onderverpachter moet ook de eigenaar en diens bank laten oproepen, een eigenaar alleen zijn bank.** Een hogere prijs komt er alleen op verzoek en met reden. -/
theorem art7_348_lid2_lid4 : let g := Pachtregime.gewoon; let klein : Pachtregime := { klein := true }
    art7_348_lid2_oproepen g .pacht [.eigendom, .hypotheek] = [.eigendom, .hypotheek] ∧ art7_348_lid2_oproepen g .eigendom [.eigendom, .hypotheek] = [.hypotheek] ∧ art7_348_lid2_oproepen klein .eigendom [.hypotheek] = [] ∧
    art7_348_lid4_pachtprijs g (.verleend true) true true 900 100 = 1000 ∧ art7_348_lid4_pachtprijs g (.verleend true) true false 900 100 = 900 ∧ art7_348_lid4_pachtprijs g (.verleend true) false true 900 100 = 900 ∧
    art7_348_lid4_pachtprijs g .geen true true 900 100 = 900 ∧ art7_348_lid4_pachtprijs klein (.verleend true) true true 900 100 = 900 := by decide

/-- Art. 7:349 lid 1: mag de pachter weghalen wat hij aanbracht? Tot de ontruiming, en met herstel van een toestand die redelijkerwijs met de oorspronkelijke overeenkomt, net als bij huur (art. 7:216 lid 1). -/
@[artikel "7:349" 1]
def art7_349_lid1_magWegnemen (zelfAangebracht ontruimd toestandHersteld : Bool) : Bool := art7_216_magWegnemen zelfAangebracht ontruimd toestandHersteld

/-- Art. 7:349 lid 2: moet de pachter de verandering ongedaan maken? Een geoorloofde niet, behalve als dat bij de machtiging als last is opgelegd (art. 7:348 lid 4, lezing 1). -/
@[artikel "7:349" 2, artikel "7:348" 4]
def Pachtverandering.moetOngedaan (v : Pachtverandering) (r : Pachtregime) (m : Machtigingsvoorwaarden := {}) : Bool :=
  !v.geoorloofd r || (((r.geldt { artikel := 348, lid := some 4 } && v.machtiging.werkt) || (r.geldt { artikel := 350 } && v.machtigingRechter.werkt)) && m.ongedaanmaken)

/-- **Wat met een brief is gebouwd, mag blijven staan. Wat zonder is gebouwd, moet weg.** Bij een machtiging kan opruimen worden opgelegd. Zelf weghalen mag tot de ontruiming, als de oude toestand terugkomt. -/
theorem art7_349_ongedaan : let g := Pachtregime.gewoon
    ({ toestemming := some .schriftelijk } : Pachtverandering).moetOngedaan g { ongedaanmaken := true } = false ∧ ({} : Pachtverandering).moetOngedaan g = true ∧ ({ machtiging := .verleend true } : Pachtverandering).moetOngedaan g = false ∧ ({ machtigingRechter := .verleend true } : Pachtverandering).moetOngedaan g = false ∧
    ({ machtigingRechter := .verleend true } : Pachtverandering).moetOngedaan g { ongedaanmaken := true } = true ∧ ({ machtigingRechter := .verleend true } : Pachtverandering).moetOngedaan { klein := true } = true ∧
    ({ machtiging := .verleend true } : Pachtverandering).moetOngedaan g { ongedaanmaken := true } = true ∧ ({ machtiging := .verleend true, toestemming := some .schriftelijk } : Pachtverandering).moetOngedaan { klein := true } { ongedaanmaken := true } = false ∧
    art7_349_lid1_magWegnemen true false true = true ∧ art7_349_lid1_magWegnemen true true true = false ∧ art7_349_lid1_magWegnemen true false false = false ∧ art7_349_lid1_magWegnemen false false true = false := by decide

/-! ## Vergoeding voor verbeteringen (art. 7:350) -/

/-- Een verbetering die de pachter aanbracht, met wat art. 7:350 lid 3 en 5 erover vraagt. -/
@[artikel "7:350" 3, artikel "7:350" 5]
structure Pachtverbetering where
  /-- De mededeling van de voorgenomen verbetering aan de verpachter; `none`: niet gedaan. -/
  mededeling : Option Verklaringsvorm := some .schriftelijk
  /-- "tijdig" -/
  tijdig : Bool := true
  /-- "onder opgave van geschatte kosten" -/
  metKosten : Bool := true
  ontvangen : Dag
  /-- De dag waarop de verpachter zich verzette. -/
  verzet : Option Dag := none
  /-- De rechter heeft de pachter op zijn vordering gemachtigd, eventueel met voorwaarden (lid 4 met art. 7:348 lid 4, eerste zin). -/
  gemachtigd : Pachtmachtiging := .geen
  /-- Het einde van de pachtovereenkomst, en de dag waarop de vergoeding is gevorderd. -/
  einde : Dag
  gevorderd : Dag
  deriving DecidableEq, Repr

/-- Art. 7:350 lid 3: heeft de verpachter zich op tijd verzet, binnen een maand na ontvangst? -/
@[artikel "7:350" 3]
def Pachtverbetering.tijdigVerzet (v : Pachtverbetering) : Bool := v.verzet.any fun d => decide (d ≤ pachttermijnEinde v.ontvangen 1)

/-- Art. 7:350 lid 3 en 5: kan de pachter vergoeding vorderen? Na een schriftelijke, tijdige mededeling met kosten, zonder tijdig verzet of met machtiging van de rechter, bij of na het einde van de pacht en niet later dan drie maanden daarna. -/
@[artikel "7:350" 1, artikel "7:350" 3, artikel "7:350" 4, artikel "7:350" 5]
def Pachtverbetering.vorderbaar (v : Pachtverbetering) (r : Pachtregime) : Bool :=
  r.geldt { artikel := 350 } && v.mededeling.any (·.voldoet true) && v.tijdig && v.metKosten && (!v.tijdigVerzet || v.gemachtigd.werkt) && binnenPachtmaanden v.einde 3 v.gevorderd

/-- Art. 7:350 lid 1, 2 en 6: het bedrag. `billijk`: naar billijkheid bepaald; `waardestijging`: door de verbetering, bij het einde; `genoten`: wat eraf gaat omdat de pachter er al vruchten van had (lezing 2). `verrijking`: wat hij op grond van art.
6:212 zou kunnen vorderen; dat telt alleen als art. 7:350 niet geldt (lezing 4). -/
@[artikel "7:350" 1, artikel "7:350" 2, artikel "7:350" 6]
def Pachtverbetering.vergoeding (v : Pachtverbetering) (r : Pachtregime) (billijk waardestijging genoten verrijking : Nat) : Nat :=
  if r.geldt { artikel := 350 } then (if v.vorderbaar r then min billijk waardestijging - genoten else 0) else verrijking

/-- **De pachter krijgt een nieuwe drainage alleen vergoed als hij haar vooraf met de kosten schriftelijk meldde.** Verzet de verpachter zich binnen een maand, dan is een machtiging van de rechter nodig. De vordering moet binnen drie maanden na de
pacht. Eindigt die termijn op een zondag, dan telt de maandag nog mee. -/
theorem art7_350_lid3_lid5 : let g := Pachtregime.gewoon
    let v : Pachtverbetering := { ontvangen := Datum.nr ⟨2026, 3, 2⟩, einde := Datum.nr ⟨2026, 10, 31⟩, gevorderd := Datum.nr ⟨2027, 2, 1⟩ }
    v.vorderbaar g = true ∧ { v with gevorderd := Datum.nr ⟨2027, 2, 2⟩ }.vorderbaar g = false ∧ { v with gevorderd := Datum.nr ⟨2026, 10, 30⟩ }.vorderbaar g = false ∧ { v with mededeling := some .mondeling }.vorderbaar g = false ∧
    { v with mededeling := none }.vorderbaar g = false ∧ { v with tijdig := false }.vorderbaar g = false ∧ { v with metKosten := false }.vorderbaar g = false ∧
    { v with verzet := some (Datum.nr ⟨2026, 4, 2⟩) }.vorderbaar g = false ∧ { v with verzet := some (Datum.nr ⟨2026, 4, 3⟩) }.vorderbaar g = true ∧
    { v with verzet := some (Datum.nr ⟨2026, 4, 2⟩), gemachtigd := .verleend true }.vorderbaar g = true ∧ { v with verzet := some (Datum.nr ⟨2026, 4, 2⟩), gemachtigd := .verleend false }.vorderbaar g = false ∧ v.vorderbaar { klein := true } = false := by decide +kernel

/-- **De vergoeding is nooit hoger dan wat de verbetering het land meer waard maakte.** Wie een klein perceel pacht, heeft art. 7:350 niet, maar mag dan wel vergoeding wegens verrijking vragen. Een gewone pachter mag dat niet, ook niet als hij de
mededeling vergat. -/
theorem art7_350_bedrag (v : Pachtverbetering) (b w g k s : Nat) (h : v.vorderbaar .gewoon = true) :
    v.vergoeding .gewoon b w 0 k = min b w ∧ v.vergoeding .gewoon b w g k ≤ w ∧ v.vergoeding .gewoon b w (g + 1) k ≤ v.vergoeding .gewoon b w g k ∧
    { v with mededeling := none }.vergoeding .gewoon b w g k = 0 ∧ v.vergoeding { klein := true } b w g (art6_212_vergoeding s k) = min s k := by
  have hg : Pachtregime.gewoon.geldt { artikel := 350 } = true := by decide
  have hk : ({ klein := true } : Pachtregime).geldt { artikel := 350 } = false := by decide
  refine ⟨by simp [Pachtverbetering.vergoeding, h, hg], ?_, ?_, by simp [Pachtverbetering.vergoeding, Pachtverbetering.vorderbaar, hg], by simp [Pachtverbetering.vergoeding, hk, art6_212_vergoeding]⟩
  · simp only [Pachtverbetering.vergoeding, h, hg, ite_true]; omega
  · simp only [Pachtverbetering.vergoeding, h, hg, ite_true]; omega

/-! ## Schade (art. 7:351 tot en met 7:353) -/

/-- **Een dakpan terugleggen is voor de pachter, maar niet als het dak kapotging doordat de verpachter eerder werk liet liggen.** Bij huur is dat net zo (art. 7:217). -/
theorem art7_351_alsHuur (g : Gebrekfeiten) : kleinePachterHerstelling g = art7_217_voorHuurder g.kleineHerstelling false g.nodigDoorTekortVerpachter ∧
    kleinePachterHerstelling { kleineHerstelling := true } = true ∧ kleinePachterHerstelling { kleineHerstelling := true, nodigDoorTekortVerpachter := true } = false := by
  refine ⟨by simp [kleinePachterHerstelling, art7_217_voorHuurder], by decide, by decide⟩

/-- Schade aan het gepachte (art. 7:352 en 7:353). -/
@[artikel "7:352" 1, artikel "7:352" 2, artikel "7:353"]
structure Pachtschade where
  /-- Wat vaststaat: wie haar maakte, en of dat gedrag een toerekenbare tekortkoming is als de pachter het zelf had gedaan. `none`: de oorzaak is niet opgehelderd. -/
  toedracht : Option (Huurschademaker × Bool) := none
  brand : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:352 lid 1 en 2 en 7:353: is de pachter aansprakelijk? Staat de toedracht vast, dan beslist die, en telt wie het gepachte met zijn goedvinden gebruikt of er is als de pachter zelf. Anders wordt alle schade behalve brandschade vermoed door hem
te komen. -/
@[artikel "7:352" 1, artikel "7:352" 2, artikel "7:353"]
def Pachtschade.aansprakelijk (s : Pachtschade) : Bool := s.toedracht.elim (!s.brand) fun (wie, tekort) => wie != .zonderGoedvinden && tekort

/-- **Een pachter draagt ook onopgehelderde schade aan de buitenkant van een schuur, een huurder niet.** Bij brand geldt voor beiden geen vermoeden. Voor zijn knecht staat de pachter in, voor een inbreker niet. -/
theorem art7_352_353_vermoeden (t : Bool) :
    ({} : Pachtschade).aansprakelijk = true ∧ ({ buitenzijde := true } : Huurschade).aansprakelijk = false ∧ ({ brand := true } : Pachtschade).aansprakelijk = false ∧
    ({ brand := t, toedracht := some (.metGoedvinden, true) } : Pachtschade).aansprakelijk = true ∧ ({ toedracht := some (.huurder, false) } : Pachtschade).aansprakelijk = false ∧
    ({ toedracht := some (.zonderGoedvinden, t) } : Pachtschade).aansprakelijk = false := by cases t <;> decide

/-! ## Werk van de verpachter (art. 7:354) -/

/-- Art. 7:354 lid 1: moet de pachter gelegenheid geven? Bij dringende werkzaamheden, en als de verpachter volgens art. 5:56 iets moet toestaan voor een naburig erf. Zijn aanspraken op prijsvermindering, ontbinding en schadevergoeding houdt hij. -/
@[artikel "7:354" 1]
def art7_354_lid1_gelegenheid (w : Huurwerk) : Bool := w.gedogen

/-- Een verbetering die de verpachter wil aanbrengen (art. 7:354 lid 2 tot en met 4). -/
@[artikel "7:354" 2, artikel "7:354" 3, artikel "7:354" 4]
structure Verpachtersverbetering where
  /-- De toestemming van de pachter. -/
  toestemming : Option Verklaringsvorm := none
  machtiging : Pachtmachtiging := .geen
  noodzakelijkVoorDoelmatigGebruik : Bool := false
  zwaarwichtigBezwaarPachter : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:354 lid 2 en 3: is de verpachter bevoegd? Met schriftelijke toestemming van de pachter of machtiging van de grondkamer. -/
@[artikel "7:354" 2, artikel "7:354" 3]
def Verpachtersverbetering.bevoegd (v : Verpachtersverbetering) : Bool := v.toestemming.any (·.voldoet true) || v.machtiging.werkt

/-- Art. 7:354 lid 3 en 4: mag de grondkamer de verpachter op zijn verzoek machtigen? -/
@[artikel "7:354" 3, artikel "7:354" 4]
def Verpachtersverbetering.magMachtigen (v : Verpachtersverbetering) (verzoek : Bool) : Bool :=
  verzoek && !v.toestemming.any (·.voldoet true) && v.noodzakelijkVoorDoelmatigGebruik && !v.zwaarwichtigBezwaarPachter

/-- Art. 7:354 lid 5, tweede zin: de pachtprijs na de machtiging: herzien, dus hoger of lager, op verzoek van de pachter of de verpachter en als de verbeteringen daartoe aanleiding geven. -/
@[artikel "7:354" 5]
def art7_354_lid5_pachtprijs (m : Pachtmachtiging) (verzoek aanleiding : Bool) (oud : Nat) (herzien : Option Nat) : Nat := if m != .geen && verzoek && aanleiding then herzien.getD oud else oud

/-- **De verpachter mag niet zomaar gaan verbeteren.** Ook hij heeft een brief nodig of een machtiging. Dringend werk moet de pachter toelaten. -/
theorem art7_354_verpachter :
    ({} : Verpachtersverbetering).bevoegd = false ∧ ({ toestemming := some .mondeling } : Verpachtersverbetering).bevoegd = false ∧ ({ toestemming := some .schriftelijk } : Verpachtersverbetering).bevoegd = true ∧
    ({ machtiging := .verleend true } : Verpachtersverbetering).bevoegd = true ∧ ({ machtiging := .verleend false } : Verpachtersverbetering).bevoegd = false ∧ ({ noodzakelijkVoorDoelmatigGebruik := true } : Verpachtersverbetering).magMachtigen true = true ∧
    ({ noodzakelijkVoorDoelmatigGebruik := true, zwaarwichtigBezwaarPachter := true } : Verpachtersverbetering).magMachtigen true = false ∧ ({} : Verpachtersverbetering).magMachtigen true = false ∧
    ({ noodzakelijkVoorDoelmatigGebruik := true } : Verpachtersverbetering).magMachtigen false = false ∧ ({ noodzakelijkVoorDoelmatigGebruik := true, toestemming := some .schriftelijk } : Verpachtersverbetering).magMachtigen true = false ∧ ({ noodzakelijkVoorDoelmatigGebruik := true, toestemming := some .mondeling } : Verpachtersverbetering).magMachtigen true = true ∧
    art7_354_lid5_pachtprijs .geen true true 900 (some 800) = 900 ∧ art7_354_lid5_pachtprijs (.verleend true) true true 900 (some 800) = 800 ∧ art7_354_lid5_pachtprijs (.verleend true) true false 900 (some 800) = 900 ∧ art7_354_lid5_pachtprijs (.verleend true) false true 900 (some 800) = 900 ∧ art7_354_lid5_pachtprijs (.verleend true) true true 900 none = 900 ∧
    art7_354_lid1_gelegenheid .dringend = true ∧ art7_354_lid1_gelegenheid .uitstelbaar = false ∧ art7_354_lid1_gelegenheid (.naburigErf ⟨true, true, true, false⟩) = true := by decide

/-! ## Onderverpachting, melden en dulden (art. 7:355 tot en met 7:357) -/

/-- Art. 7:355: mag de pachter onderverpachten? Alleen met schriftelijke toestemming, of voor een teelt met de machtiging van art. 7:396 lid 4. -/
@[artikel "7:355", artikel "7:396" 4]
def art7_355_onderverpachten (toestemming : Option Verklaringsvorm) (machtiging396 : Pachtmachtiging) : Bool := toestemming.any (·.voldoet true) || machtiging396.werkt

/-- **Een pachter mag niets onderverpachten zonder brief.** Voor bieten in wisselbouw kan de grondkamer de weigering opzijzetten. -/
theorem art7_355_brief : art7_355_onderverpachten none .geen = false ∧ art7_355_onderverpachten (some .mondeling) .geen = false ∧ art7_355_onderverpachten (some .schriftelijk) .geen = true ∧
    art7_355_onderverpachten none (.verleend true) = true ∧ art7_355_onderverpachten none (.verleend false) = false ∧
    art7_396_lid4_machtiging true true bietenland true false = true ∧ art7_396_lid4_machtiging true true akkerZesJaar true false = false := by decide +kernel

/-- Wat de pachter merkt (art. 7:356). -/
@[artikel "7:356"]
inductive Pachtersmelding where
  | gebrekOntdekt
  /-- Derden storen hem in zijn genot. -/
  | stoornis
  /-- Derden beweren enig recht op het gepachte. -/
  | rechtBeweerd
  | ietsAnders
  deriving DecidableEq, Repr

/-- Art. 7:356: de schadevergoeding als de pachter niet onverwijld meldt. Bij een gebrek, een stoornis of een beweerd recht; de regel is die van huur (art. 7:222). -/
@[artikel "7:356"]
def Pachtersmelding.vergoeding (m : Pachtersmelding) (onverwijldGemeld : Bool) (schadeDoorNalaten : Nat) : Nat := if m == .ietsAnders then 0 else art7_222_vergoeding onverwijldGemeld schadeDoorNalaten

/-- **Wie een lekkende sloot of een buurman met een claim verzwijgt, betaalt de schade daarvan.** -/
theorem art7_356_zwijgen (s : Nat) : [Pachtersmelding.gebrekOntdekt, .stoornis, .rechtBeweerd, .ietsAnders].map (·.vergoeding false s) = [s, s, s, 0] ∧ (∀ m : Pachtersmelding, m.vergoeding true s = 0) := by
  refine ⟨rfl, fun m => by cases m <;> rfl⟩

/-- Art. 7:357: moet de pachter het bord en de bezichtiging dulden? Als de verpachter na afloop wil verpachten of verhuren, of het gepachte wil verkopen. `verhuurNaAfloop` staat hier ook voor verpachting. -/
@[artikel "7:357"]
def art7_357_dulden (b : Bezichtigingsdoel) : Bool := b != .anders

/-- **Bij pacht geldt voor kijkers hetzelfde als bij de huur van een huis.** -/
theorem art7_357_alsHuur (b : Bezichtigingsdoel) (o : Object) (h : art3_3_onroerend o = true) : art7_357_dulden b = b.dulden o ∧ art7_357_dulden .verkoop = true ∧ art7_357_dulden .verhuurNaAfloop = true ∧ art7_357_dulden .anders = false := by
  cases b <;> simp [art7_357_dulden, Bezichtigingsdoel.dulden, h]

/-! ## Het einde: opleveren en opvolgen (art. 7:352 lid 3 en 7:358 tot en met 7:360) -/

/-- Wat over de staat bij het begin bekend is, voor één tekort dat er bij het einde is (art. 7:352 lid 3 en 7:358 lid 2). -/
@[artikel "7:352" 3, artikel "7:358" 2]
inductive Pachtbeginstaat where
  /-- Het gaat om een gebouw waarvan partijen een beschrijving opmaakten. `stondErIn`: het tekort staat daar al in. -/
  | gebouwBeschreven (stondErIn : Bool)
  /-- Er is geen beschrijving, of het gaat om land. `tegenbewijs`: de pachter bewees dat het tekort er al was. -/
  | nietBeschreven (tegenbewijs : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:352 lid 3: geldt dat de pachter dit in goede staat ontving? Zonder beschrijving wordt dat vermoed. -/
@[artikel "7:352" 3]
def Pachtbeginstaat.goedOntvangen : Pachtbeginstaat → Bool
  | .gebouwBeschreven stondErIn => !stondErIn
  | .nietBeschreven tegenbewijs => !tegenbewijs

/-- Art. 7:358: moet de pachter dit tekort bij het einde herstellen (lezing 3)? Een geoorloofde verandering niet; ouderdom telt alleen als uitzondering bij een beschreven gebouw. -/
@[artikel "7:358" 1, artikel "7:358" 2]
def Pachtbeginstaat.herstellen (b : Pachtbeginstaat) (geoorloofdeVerandering ouderdom : Bool) : Bool :=
  b.goedOntvangen && !geoorloofdeVerandering && match b with
    | .gebouwBeschreven _ => !ouderdom
    | .nietBeschreven _ => true

/-- **Zonder beschrijving moet de pachter bewijzen dat de schuur al slecht was; bij huur moet de verhuurder bewijzen dat het huis nog goed was.** Het vermoeden draait dus bij het einde van de pacht niet om. -/
theorem art7_358_andersDanHuur :
    (Pachtbeginstaat.nietBeschreven false).herstellen false false = true ∧ (Beginstaat.nietBeschreven false).herstellen false false = false ∧ (Pachtbeginstaat.nietBeschreven true).herstellen false false = false ∧
    (Pachtbeginstaat.gebouwBeschreven true).herstellen false false = false ∧ (Pachtbeginstaat.gebouwBeschreven false).herstellen false false = true ∧ (Pachtbeginstaat.gebouwBeschreven false).herstellen false true = false ∧
    (Pachtbeginstaat.gebouwBeschreven false).herstellen true false = false ∧ (Pachtbeginstaat.nietBeschreven false).herstellen true false = false ∧ (Pachtbeginstaat.nietBeschreven false).herstellen false true = true := by decide

/-- Art. 7:359: wat de pachter betaalt die het gepachte na het einde onrechtmatig houdt: de pachtprijs over die tijd, of zijn hogere schade. -/
@[artikel "7:359"]
def art7_359_vergoeding (onrechtmatig : Bool) (pachtOverDieTijd schade : Nat) : Nat := art7_225_vergoeding onrechtmatig pachtOverDieTijd schade

/-- **Een pachter die blijft zitten, betaalt ten minste de pacht, ook als de verpachter geen schade heeft.** -/
theorem art7_359_tenMinste (p s : Nat) : art7_359_vergoeding true p s = max p s ∧ art7_359_vergoeding false p s = 0 := ⟨(art7_225_blijvenZitten p s).1, rfl⟩

/-- Wie bij een wisseling van pachter schade lijdt. -/
@[artikel "7:360" 1, artikel "7:360" 2]
inductive Bijpachtwissel where
  | afgaandePachter
  | opkomendePachter
  | verpachter
  deriving DecidableEq, Repr

/-- Art. 7:360 lid 1: wie moet meewerken aan het betrekken en verlaten van het gepachte? De afgaande en de opkomende pachter, over en weer. -/
@[artikel "7:360" 1]
def Bijpachtwissel.moetGerieven (b : Bijpachtwissel) : Bool := b != .verpachter

/-- Art. 7:360 lid 2: aan wie de nalatige pachter schadevergoeding schuldig is: aan de andere pachter en aan de verpachter. -/
@[artikel "7:360" 2]
def Bijpachtwissel.vergoedenAan (nalatig : Bijpachtwissel) : List Bijpachtwissel := if nalatig.moetGerieven then [.afgaandePachter, .opkomendePachter, .verpachter].filter (· != nalatig) else []

/-- **De vertrekkende en de komende pachter helpen elkaar, en wie dat nalaat, betaalt de ander én de verpachter.** -/
theorem art7_360_wissel : Bijpachtwissel.afgaandePachter.vergoedenAan = [.opkomendePachter, .verpachter] ∧ Bijpachtwissel.opkomendePachter.vergoedenAan = [.afgaandePachter, .verpachter] ∧ Bijpachtwissel.verpachter.vergoedenAan = [] := by decide

/-! ## Een nieuwe eigenaar (art. 7:361 en 7:362) -/

/-- Art. 7:361 lid 1 en 2: gaat de pacht over op de verkrijger? De regel is die van huur (art. 7:226): overdracht, en een zelfstandig vruchtgebruik, erfpacht of opstal door de verpachter; en overdracht door zijn schuldeiser. -/
@[artikel "7:361" 1, artikel "7:361" 2]
def art7_361_pachtGaatOver (h : Huurhandeling) (door : Vervreemder) : Bool := h.huurGaatOver door

/-- Art. 7:361 lid 1 en 3: gaat dit recht of deze verplichting van de verpachter mee? Alleen wat na de overgang opeisbaar wordt. Lid 3 beperkt waaraan de verkrijger "wordt gebonden", dus alleen verplichtingen: die moeten onmiddellijk verband houden met het
gebruik tegen de tegenprestatie. -/
@[artikel "7:361" 1, artikel "7:361" 3]
def art7_361_voorVerkrijger (isRecht : Bool) (v : Huurverplichting) (overgang : Dag) : Bool := decide (overgang < v.opeisbaar) && (isRecht || v.onmiddellijkVerband)

/-- Art. 7:362: moet de houder van een beperkt recht dat niet onder art. 7:361 lid 1 valt, een uitoefening nalaten die de pachter belemmert? -/
@[artikel "7:362"]
def art7_362_moetNalaten (h : Huurhandeling) (door : Vervreemder) (belemmertPachter : Bool) : Bool := match h with
  | .beperktRecht r _ _ => art3_8_beperkt r && !art7_361_pachtGaatOver h door && belemmertPachter
  | .overdracht => false

/-- **Verkoopt de bank een bestaande erfpacht op verpacht land, dan gaat de pacht mee; vestigt zij er zelf een, dan niet.** Lid 2 stelt alleen "overdracht" door een schuldeiser gelijk; zonder overgang blijft art. 7:362 over. -/
theorem art7_361_lid2_bestaandRecht (belemmert : Bool) :
    art7_361_pachtGaatOver (.beperktRecht .erfpacht true true) .schuldeiserVanVerhuurder = true ∧ art7_361_pachtGaatOver (.beperktRecht .erfpacht true false) .schuldeiserVanVerhuurder = false ∧
    art7_362_moetNalaten (.beperktRecht .erfpacht true true) .schuldeiserVanVerhuurder belemmert = false ∧ art7_362_moetNalaten (.beperktRecht .erfpacht true false) .schuldeiserVanVerhuurder belemmert = belemmert := by
  cases belemmert <;> decide

/-- **Koop breekt geen pacht.** De nieuwe eigenaar krijgt de pacht van na de levering en is gebonden aan wat bij het gebruik van het land hoort. Een nieuw recht van overpad moet om de pachter heen, en
een opstalrecht van een eigenaar die zelf niet de verpachter is ook. -/
theorem art7_361_362_koop (o : Dag) :
    art7_361_pachtGaatOver .overdracht .verhuurder = true ∧ art7_361_pachtGaatOver .overdracht .schuldeiserVanVerhuurder = true ∧ art7_361_pachtGaatOver .overdracht .ander = false ∧
    art7_361_pachtGaatOver (.beperktRecht .erfpacht true) .verhuurder = true ∧ art7_361_pachtGaatOver (.beperktRecht .vruchtgebruik true) .schuldeiserVanVerhuurder = false ∧ art7_361_pachtGaatOver (.beperktRecht .hypotheek true) .verhuurder = false ∧
    art7_361_voorVerkrijger false { opeisbaar := o } o = false ∧ art7_361_voorVerkrijger true { opeisbaar := o } o = false ∧ art7_361_voorVerkrijger false { opeisbaar := o + 1 } o = true ∧
    art7_361_voorVerkrijger false { opeisbaar := o + 1, onmiddellijkVerband := false } o = false ∧ art7_361_voorVerkrijger true { opeisbaar := o + 1, onmiddellijkVerband := false } o = true ∧
    art7_362_moetNalaten (.beperktRecht .erfdienstbaarheid false) .verhuurder true = true ∧ art7_362_moetNalaten (.beperktRecht .erfdienstbaarheid false) .verhuurder false = false ∧ art7_362_moetNalaten (.beperktRecht .erfpacht true) .verhuurder true = false ∧
    art7_362_moetNalaten (.beperktRecht .opstal true) .ander true = true ∧ art7_362_moetNalaten .overdracht .ander true = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩ <;> simp [art7_361_voorVerkrijger]

end Wetgeving.BurgerlijkWetboek
