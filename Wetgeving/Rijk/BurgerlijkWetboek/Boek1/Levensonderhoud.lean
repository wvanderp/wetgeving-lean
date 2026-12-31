import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind

/-!
# Burgerlijk Wetboek Boek 1, titel 17: levensonderhoud (art. 1:392–1:408)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Behoefte en draagkracht zijn bedragen die de rechter vaststelt en komen als invoer binnen (in eurocent). De rekenregels die rechters daarvoor in rapporten hebben afgesproken, staan niet in de wet en dus niet hier.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie moet betalen (art. 1:392–1:396) -/

/-- De band van de betaler met wie levensonderhoud vraagt. -/
@[artikel "1:392" 1, artikel "1:394", artikel "1:395", artikel "1:395a" 2, artikel "1:396" 1, artikel "1:396" 2]
inductive Onderhoudsband where
  | ouder
  /-- Art. 1:394: de verwekker van een kind met alleen een moeder, of de levensgezel die met de verwekking instemde. -/
  | verwekkerOfInstemmend
  /-- Art. 1:395 en 1:395a lid 2: tijdens het huwelijk of partnerschap, en als het kind tot het gezin hoort. -/
  | stiefouder (tijdensHuwelijk kindInGezin : Bool)
  | kind
  /-- De betaler is de schoonzoon of schoondochter. Art. 1:396: niet na ontbinding van zijn huwelijk, en niet tegenover een hertrouwde schoonouder. -/
  | behuwdkind (huwelijkOntbonden schoonouderHertrouwd : Bool)
  /-- De betaler is de schoonouder. Art. 1:396: niet na ontbinding, en niet tegenover een van tafel en bed gescheiden behuwdkind. -/
  | schoonouder (huwelijkOntbonden vanTafelEnBedGescheiden : Bool)
  /-- Grootouders, broers, zussen en verdere familie. -/
  | andereFamilie
  deriving DecidableEq, Repr

/-- Art. 1:392 lid 1 en 2 en 1:394–1:396: bestaat er een plicht jegens iemand van deze leeftijd? Tot 21 jaar hoeft een (stief)kind niet behoeftig te zijn; in alle andere gevallen wel. -/
@[artikel "1:392" 1, artikel "1:392" 2, artikel "1:394", artikel "1:395", artikel "1:395a" 1, artikel "1:395a" 2, artikel "1:396" 1, artikel "1:396" 2, artikel "1:404" 1, artikel "1:404" 2]
def Onderhoudsband.plichtig (o : Onderhoudsband) (leeftijd : Nat) (behoeftig : Bool) : Bool := match o with
  | .ouder | .verwekkerOfInstemmend => decide (leeftijd < 21) || behoeftig
  | .stiefouder tijdens gezin => tijdens && gezin && decide (leeftijd < 21)
  | .kind => behoeftig
  | .behuwdkind ontbonden hertrouwd => behoeftig && !ontbonden && !hertrouwd
  | .schoonouder ontbonden gescheiden => behoeftig && !ontbonden && !gescheiden
  | .andereFamilie => false

/-- **Op de 21ste verjaardag verandert de vraag van "hoeveel kost het" in "kan het kind zichzelf niet redden".** De plicht van een ouder stopt dan niet, zoals vaak wordt gedacht, maar geldt nog alleen bij behoeftigheid. Die van een stiefouder stopt wel: art. 1:395 beperkt haar tot minderjarigen en art. 1:395a
lid 2 tot 21 jaar. -/
theorem art1_395a_eenentwintig (b : Bool) :
    Onderhoudsband.ouder.plichtig 20 false = true ∧ Onderhoudsband.ouder.plichtig 21 b = b ∧ (Onderhoudsband.stiefouder true true).plichtig 21 true = false := by cases b <;> decide

/-- **Een verwekker die niet erkent, betaalt evenveel als een vader**, zonder gezag, omgang of naam. -/
theorem art1_394_alsOuder (l : Nat) (b : Bool) : Onderhoudsband.verwekkerOfInstemmend.plichtig l b = Onderhoudsband.ouder.plichtig l b := rfl

/-- **Een rijke grootvader hoeft zijn kleinkind niets te geven, een schoonzoon zijn schoonmoeder wel** (als zij behoeftig is). -/
theorem art1_392_familie : Onderhoudsband.andereFamilie.plichtig 5 true = false ∧ (Onderhoudsband.behuwdkind false false).plichtig 70 true = true := by decide

/-- Art. 1:392 lid 3: familie hoeft niet te betalen voor zover een (gewezen) echtgenoot of partner dat kan. In eurocent. -/
@[artikel "1:392" 3]
def art1_392_lid3_restbehoefte (behoefte vanEchtgenoot : Nat) : Nat := behoefte - vanEchtgenoot

/-- Art. 1:395b: is het bedrag voor een minderjarige door de rechter bepaald en gold het tot zijn achttiende, dan geldt het daarna door voor levensonderhoud en studie. -/
@[artikel "1:395b"]
def art1_395b_looptDoor (doorRechterBepaald goldTotMeerderjarigheid : Bool) : Bool := doorRechterBepaald && goldTotMeerderjarigheid

/-! ## Hoeveel (art. 1:397–1:400) -/

/-- Art. 1:397 lid 2 (en 1:404 lid 1): verdeel de behoefte over meer plichtigen naar draagkracht; is er te weinig, dan geeft ieder zijn draagkracht. De verhouding tot de gerechtigde, die de wet ook noemt, is een oordeel en telt hier niet mee. Naar beneden afgerond. -/
@[artikel "1:397" 1, artikel "1:397" 2, artikel "1:404" 1]
def art1_397_delen (behoefte : Nat) (draagkracht : List Nat) : List Nat :=
  if draagkracht.sum ≤ behoefte then draagkracht else draagkracht.map fun d => behoefte * d / draagkracht.sum

theorem som_naarRato (b s : Nat) (l : List Nat) : (l.map fun d => b * d / s).sum * s ≤ b * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

/-- **Samen betalen zij nooit meer dan nodig is.** -/
theorem art1_397_nietTeveel (b : Nat) (l : List Nat) : (art1_397_delen b l).sum ≤ b := by
  unfold art1_397_delen
  split
  · assumption
  · rename_i h
    have hs : 0 < l.sum := by omega
    exact Nat.le_of_mul_le_mul_right (som_naarRato b l.sum l) hs

/-- Een behoefte van € 600 bij draagkracht van € 900 en € 300: € 450 en € 150. Bij een behoefte van € 1500 geeft ieder alles wat hij kan. -/
example : art1_397_delen 60000 [90000, 30000] = [45000, 15000] ∧ art1_397_delen 150000 [90000, 30000] = [90000, 30000] := by decide

/-- Art. 1:398: kan de plichtige niet betalen, dan kan de rechtbank bepalen dat hij de ander in huis neemt. Lid 2: ouders kunnen dat voor een behoeftig meerderjarig kind altijd vragen. -/
@[artikel "1:398" 1, artikel "1:398" 2]
def art1_398_inHuis (kanNietBetalen ouderVanBehoeftigMeerderjarigKind : Bool) : Bool := kanNietBetalen || ouderVanBehoeftigMeerderjarigKind

/-- Art. 1:399: matiging wegens wangedrag van de gerechtigde, maar niet voor de kosten van een minderjarig (stief)kind. -/
@[artikel "1:399"]
def art1_399_matigen (gedragMaaktOnredelijk minderjarigKind : Bool) : Bool := gedragMaaktOnredelijk && !minderjarigKind

/-- Wie levensonderhoud van dezelfde persoon krijgt. -/
@[artikel "1:400" 1]
inductive Gerechtigde where
  /-- Kind of stiefkind onder de 21. -/
  | kindTot21
  | echtgenootOfGewezen
  | ouder
  /-- Kind of stiefkind van 21 of ouder. -/
  | kindVanaf21
  | behuwdkindOfSchoonouder
  deriving DecidableEq, Repr

/-- Art. 1:400 lid 1: de drie rangen bij te weinig draagkracht. -/
@[artikel "1:400" 1]
def Gerechtigde.rang : Gerechtigde → Nat
  | .kindTot21 => 1
  | .echtgenootOfGewezen | .ouder | .kindVanaf21 => 2
  | .behuwdkindOfSchoonouder => 3

/-- Wat er per rang overblijft: de eerste rang gaat geheel voor, dan de tweede, dan de derde. Over verdeling binnen een rang zegt de wet niets. -/
@[artikel "1:400" 1]
def art1_400_perRang (draagkracht behoefte1 behoefte2 behoefte3 : Nat) : Nat × Nat × Nat :=
  let a := min draagkracht behoefte1
  let b := min (draagkracht - a) behoefte2
  (a, b, min (draagkracht - a - b) behoefte3)

/-- **Een ex krijgt pas iets als alle kinderen onder de 21 volledig zijn voorzien**, ook kinderen uit een nieuwe relatie en stiefkinderen. -/
theorem art1_400_kinderenEerst (d a b c : Nat) (h : 0 < (art1_400_perRang d a b c).2.1) : (art1_400_perRang d a b c).1 = a := by
  simp only [art1_400_perRang] at *; omega

/-- Er wordt nooit meer verdeeld dan de draagkracht. -/
theorem art1_400_grens (d a b c : Nat) : (art1_400_perRang d a b c).1 + (art1_400_perRang d a b c).2.1 + (art1_400_perRang d a b c).2.2 ≤ d := by
  simp only [art1_400_perRang]; omega

/-- Art. 1:400 lid 2: afzien van wettelijk levensonderhoud is nietig. Alleen gewezen echtgenoten kunnen er voor na de scheiding van afzien (art. 1:158). -/
@[artikel "1:400" 2]
def art1_400_afstandGeldig (tussenExEchtgenotenNaarArt158 : Bool) : Bool := tussenExEchtgenotenNaarArt158

/-! ## Wijziging, indexering en verjaring (art. 1:401–1:403) -/

/-- Wat iemand wil laten wijzigen. -/
@[artikel "1:401" 1, artikel "1:401" 2, artikel "1:401" 3, artikel "1:401" 4, artikel "1:401" 5]
inductive Onderhoudsvaststelling where
  | uitspraak
  | overeenkomst
  /-- De termijn van partneralimentatie; `afgesproken`: volgens art. 1:158 en schriftelijk is overeengekomen dat de gewone maatstaf van lid 1 geldt (lid 3). -/
  | termijn (afgesprokenLid1 : Bool)
  deriving DecidableEq, Repr

/-- Waarom. -/
structure Wijzigingsfeiten where
  /-- Lid 1: door gewijzigde omstandigheden voldoet het bedrag niet meer aan de wettelijke maatstaven. -/
  gewijzigd : Bool := false
  /-- Lid 2: zo ingrijpend dat handhaving niet kan worden gevergd. -/
  zeerIngrijpend : Bool := false
  /-- Lid 4: de uitspraak steunde van begin af aan op onjuiste of onvolledige gegevens. -/
  onjuisteGegevens : Bool := false
  /-- Lid 5: grove miskenning van de maatstaven bij de overeenkomst. -/
  groveMiskenning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:401 lid 1–5. -/
@[artikel "1:401" 1, artikel "1:401" 2, artikel "1:401" 3, artikel "1:401" 4, artikel "1:401" 5]
def Onderhoudsvaststelling.wijzigbaar (o : Onderhoudsvaststelling) (f : Wijzigingsfeiten) : Bool := match o with
  | .uitspraak => f.gewijzigd || f.onjuisteGegevens
  | .overeenkomst => f.gewijzigd || f.groveMiskenning
  | .termijn afgesproken => f.zeerIngrijpend || (afgesproken && f.gewijzigd)

/-- **Een fout van de rechter is te herstellen, een eigen vergissing in een overeenkomst alleen als zij grof is.** -/
theorem art1_401_vergissing : Onderhoudsvaststelling.uitspraak.wijzigbaar { onjuisteGegevens := true } = true ∧ Onderhoudsvaststelling.overeenkomst.wijzigbaar { onjuisteGegevens := true } = false := by decide

/-- Art. 1:401 lid 2, slot: verlengen van de termijn kan niet als de rechter dat uitsloot, en alleen op een verzoek binnen drie maanden na het einde (art. 1:157 lid 7). -/
@[artikel "1:401" 2]
def art1_401_verlengen (uitgesloten : Bool) (einde verzoek : Dag) : Bool := !uitgesloten && decide (verzoek ≤ Kalender.maandenLater einde 3)

/-- Art. 1:402: de rechter bepaalt vanaf welke dag het bedrag geldt en hoe vaak het wordt betaald; achterstand kan hij in termijnen laten voldoen. -/
@[artikel "1:402" 1, artikel "1:402" 2, artikel "1:402" 3]
inductive Betaalritme where
  | wekelijks
  | maandelijks
  | driemaandelijks
  deriving DecidableEq, Repr

/-- Art. 1:402a lid 4: het percentage afgerond op tienden. `honderdsten` is het verschil in het loonindexcijfer in honderdsten van een procent; een vijf gaat naar beneden. -/
@[artikel "1:402a" 1, artikel "1:402a" 3, artikel "1:402a" 4]
def art1_402a_tienden (honderdsten : Nat) : Nat := (honderdsten + 4) / 10

/-- **2,25 procent wordt 2,2 en 2,26 wordt 2,3**: gewoon afronden zou van 2,25 ook 2,3 maken. -/
theorem art1_402a_afronding : art1_402a_tienden 225 = 22 ∧ art1_402a_tienden 226 = 23 := by decide

/-- Art. 1:402a lid 1, 2 en 5: het bedrag na een aantal keren 1 januari, met per jaar de factor in duizendsten (1062 is plus 6,2 procent). Een daling is niet uitgesloten: dan is de factor kleiner dan 1000. Is de indexering uitgesloten (lid 5), dan blijft het bedrag gelijk. -/
@[artikel "1:402a" 1, artikel "1:402a" 2, artikel "1:402a" 5]
def art1_402a_geindexeerd (bedrag : Nat) (factoren : List Nat) (uitgesloten : Bool := false) : Nat :=
  if uitgesloten then bedrag else factoren.foldl (fun b f => b * f / 1000) bedrag

/-- € 500 na twee jaar met plus 3,4 en plus 6,2 procent. Zonder dat iemand iets doet: de wijziging werkt van rechtswege. -/
example : art1_402a_geindexeerd 50000 [1034, 1062] = 54905 := by decide

/-- Art. 1:402a lid 6–8: bij een eigen regeling kan de rechter bepalen welke gegevens de betaler geeft. Intrekken van een uitsluiting zonder eigen regeling kan alleen op een grond van art. 1:401. De executie volgt het geïndexeerde bedrag. -/
@[artikel "1:402a" 6, artikel "1:402a" 7, artikel "1:402a" 8]
def art1_402a_intrekken (eigenRegeling grondVan401 : Bool) : Bool := eigenRegeling || grondVan401

/-- Art. 1:403: over tijd die bij het verzoek al meer dan vijf jaar voorbij was, is niets verschuldigd. -/
@[artikel "1:403"]
def art1_403_verschuldigd (tijdvak verzoek : Dag) : Bool := decide (verzoek ≤ Kalender.jarenLater tijdvak 5)

/-! ## Kinderalimentatie en inning (art. 1:208 en 1:404–1:408) -/

/-- Waarin een ouder voor zijn kind bijdraagt. -/
@[artikel "1:208", artikel "1:395a" 1, artikel "1:404" 1]
inductive Kinderbijdrage where
  /-- Art. 1:404: voor een minderjarig kind. -/
  | verzorgingEnOpvoeding
  /-- Art. 1:395a: voor een meerderjarig kind tot 21 jaar. -/
  | levensonderhoudEnStudie
  deriving DecidableEq, Repr

/-- Art. 1:208: "Bij de uitspraak waarbij het ouderschap wordt vastgesteld", kan de rechter "op een daartoe strekkend verzoek" (`verzocht`) meteen een bijdrage toekennen. Welke, hangt af van de leeftijd van het kind bij de uitspraak:
als ouder is hij tot 21 jaar plichtig, ook als het kind niet behoeftig is. -/
@[artikel "1:208"]
def Vaststellingsverzoek.bijdrage (v : Vaststellingsverzoek) (verzocht : Bool) : Option Kinderbijdrage :=
  if !(v.toewijsbaar && verzocht && v.kindOverleden.isNone) then none
  else if art1_233_minderjarig v.geboren v.uitspraak then some .verzorgingEnOpvoeding
  else if Onderhoudsband.ouder.plichtig (v.geboren.volleJaren v.uitspraak) false then some .levensonderhoudEnStudie else none

/-- **Wijst de rechter de vaststelling af, dan is er ook geen bijdrage.** Bij toewijzing krijgt een kind van zeventien verzorging en opvoeding, een van twintig levensonderhoud en studie, en een van 21 niets. -/
theorem art1_208_welke :
    let v (geboren : Datum) : Vaststellingsverzoek := { door := .kind, grond := some .verwekker, ouderGeboren := ⟨1975, 1, 1⟩, geboren := geboren, verzoek := ⟨2024, 2, 9⟩ }
    (v ⟨2006, 2, 10⟩).bijdrage true = some .verzorgingEnOpvoeding ∧ (v ⟨2006, 2, 9⟩).bijdrage true = some .levensonderhoudEnStudie ∧ (v ⟨2003, 2, 10⟩).bijdrage true = some .levensonderhoudEnStudie ∧
      (v ⟨2003, 2, 9⟩).bijdrage true = none ∧ (v ⟨2006, 2, 10⟩).bijdrage false = none ∧ { v ⟨2006, 2, 10⟩ with aantalOuders := 2 }.bijdrage true = none := by decide +kernel

/-- Art. 1:406 lid 1 en 2 en 1:407: komt een ouder of stiefouder tekort, dan bepaalt de rechtbank op verzoek het bedrag, ook tegelijk met een beslissing over het gezag. -/
@[artikel "1:406" 1, artikel "1:406" 2, artikel "1:407"]
def art1_406_bepalen (komtTekort verzoekAndereOuderOfVoogd : Bool) : Bool := komtTekort && verzoekAndereOuderOfVoogd

/-- **Voor kinderalimentatie van een verwekker heeft de voogd geen machtiging nodig, voor andere procedures wel** (art. 1:406a tegenover 1:349). -/
@[artikel "1:406a"]
theorem art1_406a_vrij : art1_349_ontvankelijk false true = true ∧ art1_349_ontvankelijk false false = false := by decide

/-- Art. 1:408 lid 1: aan wie wordt betaald. -/
@[artikel "1:408" 1]
inductive Betaaladres where
  | verzorgendeOuderOfVoogd
  | kindZelf
  deriving DecidableEq, Repr

@[artikel "1:408" 1]
def art1_408_betalenAan (kindMinderjarig : Bool) : Betaaladres := if kindMinderjarig then .verzorgendeOuderOfVoogd else .kindZelf

/-- Een verzoek aan het Landelijk Bureau Inning Onderhoudsbijdragen (LBIO). -/
@[artikel "1:408" 2, artikel "1:408" 4]
structure Inningsverzoek where
  verzoek : Dag
  doorGerechtigde : Bool := true
  /-- De dag van een aannemelijk gemaakte tekortkoming. -/
  achterstandOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:408 lid 2 en 4: op verzoek van de gerechtigde alleen bij een tekortkoming in de zes maanden ervoor; op verzoek van de plichtige of samen altijd. -/
@[artikel "1:408" 2, artikel "1:408" 4]
def Inningsverzoek.inbehandeling (i : Inningsverzoek) : Bool :=
  !i.doorGerechtigde || i.achterstandOp.any fun a => decide (a ≤ i.verzoek) && decide (i.verzoek ≤ Kalender.maandenLater a 6)

/-- Lid 4, slot: het LBIO int alleen wat hoogstens zes maanden voor het verzoek verschuldigd werd. -/
@[artikel "1:408" 4]
def Inningsverzoek.intPost (i : Inningsverzoek) (verschuldigdOp : Dag) : Bool := !i.doorGerechtigde || decide (i.verzoek ≤ Kalender.maandenLater verschuldigdOp 6)

/-- **Wie een jaar wacht met het LBIO, moet de eerste maanden zelf innen.** Een post van februari 2023 valt buiten een verzoek van februari 2024, een post van september niet. -/
theorem art1_408_wachten :
    let i : Inningsverzoek := { verzoek := Datum.nr ⟨2024, 2, 9⟩, achterstandOp := some (Datum.nr ⟨2024, 2, 1⟩) }
    i.inbehandeling = true ∧ i.intPost (Datum.nr ⟨2023, 2, 15⟩) = false ∧ i.intPost (Datum.nr ⟨2023, 9, 1⟩) = true := by decide +kernel

/-- Lid 3 en 5: inning met kosten kan vanaf de veertiende dag na verzending van de aankondiging; de kosten komen boven op het bedrag, volgens een AMvB. -/
@[artikel "1:408" 3, artikel "1:408" 5]
def art1_408_bevoegdVanaf (briefVerzonden : Dag) : Dag := briefVerzonden + 14

/-- Lid 6: de inning stopt pas na een half jaar regelmatig betalen; bij elke volgende inning op verzoek van de gerechtigde verdubbelt dat. In maanden. -/
@[artikel "1:408" 6]
def art1_408_betaaltermijn (eerdereInningen : Nat) : Nat := 6 * 2 ^ eerdereInningen

/-- Na drie keer eerder inning zit de betaler vier jaar vast aan het LBIO. -/
example : art1_408_betaaltermijn 3 = 48 := by decide

/-- Lid 7, 8 en 9: na de meerderjarigheid loopt de inning door voor het kind zelf; tien jaar na zijn 21ste verjaardag mag het LBIO stoppen. Voor partneralimentatie is dat tien jaar na het verzoek (lid 13). -/
@[artikel "1:408" 7, artikel "1:408" 9, artikel "1:408" 13]
def art1_408_magStoppen (beginpunt op : Dag) : Bool := decide (Kalender.jarenLater beginpunt 10 ≤ op)

/-- Lid 10: een betaling gaat eerst naar de kosten, dan naar de verschenen rente, dan naar het onderhoud. Wat er van elk wordt voldaan. -/
@[artikel "1:408" 8, artikel "1:408" 10]
def art1_408_toerekenen (betaling kosten rente onderhoud : Nat) : Nat × Nat × Nat := art1_400_perRang betaling kosten rente onderhoud

/-- **Wie het maandbedrag betaalt maar niet de inningskosten, blijft achterstand houden**: de kosten gaan voor, dus van € 300 komt bij € 45 kosten € 255 bij het kind. -/
theorem art1_408_kostenEerst : art1_408_toerekenen 30000 4500 0 30000 = (4500, 0, 25500) := by decide

/-- Lid 11–13: het LBIO betaalt door aan de rechthebbende, procedeert kosteloos zoals de raad (art. 1:243 lid 2–4), en int ook partneralimentatie uit een rechterlijke uitspraak. -/
@[artikel "1:408" 11, artikel "1:408" 12, artikel "1:408" 13]
def art1_408_voorPartner (lid : Nat) : Bool := decide (1 ≤ lid) && decide (lid ≤ 12) && !([1, 7, 11].contains lid)

vereist WetboekVanBurgerlijkeRechtsvordering art "822" lid 1 voor art1_408_betalenAan omdat "art. 1:408 lid 1: de voorlopige voorziening"

end Wetgeving.BurgerlijkWetboek
