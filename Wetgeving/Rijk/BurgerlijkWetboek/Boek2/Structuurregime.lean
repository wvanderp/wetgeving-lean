import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Kapitaalvennootschap
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling

/-!
# Burgerlijk Wetboek Boek 2: het structuurregime, wat coöperatie, nv en bv delen

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Een grote rechtspersoon met een ondernemingsraad krijgt een raad van commissarissen met eigen bevoegdheden: art. 2:63a–2:63j (coöperatie en onderlinge) en art. 2:152–2:164a
(naamloze vennootschap). Art. 2:262–2:274a (besloten vennootschap) lijken er sterk op en kunnen met dezelfde definities worden uitgewerkt.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeOndernemingsraden (Instellingsgrond Onderneming)

/-! ## De afhankelijke maatschappij (art. 2:63a en 2:152) -/

/-- Art. 2:63a en 2:152: `houder` en zijn afhankelijke maatschappijen `as` maken `v` samen afhankelijk: zij verschaffen "ten minste de helft van het geplaatste kapitaal", of een van
hen is volledig aansprakelijke vennoot van een vennootschap met een ingeschreven onderneming. `ookViaAfhankelijke`: bij art. 2:152 telt ook een afhankelijke maatschappij als
vennoot, bij art. 2:63a alleen de coöperatie zelf. Art. 2:24d zegt welke aandelen meetellen; dat is voor beide artikelen gelijk.
Onder a staat alleen "voor eigen rekening … verschaffen", in art. 2:24c "verschaffen of doen verschaffen". Gekozen is om aandelen die een ander voor zijn rekening houdt ook hier bij
hem te tellen (`Concern.kapitaalVan`), want zij zijn voor zijn rekening. Andere lezing: alleen wie zelf verschaft. -/
@[artikel "2:63a", artikel "2:152"]
def Concern.afhankelijkVan (c : Concern) (ookViaAfhankelijke : Bool) (ingeschreven : List Nat) (houder : Nat) (as : List Nat) (v : Vennootschap) : Bool :=
  let k := c.kapitaalVan "63a" (houder :: as) v.nr
  decide (0 < k ∧ c.geplaatstVoor "63a" v ≤ 2 * k) ||
    (ingeschreven.contains v.nr && (c.samen (if ookViaAfhankelijke then houder :: as else [houder]) v.nr).any (·.volledigAansprakelijk))

/-- Art. 2:63a en 2:152: alle afhankelijke maatschappijen. Er wordt net zo vaak opnieuw gekeken als er vennootschappen zijn. -/
@[artikel "2:63a", artikel "2:152"]
def Concern.afhankelijke (c : Concern) (ookViaAfhankelijke : Bool) (ingeschreven : List Nat) (houder : Nat) : List Nat :=
  c.vennootschappen.foldl (fun as _ => (c.vennootschappen.filter fun v => v.nr != houder && c.afhankelijkVan ookViaAfhankelijke ingeschreven houder as v).map (·.nr)) []

/-- Moeder 1 heeft precies de helft van 2; 2 is beherend vennoot van commanditaire vennootschap 3. -/
def voorbeeldAfhankelijk : Concern :=
  { vennootschappen := [⟨1, 100, 0, 0, 1000⟩, ⟨2, 100, 0, 0, 1000⟩, ⟨3, 0, 0, 0, 0⟩]
    belangen := [{ houder := 1, van := 2, stemmen := 50, kapitaal := 500 }, { houder := 2, van := 3, volledigAansprakelijk := true }] }

/-- **Met precies de helft is een maatschappij afhankelijk, maar nog geen dochter.** Art. 2:24a vraagt meer dan de helft van de stemmen, art. 2:63a en 2:152 de helft van het kapitaal.
-/
theorem afhankelijk_geenDochter : (voorbeeldAfhankelijk.afhankelijke true [3] 1).contains 2 = true ∧ (voorbeeldAfhankelijk.dochters 1).contains 2 = false := by decide

/-- **De cv van een dochterbedrijf telt bij de nv mee en bij de coöperatie niet.** Art. 2:152 onder b noemt ook "een afhankelijke maatschappij" als vennoot, art. 2:63a onder b niet. Is
de onderneming van de cv niet ingeschreven, dan telt zij nergens. -/
theorem afhankelijk_viaVennoot : (voorbeeldAfhankelijk.afhankelijke true [3] 1).contains 3 = true ∧ (voorbeeldAfhankelijk.afhankelijke false [3] 1).contains 3 = false ∧
    (voorbeeldAfhankelijk.afhankelijke true [] 1).contains 3 = false ∧ (voorbeeldAfhankelijk.afhankelijke false [3] 2).contains 3 = true := by decide

/-- **Statutair stemloze aandelen in een bv tellen hier wel mee, bij de dochtertoets niet** (art. 2:24d lid 2). -/
theorem afhankelijk_stemloos : StemrechtVoorTelling.statutairStemloosBv.teltMee "63a" = true ∧ StemrechtVoorTelling.statutairStemloosBv.teltMee "152" = true ∧
    StemrechtVoorTelling.statutairStemloosBv.teltMee "24a" = false := by decide

/-! ## Groot genoeg (art. 2:63b en 2:153) -/

/-- Een onderneming van de rechtspersoon of van een afhankelijke maatschappij, en of zij "een ondernemingsraad heeft ingesteld". Dat is een eigen feit: een werkgever kan verplicht zijn en toch geen raad hebben. -/
@[artikel "2:63b" 2, artikel "2:63e", artikel "2:153" 2, artikel "2:157" 1]
structure Raadsonderneming where
  onderneming : Onderneming
  ingesteld : Bool

/-- De grond waarop de ingestelde raad volgens de Wet op de ondernemingsraden bestaat; `none`: er is geen raad, of die wet geldt niet voor hem. -/
@[artikel "2:63b" 2, artikel "2:63e", artikel "2:153" 2, artikel "2:157" 1]
def Raadsonderneming.raad (r : Raadsonderneming) (op : Dag) : Option Instellingsgrond := if r.ingesteld then r.onderneming.grond op else none

/-- De stand van een rechtspersoon met zijn afhankelijke maatschappijen. -/
@[artikel "2:63b" 2, artikel "2:63b" 4, artikel "2:153" 2, artikel "2:153" 5]
structure Structuurstand where
  /-- Onder a: het eigen vermogen (coöperatie), of het geplaatste kapitaal met de reserves (vennootschap), volgens de balans met toelichting. -/
  vermogen : Nat
  /-- Lid 4 of 5: gedane en nog te doen inbreng van geldschieters in afhankelijke commanditaire vennootschappen, voor zover niet al meegeteld. -/
  geldschieting : Nat := 0
  /-- Onder b: de ondernemingsraden die de rechtspersoon en de afhankelijke maatschappijen hebben ingesteld, elk met de grond (`Raadsonderneming.raad`). -/
  raden : List Instellingsgrond := []
  /-- Onder c: het gewone aantal werknemers in Nederland, samen. -/
  werknemersInNederland : Nat
  deriving DecidableEq, Repr

/-- Art. 2:63b lid 2 en 2:153 lid 2: de drie voorwaarden. `grensbedrag`: het bij koninklijk besluit vastgestelde bedrag. -/
@[artikel "2:63b" 2, artikel "2:63b" 4, artikel "2:153" 2, artikel "2:153" 5]
def Structuurstand.groot (s : Structuurstand) (grensbedrag : Nat) : Bool :=
  decide (grensbedrag ≤ s.vermogen + s.geldschieting) && s.raden.contains .wet && decide (100 ≤ s.werknemersInNederland)

/-- **Alle drie de voorwaarden tellen**: honderd werknemers wel, 99 niet, en precies het grensbedrag is genoeg. Geld van stille vennoten in een cv telt mee. -/
theorem structuur_grenzen (g : Nat) : Structuurstand.groot { vermogen := g, raden := [.wet], werknemersInNederland := 100 } g = true ∧
    Structuurstand.groot { vermogen := g, raden := [.wet], werknemersInNederland := 99 } g = false ∧
    Structuurstand.groot { vermogen := g, raden := [.wet], werknemersInNederland := 100 } (g + 1) = false ∧
    Structuurstand.groot { vermogen := g, geldschieting := 1, raden := [.wet], werknemersInNederland := 100 } (g + 1) = true ∧
    Structuurstand.groot { vermogen := g, raden := [], werknemersInNederland := 100 } g = false := by simp [Structuurstand.groot]

/-- **Een vrijwillige ondernemingsraad maakt een bedrijf niet structuurplichtig.** De raad moet "krachtens wettelijke verplichting" zijn ingesteld: bij vijftig mensen volgens art. 2
van de Wet op de ondernemingsraden. Een raad van een bedrijf met 49 mensen telt dus niet, ook niet als een cao haar voorschrijft. Een bedrijf dat de verplichte raad nooit instelde, telt ook niet. -/
theorem structuur_vrijwilligeRaad (d : Dag) : let r (n : Nat) (cao ingesteld : Bool) : Raadsonderneming := ⟨{ personen := n, caoVerplicht := cao, vrijwillig := some ⟨some d⟩ }, ingesteld⟩
    let groot (r : Raadsonderneming) := Structuurstand.groot { vermogen := 100, raden := (r.raad d).toList, werknemersInNederland := 150 } 100
    groot (r 50 false true) = true ∧ groot (r 50 false false) = false ∧ groot (r 49 false true) = false ∧ groot (r 49 true true) = false := by
  simp [Structuurstand.groot, Raadsonderneming.raad, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp]

/-- Het naaste veelvoud van een miljoen, bij precies de helft naar boven. -/
def naasteMiljoen (b : Nat) : Nat := (b + 500000) / 1000000 * 1000000

/-- Art. 2:63b lid 3 en 2:153 lid 4: het nieuwe grensbedrag in euro. `basis` is het bedrag op de aangewezen begindatum, `indexNu / indexBasis` de ontwikkeling van het prijsindexcijfer
sindsdien. Het verandert hooguit eens in de twee jaar, en niet als het onafgeronde bedrag minder dan een miljoen verschilt van het laatst vastgestelde. -/
@[artikel "2:63b" 3, artikel "2:153" 4]
def nieuwGrensbedrag (laatst : Nat) (laatstOp : Dag) (basis indexBasis indexNu : Nat) (op : Dag) : Nat :=
  let bedrag := basis * indexNu
  if op < Kalender.jarenLater laatstOp 2 || decide (bedrag < (laatst + 1000000) * indexBasis ∧ laatst * indexBasis < bedrag + 1000000 * indexBasis) then laatst else naasteMiljoen (bedrag / indexBasis)

/-- **Het grensbedrag springt met hele miljoenen en niet vaker dan eens in de twee jaar.** Een stijging van 900.000 euro doet niets; een van 1,6 miljoen wordt twee miljoen. -/
theorem grensbedrag_sprong : let d := Datum.nr ⟨2024, 1, 1⟩
    nieuwGrensbedrag 16000000 d 16000000 1000 1100 (Datum.nr ⟨2026, 1, 1⟩) = 18000000 ∧ nieuwGrensbedrag 16000000 d 16000000 1000 1100 (Datum.nr ⟨2025, 12, 31⟩) = 16000000 ∧
    nieuwGrensbedrag 16000000 d 16000000 10000 10562 (Datum.nr ⟨2026, 1, 1⟩) = 16000000 ∧ nieuwGrensbedrag 16000000 d 16000000 1000 900 (Datum.nr ⟨2026, 1, 1⟩) = 14000000 ∧
    nieuwGrensbedrag 16000000 d 30000001 2 1 (Datum.nr ⟨2026, 1, 1⟩) = 16000000 ∧ nieuwGrensbedrag 16000000 d 30000000 2 1 (Datum.nr ⟨2026, 1, 1⟩) = 15000000 := by
  decide +kernel

/-! ## De opgaaf en de drie jaar (art. 2:63b, 2:63c, 2:153 en 2:154) -/

/-- De opgaaf bij het handelsregister dat de rechtspersoon groot is. -/
@[artikel "2:63b" 1, artikel "2:63c" 1, artikel "2:63c" 2, artikel "2:153" 1, artikel "2:154" 1, artikel "2:154" 2]
structure Structuuropgaaf where
  /-- De dag vanaf wanneer de opgaaf is ingeschreven; een onterechte doorhaling die ongedaan is gemaakt, onderbreekt niet. -/
  ingeschreven : Dag
  /-- De dag waarop de opgaaf terecht is doorgehaald, omdat niet meer aan de voorwaarden is voldaan. -/
  doorgehaald : Option Dag := none
  /-- De dag waarop de rechtspersoon na de doorhaling opnieuw tot opgaaf verplicht werd. -/
  opnieuwPlichtig : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:63b lid 1 en 2:153 lid 1: de opgaaf is op tijd: binnen twee maanden na de vaststelling van de jaarrekening. -/
@[artikel "2:63b" 1, artikel "2:153" 1]
def opgaafOpTijd (vastgesteld : Dag) (opgaaf : Option Dag) : Bool := binnenTermijn vastgesteld (.maanden 2) opgaaf

/-- Wat het bestuursverslag over de opgaaf meldt. -/
@[artikel "2:63b" 1, artikel "2:153" 1]
inductive Opgaafmelding where
  | datumOpgaaf | doorhaling
  deriving DecidableEq, Repr

/-- Art. 2:63b lid 1 en 2:153 lid 1, tweede zin: elk bestuursverslag noemt de datum van de opgaaf tot de statuten zijn aangepast; het eerste verslag na een doorhaling meldt die. -/
@[artikel "2:63b" 1, artikel "2:153" 1]
def verslagmeldingen (ingeschreven statutenAangepast eersteVerslagNaDoorhaling : Bool) : List Opgaafmelding :=
  (if ingeschreven && !statutenAangepast then [.datumOpgaaf] else []) ++ if eersteVerslagNaDoorhaling then [.doorhaling] else []

/-- Art. 2:63c lid 1 en 2 en 2:154 lid 1 en 2: het regime geldt op deze dag: drie jaar onafgebroken ingeschreven, en na een doorhaling nog tot drie jaar voorbij zijn waarin geen nieuwe
opgaaf verplicht werd. -/
@[artikel "2:63c" 1, artikel "2:63c" 2, artikel "2:154" 1, artikel "2:154" 2]
def Structuuropgaaf.regimeGeldt (o : Structuuropgaaf) (op : Dag) : Bool :=
  let begin_ := Kalender.jarenLater o.ingeschreven 3
  decide (begin_ ≤ op) && o.doorgehaald.all fun d =>
    decide (begin_ ≤ d) && (decide (op < Kalender.jarenLater d 3) || o.opnieuwPlichtig.any (· < Kalender.jarenLater d 3))

/-- Art. 2:63c lid 3 en 2:154 lid 3: de statuten zijn op tijd aangepast: uiterlijk op de dag waarop het regime gaat gelden. Is de opgaaf voor die dag terecht doorgehaald, dan gaat het nooit gelden en is er niets aan te passen. -/
@[artikel "2:63c" 3, artikel "2:154" 3]
def Structuuropgaaf.statutenOpTijd (o : Structuuropgaaf) (aangepast : Option Dag) : Bool :=
  let begin_ := Kalender.jarenLater o.ingeschreven 3
  o.doorgehaald.any (· < begin_) || aangepast.any (· ≤ begin_)

/-- **Drie jaar erin en drie jaar eruit.** Ingeschreven op 1 juli 2020 geldt het regime vanaf 1 juli 2023. Krimpt het bedrijf en volgt doorhaling op 1 september 2025, dan geldt het nog
tot 1 september 2028, en langer als het bedrijf voor die dag weer groeit. Een doorhaling binnen de eerste drie jaar voorkomt alles. -/
theorem structuur_drieJaar : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    let d : Structuuropgaaf := { o with doorgehaald := some (Datum.nr ⟨2025, 9, 1⟩) }
    o.regimeGeldt (Datum.nr ⟨2023, 6, 30⟩) = false ∧ o.regimeGeldt (Datum.nr ⟨2023, 7, 1⟩) = true ∧ d.regimeGeldt (Datum.nr ⟨2028, 8, 31⟩) = true ∧
    d.regimeGeldt (Datum.nr ⟨2028, 9, 1⟩) = false ∧ ({ d with opnieuwPlichtig := some (Datum.nr ⟨2028, 7, 1⟩) } : Structuuropgaaf).regimeGeldt (Datum.nr ⟨2030, 1, 1⟩) = true ∧
    ({ d with opnieuwPlichtig := some (Datum.nr ⟨2028, 9, 1⟩) } : Structuuropgaaf).regimeGeldt (Datum.nr ⟨2030, 1, 1⟩) = false ∧
    ({ o with doorgehaald := some (Datum.nr ⟨2023, 6, 30⟩) } : Structuuropgaaf).regimeGeldt (Datum.nr ⟨2024, 1, 1⟩) = false ∧
    o.statutenOpTijd (some (Datum.nr ⟨2023, 7, 1⟩)) = true ∧ o.statutenOpTijd (some (Datum.nr ⟨2023, 7, 2⟩)) = false ∧
    ({ o with doorgehaald := some (Datum.nr ⟨2023, 6, 30⟩) } : Structuuropgaaf).statutenOpTijd none = true ∧ ({ o with doorgehaald := some (Datum.nr ⟨2023, 7, 1⟩) } : Structuuropgaaf).statutenOpTijd none = false := by decide +kernel

/-- **De opgaaf volgt binnen twee maanden op de jaarrekening, en het bestuursverslag blijft haar noemen tot de statuten kloppen.** -/
theorem opgaaf_twee_maanden : let v := Datum.nr ⟨2026, 6, 15⟩
    opgaafOpTijd v (some (Datum.nr ⟨2026, 8, 17⟩)) = true ∧ opgaafOpTijd v (some (Datum.nr ⟨2026, 8, 18⟩)) = false ∧ opgaafOpTijd v none = false ∧
    verslagmeldingen true false false = [.datumOpgaaf] ∧ verslagmeldingen true true false = [] ∧ verslagmeldingen false false true = [.doorhaling] := by decide +kernel

/-! ## Het regime vrijwillig (art. 2:63e en 2:157) -/

/-- Art. 2:63e en 2:157 lid 1: de statutaire regeling van een rechtspersoon waarvoor het regime niet verplicht is, heeft op deze dag kracht: zolang zij of een afhankelijke
maatschappij een ondernemingsraad "heeft ingesteld" waarop de Wet op de ondernemingsraden van toepassing is. De grond doet er hier niet toe. -/
@[artikel "2:63e", artikel "2:157" 1]
def vrijwilligRegimeGeldt (inStatuten : Bool) (ondernemingen : List Raadsonderneming) (op : Dag) : Bool := inStatuten && ondernemingen.any fun r => (r.raad op).isSome

/-- **Voor het vrijwillige regime is een vrijwillige raad wel genoeg.** Hij moet dan wel zijn gemeld bij de bedrijfscommissie; anders is de wet niet op hem van toepassing. Verdwijnt de
raad, dan verliest de regeling in de statuten haar gelding, ook bij een bedrijf dat een raad moet hebben. -/
theorem vrijwilligRegime_raad (d : Dag) : vrijwilligRegimeGeldt true [⟨{ personen := 20, vrijwillig := some ⟨some d⟩ }, true⟩] d = true ∧
    vrijwilligRegimeGeldt true [⟨{ personen := 20, vrijwillig := some ⟨none⟩ }, true⟩] d = false ∧ vrijwilligRegimeGeldt true [⟨{ personen := 20 }, true⟩] d = false ∧
    vrijwilligRegimeGeldt true [⟨{ personen := 60 }, true⟩] d = true ∧ vrijwilligRegimeGeldt true [⟨{ personen := 60 }, false⟩] d = false ∧
    vrijwilligRegimeGeldt true [⟨{ personen := 20, caoVerplicht := true }, false⟩] d = false ∧
    vrijwilligRegimeGeldt false [⟨{ personen := 80 }, true⟩] d = false ∧ vrijwilligRegimeGeldt true [] d = false := by
  simp [vrijwilligRegimeGeldt, Raadsonderneming.raad, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp]

/-! ## Wie commissaris kan zijn, en hoelang (art. 2:63h, 2:63i, 2:160 en 2:161) -/

/-- De band van een kandidaat met het bedrijf. -/
@[artikel "2:63h" 1, artikel "2:160"]
inductive Commissarisband where
  | inDienst
  | inDienstAfhankelijke
  /-- Bestuurder van of in dienst van een vakbond "welke pleegt betrokken te zijn bij de vaststelling van de arbeidsvoorwaarden" van dit personeel. -/
  | vakbondVanDitBedrijf
  /-- Bestuurder of medewerker van een andere vakbond. -/
  | andereVakbond
  /-- In dienst van een moeder of zuster die zelf geen afhankelijke maatschappij is. Het artikel noemt haar niet. -/
  | inDienstMoederOfZuster
  | geen
  deriving DecidableEq, Repr

/-- Art. 2:63h lid 1 en 2:160: hij kan commissaris zijn. -/
@[artikel "2:63h" 1, artikel "2:160"]
def Commissarisband.kanCommissaris : Commissarisband → Bool
  | .andereVakbond | .inDienstMoederOfZuster | .geen => true
  | _ => false

/-- **Een vakbondsbestuurder kan alleen commissaris worden waar zijn bond niet over de cao gaat, en een werknemer niet bij zijn eigen werkgever of bij een rechtspersoon waarvan die afhankelijk is.** Naar beneden is er
geen beletsel: wie bij de moeder werkt, kan commissaris bij de dochter zijn. -/
theorem commissarisband_vakbond (b : Commissarisband) : b.kanCommissaris = true ↔ b = .andereVakbond ∨ b = .inDienstMoederOfZuster ∨ b = .geen := by cases b <;> decide

/-- Art. 2:63i lid 1 en 2:161 lid 1: de laatste dag van een commissaris: vier jaar na zijn laatste benoeming, maar niet voor de dag waarop het artikel ging gelden (`regimeSinds`). De statuten kunnen dat verlengen tot de eerstvolgende algemene vergadering na
afloop van de vier jaar, of na de dag waarop het artikel ging gelden. `vergaderingen`: de dagen van de algemene vergaderingen. `none`: die vergadering is er nog niet geweest of uitgeschreven, dus er is nog geen laatste dag. -/
@[artikel "2:63i" 1, artikel "2:161" 1]
def aftredenUiterlijk (laatstBenoemd : Dag) (statutenVerlengen : Bool) (regimeSinds : Dag) (vergaderingen : List Dag) : Option Dag :=
  let einde := Kalender.jarenLater laatstBenoemd 4
  if statutenVerlengen then (vergaderingen.filter (max einde regimeSinds < ·)).min? else some (max einde regimeSinds)

/-- **Vier jaar is vier jaar, tenzij de statuten hem tot de volgende vergadering laten zitten.** Zolang die er niet is, blijft hij. -/
theorem aftreden_vergadering : let b := Datum.nr ⟨2022, 5, 10⟩
    aftredenUiterlijk b false 0 [Datum.nr ⟨2026, 6, 1⟩] = some (Datum.nr ⟨2026, 5, 10⟩) ∧
    aftredenUiterlijk b true 0 [Datum.nr ⟨2025, 6, 1⟩, Datum.nr ⟨2027, 6, 1⟩, Datum.nr ⟨2026, 6, 1⟩] = some (Datum.nr ⟨2026, 6, 1⟩) ∧
    aftredenUiterlijk b true (Datum.nr ⟨2026, 12, 1⟩) [Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2027, 6, 1⟩] = some (Datum.nr ⟨2027, 6, 1⟩) ∧
    aftredenUiterlijk b true 0 [Datum.nr ⟨2025, 6, 1⟩] = none ∧ aftredenUiterlijk b false (Datum.nr ⟨2026, 12, 1⟩) [] = some (Datum.nr ⟨2026, 12, 1⟩) ∧ aftredenUiterlijk b false 0 [] = some (Datum.nr ⟨2026, 5, 10⟩) := by decide +kernel

/-- Waarom de ondernemingskamer een commissaris kan ontslaan. -/
@[artikel "2:63i" 2, artikel "2:161" 2]
inductive OntslaggrondCommissaris where
  | verwaarlozing | gewichtigeRedenen
  /-- `handhavenNietTeVergen`: "op grond waarvan handhaving … redelijkerwijs niet van de rechtspersoon kan worden verlangd" (oordeel). -/
  | ingrijpendGewijzigdeOmstandigheden (handhavenNietTeVergen : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Wiens aangewezen vertegenwoordiger zich tot de ondernemingskamer wendt, bij ontslag of bij een voordracht. -/
@[artikel "2:63f" 8, artikel "2:63g" 2, artikel "2:63i" 2, artikel "2:161" 2]
inductive OndernemingskamerVerzoeker where
  /-- Bij ontslag uit een nv is de vennootschap zelf de verzoeker, "ten deze vertegenwoordigd door de raad van commissarissen" (art. 2:161 lid 2). -/
  | raadVanCommissarissen
  | algemeneVergadering | ondernemingsraad
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:63i lid 2 en 2:161 lid 2: de ondernemingskamer kan hem ontslaan. -/
@[artikel "2:63i" 2, artikel "2:161" 2]
def ontslagCommissarisMogelijk (v : OndernemingskamerVerzoeker) (g : OntslaggrondCommissaris) : Bool :=
  v != .anders && match g with
    | .verwaarlozing | .gewichtigeRedenen => true
    | .ingrijpendGewijzigdeOmstandigheden n => n
    | .anders => false

/-- Art. 2:63i lid 3 en 2:161 lid 3: een schorsing door de raad werkt op deze dag, zolang de ondernemingskamer niet heeft beslist. Zij vervalt als er na een maand geen ontslagverzoek ligt. Bij een coöperatie telt elk verzoek "als bedoeld in
lid 2"; bij een vennootschap moet "de vennootschap" het hebben ingediend, dus de raad van commissarissen. `verzoek`: de dag en van wie. -/
@[artikel "2:63i" 3, artikel "2:161" 3]
def schorsingCommissarisWerkt (vennootschap doorRaad : Bool) (begonnen : Dag) (verzoek : Option (Dag × OndernemingskamerVerzoeker)) (op : Dag) : Bool :=
  doorRaad && decide (begonnen ≤ op) && ((AlgemeneTermijnenwet.einddag begonnen (.maanden 1)).any (op ≤ ·) ||
    verzoek.any fun (d, v) => binnenTermijn begonnen (.maanden 1) (some d) && if vennootschap then v == .raadVanCommissarissen else v != .anders)

/-- **Schorsen zonder door te zetten houdt na een maand op.** De ondernemingsraad kan het ontslag vragen, het bestuur niet, en de schorsing is aan de raad van commissarissen zelf. -/
theorem schorsingCommissaris_maand (n : Bool) : let d := Datum.nr ⟨2026, 9, 1⟩; let e := Datum.nr ⟨2026, 10, 1⟩
    schorsingCommissarisWerkt n true d none e = true ∧ schorsingCommissarisWerkt n true d none (e + 1) = false ∧ schorsingCommissarisWerkt n true d (some (e, .raadVanCommissarissen)) (e + 60) = true ∧
    schorsingCommissarisWerkt n true d (some (e + 1, .raadVanCommissarissen)) (e + 60) = false ∧ schorsingCommissarisWerkt n false d (some (d, .raadVanCommissarissen)) d = false ∧
    ontslagCommissarisMogelijk .ondernemingsraad .verwaarlozing = true ∧ ontslagCommissarisMogelijk .anders .verwaarlozing = false ∧
    ontslagCommissarisMogelijk .raadVanCommissarissen (.ingrijpendGewijzigdeOmstandigheden true) = true ∧ ontslagCommissarisMogelijk .raadVanCommissarissen (.ingrijpendGewijzigdeOmstandigheden false) = false ∧
    ontslagCommissarisMogelijk .algemeneVergadering .anders = false := by cases n <;> decide +kernel

/-- **Vraagt alleen de ondernemingsraad om ontslag, dan blijft een commissaris van een coöperatie geschorst en een van een nv niet.** Art. 2:161 lid 3 wil een verzoek van de vennootschap zelf, art. 2:63i lid 3 neemt met elk verzoek van
lid 2 genoegen. -/
theorem schorsingCommissaris_verschil : let d := Datum.nr ⟨2026, 9, 1⟩
    schorsingCommissarisWerkt false true d (some (d + 5, .ondernemingsraad)) (d + 60) = true ∧ schorsingCommissarisWerkt true true d (some (d + 5, .ondernemingsraad)) (d + 60) = false ∧
    schorsingCommissarisWerkt false true d (some (d + 5, .anders)) (d + 60) = false := by decide +kernel

/-! ## Besluiten waarvoor het bestuur goedkeuring nodig heeft (art. 2:63j en 2:164) -/

/-- Een stuk dat tot de handel op een handelsplatform kan worden toegelaten (onder c van art. 2:63j en 2:164 lid 1). -/
@[artikel "2:63j" 1, artikel "2:164" 1]
inductive Noteringsstuk where
  | schuldbrieven | aandelen | certificaten
  deriving DecidableEq, Repr

/-- Een besluit van het bestuur, met de letters van art. 2:164 lid 1. Art. 2:63j lid 1 kent dezelfde lijst zonder aandelen, certificaten en kapitaalvermindering. -/
@[artikel "2:63j" 1, artikel "2:164" 1]
inductive Structuurbesluit where
  /-- a: uitgifte van schuldbrieven ten laste van de rechtspersoon, of van een cv of vof waarvan zij volledig aansprakelijk vennoot is. -/
  | schuldbrieven
  /-- a: uitgifte of verkrijging van aandelen in de vennootschap. -/
  | aandelen
  /-- b: medewerking aan de uitgifte van certificaten van aandelen. -/
  | certificaten
  /-- c: het aanvragen van toelating van zulke stukken tot de handel, of van intrekking daarvan. -/
  | notering (stuk : Noteringsstuk)
  /-- d: duurzame samenwerking aangaan of verbreken, "van ingrijpende betekenis". -/
  | samenwerking (ingrijpend : Bool)
  /-- e: een deelneming nemen van deze waarde. -/
  | deelneming (waarde : Nat)
  /-- e: "zulk een deelneming", dus een van ten minste een vierde, "ingrijpend" vergroten of verminderen. -/
  | deelnemingWijzigen (waarde : Nat) (ingrijpend : Bool)
  /-- f -/
  | investering (bedrag : Nat)
  /-- g -/ | statutenwijziging
  /-- h -/ | ontbinding
  /-- i -/ | faillissementOfSurseance
  /-- j: ontslag van een aanmerkelijk aantal werknemers, "tegelijkertijd of binnen een kort tijdsbestek". -/
  | massaontslag (aanmerkelijkAantal kortNaElkaar : Bool)
  /-- k: wijziging van de arbeidsomstandigheden van een aanmerkelijk aantal werknemers. -/
  | arbeidsomstandigheden (ingrijpend aanmerkelijkAantal : Bool)
  /-- l -/ | kapitaalvermindering
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:63j lid 1 en 2:164 lid 1: goedkeuring van de raad van commissarissen is nodig. `vennootschap`: een nv; anders een coöperatie of onderlinge. `vermogen`: het geplaatste kapitaal
met de reserves of het eigen vermogen, volgens de balans met toelichting. Een notering van certificaten hoeft bij een coöperatie niet langs de raad: art. 2:63j noemt onder c alleen "schuldbrieven". -/
@[artikel "2:63j" 1, artikel "2:164" 1]
def Structuurbesluit.goedkeuringNodig (vennootschap : Bool) (vermogen : Nat) : Structuurbesluit → Bool
  | .aandelen | .certificaten | .kapitaalvermindering => vennootschap
  | .schuldbrieven | .statutenwijziging | .ontbinding | .faillissementOfSurseance => true
  | .notering s => vennootschap || s == .schuldbrieven
  | .samenwerking i => i
  | .deelneming w => decide (vermogen ≤ 4 * w)
  | .deelnemingWijzigen w i => decide (vermogen ≤ 4 * w) && i
  | .investering b => decide (vermogen ≤ 4 * b)
  | .massaontslag a k => a && k
  | .arbeidsomstandigheden i a => i && a
  | .anders => false

/-- **Een kwart is genoeg.** Een investering van precies een kwart van het vermogen moet langs de commissarissen, een euro minder niet; een klein belang verdubbelen mag het bestuur
ook alleen. Aandelen spelen alleen bij een vennootschap. -/
theorem goedkeuring_kwart (k : Nat) (v : Bool) : (Structuurbesluit.investering k).goedkeuringNodig v (4 * k) = true ∧ (Structuurbesluit.investering k).goedkeuringNodig v (4 * k + 1) = false ∧
    (Structuurbesluit.deelneming k).goedkeuringNodig v (4 * k) = true ∧ (Structuurbesluit.deelneming k).goedkeuringNodig v (4 * k + 1) = false ∧
    (Structuurbesluit.deelnemingWijzigen k true).goedkeuringNodig v (4 * k) = true ∧ (Structuurbesluit.deelnemingWijzigen k true).goedkeuringNodig v (4 * k + 1) = false ∧
    Structuurbesluit.aandelen.goedkeuringNodig v k = v ∧ Structuurbesluit.certificaten.goedkeuringNodig v k = v ∧ Structuurbesluit.kapitaalvermindering.goedkeuringNodig v k = v := by
  simp [Structuurbesluit.goedkeuringNodig]

/-- **Een stuk ontslag of een kleine samenwerking hoeft niet langs de raad, de ondergang van het bedrijf altijd.** -/
theorem goedkeuring_ingrijpend (v : Bool) (k : Nat) : (Structuurbesluit.massaontslag false true).goedkeuringNodig v k = false ∧ (Structuurbesluit.massaontslag true true).goedkeuringNodig v k = true ∧
    (Structuurbesluit.massaontslag true false).goedkeuringNodig v k = false ∧
    (Structuurbesluit.samenwerking false).goedkeuringNodig v k = false ∧ (Structuurbesluit.samenwerking true).goedkeuringNodig v k = true ∧
    (Structuurbesluit.deelnemingWijzigen k false).goedkeuringNodig v k = false ∧ (Structuurbesluit.arbeidsomstandigheden true false).goedkeuringNodig v k = false ∧
    (Structuurbesluit.arbeidsomstandigheden false true).goedkeuringNodig v k = false ∧ (Structuurbesluit.arbeidsomstandigheden true true).goedkeuringNodig v k = true ∧
    [Structuurbesluit.schuldbrieven, .notering .schuldbrieven, .statutenwijziging, .ontbinding, .faillissementOfSurseance].all (·.goedkeuringNodig v k) = true := by
  cases v <;> simp [Structuurbesluit.goedkeuringNodig]

/-- **Een coöperatie kan haar ledencertificaten naar de beurs brengen zonder goedkeuring van de commissarissen, een nv niet.** Voor schuldbrieven is die goedkeuring bij allebei nodig. -/
theorem goedkeuring_notering (k : Nat) : (Structuurbesluit.notering .certificaten).goedkeuringNodig false k = false ∧ (Structuurbesluit.notering .certificaten).goedkeuringNodig true k = true ∧
    (Structuurbesluit.notering .aandelen).goedkeuringNodig true k = true ∧ (Structuurbesluit.notering .schuldbrieven).goedkeuringNodig false k = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Een bestuursbesluit en de goedkeuring die het kreeg. Uitkomst: (intern in orde, de vennootschap is naar buiten gebonden). -/
@[artikel "2:63j" 2, artikel "2:63k" 2, artikel "2:164" 2, artikel "2:164a" 4, artikel "2:107a" 2]
def zonderGoedkeuring (nodig gekregen bestuurVertegenwoordigt : Bool) : Bool × Bool := (!nodig || gekregen, bestuurVertegenwoordigt)

/-- **Wie met het bestuur een contract tekent, hoeft niet te vragen of de commissarissen ja zeiden.** Intern is het besluit dan niet in orde, naar buiten is de rechtspersoon gebonden. -/
theorem zonderGoedkeuring_bindt (v : Bool) (k : Nat) : zonderGoedkeuring ((Structuurbesluit.investering k).goedkeuringNodig v (4 * k)) false true = (false, true) ∧
    zonderGoedkeuring ((Structuurbesluit.investering k).goedkeuringNodig v (4 * k + 1)) false true = (true, true) := by simp [zonderGoedkeuring, Structuurbesluit.goedkeuringNodig]

/-! ## Grenzen -/

/-- **Zonder kapitaal en zonder vennoot is niemand afhankelijk, en met een cent minder dan de helft ook niet.** -/
theorem afhankelijk_grens : let c (k : Nat) : Concern := { vennootschappen := [⟨1, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 1000⟩, ⟨3, 0, 0, 0, 0⟩], belangen := [{ houder := 1, van := 2, kapitaal := k }] }
    (c 500).afhankelijke true [] 1 = [2] ∧ (c 499).afhankelijke true [] 1 = [] := by decide

/-- **Aandelen die een maatschappij in zichzelf houdt, tellen niet mee** (art. 2:24d lid 1): met 450 van de 1000 aandelen is zij afhankelijk als zij er
zelf 100 heeft, en anders niet. -/
theorem afhankelijk_eigenAandelen : let c (stem : StemrechtVoorTelling) : Concern := { vennootschappen := [⟨2, 0, 0, 0, 1000⟩], belangen :=
      [{ houder := 1, van := 2, kapitaal := 450 }, { houder := 2, van := 2, kapitaal := 100, stemrecht := stem }] }
    (c .wettelijkStemloos).afhankelijke true [] 1 = [2] ∧ (c .stemgerechtigd).afhankelijke true [] 1 = [] := by decide

/-- Eén aandeel is genoeg als het het hele kapitaal is. -/
theorem afhankelijk_een : ({ vennootschappen := [⟨1, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 1⟩], belangen := [{ houder := 1, van := 2, kapitaal := 1 }] } : Concern).afhankelijke true [] 1 = [2] := by decide

/-- **Afronden gaat naar het naaste miljoen, en bij precies een miljoen verschil verandert het grensbedrag**, naar boven en naar beneden. -/
theorem grensbedrag_grens : let d := Datum.nr ⟨2024, 1, 1⟩; let e := Datum.nr ⟨2026, 1, 1⟩
    naasteMiljoen 17499999 = 17000000 ∧ naasteMiljoen 17500000 = 18000000 ∧ nieuwGrensbedrag 16000000 d 17000000 1 1 e = 17000000 ∧ nieuwGrensbedrag 16000000 d 15000000 1 1 e = 15000000 ∧
    nieuwGrensbedrag 16000000 d 16999999 1 1 e = 16000000 ∧ nieuwGrensbedrag 16000000 d 15000001 1 1 e = 16000000 := by decide +kernel

/-- **Wordt de opgaaf doorgehaald op de dag dat het regime ingaat, dan geldt het toch nog drie jaar.** Wie zijn statuten nooit aanpast, is niet op tijd. Een vergadering op de laatste dag van de vier jaar is niet
"de eerstvolgende na afloop", en een schorsing werkt meteen. -/
theorem structuur_zelfdeDag : let i := Datum.nr ⟨2020, 7, 1⟩; let b := Datum.nr ⟨2023, 7, 1⟩
    ({ ingeschreven := i, doorgehaald := some b } : Structuuropgaaf).regimeGeldt (b + 1) = true ∧ ({ ingeschreven := i } : Structuuropgaaf).statutenOpTijd none = false ∧
    aftredenUiterlijk (Datum.nr ⟨2022, 5, 10⟩) true 0 [Datum.nr ⟨2026, 5, 10⟩, Datum.nr ⟨2026, 6, 1⟩] = some (Datum.nr ⟨2026, 6, 1⟩) ∧ schorsingCommissarisWerkt true true b none b = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
