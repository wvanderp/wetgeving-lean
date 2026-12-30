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
vennoot, bij art. 2:63a alleen de coöperatie zelf. -/
@[artikel "2:63a", artikel "2:152"]
def Concern.afhankelijkVan (c : Concern) (ookViaAfhankelijke : Bool) (ingeschreven : List Nat) (houder : Nat) (as : List Nat) (v : Vennootschap) : Bool :=
  let k := ((c.samen (houder :: as) v.nr).map (·.kapitaal)).sum
  decide (0 < k ∧ v.kapitaal ≤ 2 * k) ||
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

/-- De stand van een rechtspersoon met zijn afhankelijke maatschappijen. -/
@[artikel "2:63b" 2, artikel "2:63b" 4, artikel "2:153" 2, artikel "2:153" 5]
structure Structuurstand where
  /-- Onder a: het eigen vermogen (coöperatie), of het geplaatste kapitaal met de reserves (vennootschap), volgens de balans met toelichting. -/
  vermogen : Nat
  /-- Lid 4 of 5: gedane en nog te doen inbreng van geldschieters in afhankelijke commanditaire vennootschappen, voor zover niet al meegeteld. -/
  geldschieting : Nat := 0
  /-- Onder b: de ondernemingsraden van de rechtspersoon en de afhankelijke maatschappijen, elk met de grond waarop zij zijn ingesteld. -/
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
van de Wet op de ondernemingsraden. Een raad van een bedrijf met 49 mensen telt dus niet, ook niet als een cao haar voorschrijft. -/
theorem structuur_vrijwilligeRaad (d : Dag) : let o (n : Nat) (cao : Bool) : Onderneming := { personen := n, caoVerplicht := cao, vrijwillig := some ⟨some d⟩ }
    let groot (n : Nat) (cao : Bool) := Structuurstand.groot { vermogen := 100, raden := ((o n cao).grond d).toList, werknemersInNederland := 150 } 100
    groot 50 false = true ∧ groot 49 false = false ∧ groot 49 true = false := by
  simp [Structuurstand.groot, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad, WetOpDeOndernemingsraden.Ontheffingsstand.vrijOp]

/-- Het naaste veelvoud van een miljoen, bij precies de helft naar boven. -/
def naasteMiljoen (b : Nat) : Nat := (b + 500000) / 1000000 * 1000000

/-- Art. 2:63b lid 3 en 2:153 lid 4: het nieuwe grensbedrag in euro. `basis` is het bedrag op de aangewezen begindatum, `indexNu / indexBasis` de ontwikkeling van het prijsindexcijfer
sindsdien. Het verandert hooguit eens in de twee jaar, en niet als het onafgeronde bedrag minder dan een miljoen verschilt van het laatst vastgestelde. -/
@[artikel "2:63b" 3, artikel "2:153" 4]
def nieuwGrensbedrag (laatst : Nat) (laatstOp : Dag) (basis indexBasis indexNu : Nat) (op : Dag) : Nat :=
  let onafgerond := basis * indexNu / indexBasis
  if op < Kalender.jarenLater laatstOp 2 || decide (onafgerond < laatst + 1000000 ∧ laatst < onafgerond + 1000000) then laatst else naasteMiljoen onafgerond

/-- **Het grensbedrag springt met hele miljoenen en niet vaker dan eens in de twee jaar.** Een stijging van 900.000 euro doet niets; een van 1,6 miljoen wordt twee miljoen. -/
theorem grensbedrag_sprong : let d := Datum.nr ⟨2024, 1, 1⟩
    nieuwGrensbedrag 16000000 d 16000000 1000 1100 (Datum.nr ⟨2026, 1, 1⟩) = 18000000 ∧ nieuwGrensbedrag 16000000 d 16000000 1000 1100 (Datum.nr ⟨2025, 12, 31⟩) = 16000000 ∧
    nieuwGrensbedrag 16000000 d 16000000 10000 10562 (Datum.nr ⟨2026, 1, 1⟩) = 16000000 ∧ nieuwGrensbedrag 16000000 d 16000000 1000 900 (Datum.nr ⟨2026, 1, 1⟩) = 14000000 := by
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

/-- Art. 2:63c lid 3 en 2:154 lid 3: de statuten zijn op tijd aangepast: uiterlijk op de dag waarop het regime gaat gelden. -/
@[artikel "2:63c" 3, artikel "2:154" 3]
def Structuuropgaaf.statutenOpTijd (o : Structuuropgaaf) (aangepast : Option Dag) : Bool := aangepast.any (· ≤ Kalender.jarenLater o.ingeschreven 3)

/-- **Drie jaar erin en drie jaar eruit.** Ingeschreven op 1 juli 2020 geldt het regime vanaf 1 juli 2023. Krimpt het bedrijf en volgt doorhaling op 1 september 2025, dan geldt het nog
tot 1 september 2028, en langer als het bedrijf voor die dag weer groeit. Een doorhaling binnen de eerste drie jaar voorkomt alles. -/
theorem structuur_drieJaar : let o : Structuuropgaaf := { ingeschreven := Datum.nr ⟨2020, 7, 1⟩ }
    let d : Structuuropgaaf := { o with doorgehaald := some (Datum.nr ⟨2025, 9, 1⟩) }
    o.regimeGeldt (Datum.nr ⟨2023, 6, 30⟩) = false ∧ o.regimeGeldt (Datum.nr ⟨2023, 7, 1⟩) = true ∧ d.regimeGeldt (Datum.nr ⟨2028, 8, 31⟩) = true ∧
    d.regimeGeldt (Datum.nr ⟨2028, 9, 1⟩) = false ∧ ({ d with opnieuwPlichtig := some (Datum.nr ⟨2028, 7, 1⟩) } : Structuuropgaaf).regimeGeldt (Datum.nr ⟨2030, 1, 1⟩) = true ∧
    ({ d with opnieuwPlichtig := some (Datum.nr ⟨2028, 9, 1⟩) } : Structuuropgaaf).regimeGeldt (Datum.nr ⟨2030, 1, 1⟩) = false ∧
    ({ o with doorgehaald := some (Datum.nr ⟨2023, 6, 30⟩) } : Structuuropgaaf).regimeGeldt (Datum.nr ⟨2024, 1, 1⟩) = false ∧
    o.statutenOpTijd (some (Datum.nr ⟨2023, 7, 1⟩)) = true ∧ o.statutenOpTijd (some (Datum.nr ⟨2023, 7, 2⟩)) = false := by decide +kernel

/-- **De opgaaf volgt binnen twee maanden op de jaarrekening, en het bestuursverslag blijft haar noemen tot de statuten kloppen.** -/
theorem opgaaf_twee_maanden : let v := Datum.nr ⟨2026, 6, 15⟩
    opgaafOpTijd v (some (Datum.nr ⟨2026, 8, 17⟩)) = true ∧ opgaafOpTijd v (some (Datum.nr ⟨2026, 8, 18⟩)) = false ∧ opgaafOpTijd v none = false ∧
    verslagmeldingen true false false = [.datumOpgaaf] ∧ verslagmeldingen true true false = [] ∧ verslagmeldingen false false true = [.doorhaling] := by decide +kernel

/-! ## Het regime vrijwillig (art. 2:63e en 2:157) -/

/-- Art. 2:63e en 2:157 lid 1: de statutaire regeling van een rechtspersoon waarvoor het regime niet verplicht is, heeft op deze dag kracht: zolang zij of een afhankelijke
maatschappij een ondernemingsraad heeft waarop de Wet op de ondernemingsraden van toepassing is. De grond doet er hier niet toe. -/
@[artikel "2:63e", artikel "2:157" 1]
def vrijwilligRegimeGeldt (inStatuten : Bool) (ondernemingen : List Onderneming) (op : Dag) : Bool := inStatuten && ondernemingen.any fun o => (o.grond op).isSome

/-- **Voor het vrijwillige regime is een vrijwillige raad wel genoeg.** Hij moet dan wel zijn gemeld bij de bedrijfscommissie; anders is de wet niet op hem van toepassing. Verdwijnt de
raad, dan verliest de regeling in de statuten haar gelding. -/
theorem vrijwilligRegime_raad (d : Dag) : vrijwilligRegimeGeldt true [{ personen := 20, vrijwillig := some ⟨some d⟩ }] d = true ∧
    vrijwilligRegimeGeldt true [{ personen := 20, vrijwillig := some ⟨none⟩ }] d = false ∧ vrijwilligRegimeGeldt true [{ personen := 20 }] d = false ∧
    vrijwilligRegimeGeldt false [{ personen := 80 }] d = false ∧ vrijwilligRegimeGeldt true [] d = false := by
  simp [vrijwilligRegimeGeldt, Onderneming.grond, Onderneming.wettelijkVerplicht, WetOpDeOndernemingsraden.grensOndernemingsraad]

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
  | geen
  deriving DecidableEq, Repr

/-- Art. 2:63h lid 1 en 2:160: hij kan commissaris zijn. -/
@[artikel "2:63h" 1, artikel "2:160"]
def Commissarisband.kanCommissaris : Commissarisband → Bool
  | .andereVakbond | .geen => true
  | _ => false

/-- **Een vakbondsbestuurder kan alleen commissaris worden waar zijn bond niet over de cao gaat, en een werknemer nergens in het eigen concern.** -/
theorem commissarisband_vakbond (b : Commissarisband) : b.kanCommissaris = true ↔ b = .andereVakbond ∨ b = .geen := by cases b <;> decide

/-- Art. 2:63i lid 1 en 2:161 lid 1: de laatste dag van een commissaris: vier jaar na zijn laatste benoeming. De statuten kunnen dat verlengen tot de eerstvolgende algemene vergadering na
afloop van de vier jaar, of na de dag waarop het artikel ging gelden. `vergaderingen`: de dagen van de algemene vergaderingen. -/
@[artikel "2:63i" 1, artikel "2:161" 1]
def aftredenUiterlijk (laatstBenoemd : Dag) (statutenVerlengen : Bool) (regimeSinds : Dag) (vergaderingen : List Dag) : Dag :=
  let einde := Kalender.jarenLater laatstBenoemd 4
  if statutenVerlengen then ((vergaderingen.filter (max einde regimeSinds < ·)).min?).getD einde else einde

/-- **Vier jaar is vier jaar, tenzij de statuten hem tot de volgende vergadering laten zitten.** -/
theorem aftreden_vergadering : let b := Datum.nr ⟨2022, 5, 10⟩
    aftredenUiterlijk b false 0 [Datum.nr ⟨2026, 6, 1⟩] = Datum.nr ⟨2026, 5, 10⟩ ∧
    aftredenUiterlijk b true 0 [Datum.nr ⟨2025, 6, 1⟩, Datum.nr ⟨2027, 6, 1⟩, Datum.nr ⟨2026, 6, 1⟩] = Datum.nr ⟨2026, 6, 1⟩ ∧
    aftredenUiterlijk b true (Datum.nr ⟨2026, 12, 1⟩) [Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2027, 6, 1⟩] = Datum.nr ⟨2027, 6, 1⟩ := by decide +kernel

/-- Waarom de ondernemingskamer een commissaris kan ontslaan. -/
@[artikel "2:63i" 2, artikel "2:161" 2]
inductive OntslaggrondCommissaris where
  | verwaarlozing | gewichtigeRedenen | ingrijpendGewijzigdeOmstandigheden
  | anders
  deriving DecidableEq, Repr

/-- Wie het ontslag vraagt, telkens door een aangewezen vertegenwoordiger. -/
@[artikel "2:63i" 2, artikel "2:161" 2]
inductive OntslagverzoekerCommissaris where
  | raadVanCommissarissen | algemeneVergadering | ondernemingsraad
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:63i lid 2 en 2:161 lid 2: de ondernemingskamer kan hem ontslaan. -/
@[artikel "2:63i" 2, artikel "2:161" 2]
def ontslagCommissarisMogelijk (v : OntslagverzoekerCommissaris) (g : OntslaggrondCommissaris) : Bool := v != .anders && g != .anders

/-- Art. 2:63i lid 3 en 2:161 lid 3: een schorsing door de raad werkt op deze dag. Zij vervalt als niet binnen een maand een ontslagverzoek bij de ondernemingskamer ligt. -/
@[artikel "2:63i" 3, artikel "2:161" 3]
def schorsingCommissarisWerkt (doorRaad : Bool) (begonnen : Dag) (verzoekOntslag : Option Dag) (op : Dag) : Bool :=
  doorRaad && decide (begonnen ≤ op) && ((AlgemeneTermijnenwet.einddag begonnen (.maanden 1)).any (op ≤ ·) || binnenTermijn begonnen (.maanden 1) verzoekOntslag)

/-- **Schorsen zonder door te zetten houdt na een maand op.** De ondernemingsraad kan het ontslag vragen, het bestuur niet, en de schorsing is aan de raad van commissarissen zelf. -/
theorem schorsingCommissaris_maand : let d := Datum.nr ⟨2026, 9, 1⟩; let e := Datum.nr ⟨2026, 10, 1⟩
    schorsingCommissarisWerkt true d none e = true ∧ schorsingCommissarisWerkt true d none (e + 1) = false ∧ schorsingCommissarisWerkt true d (some e) (e + 60) = true ∧
    schorsingCommissarisWerkt true d (some (e + 1)) (e + 60) = false ∧ schorsingCommissarisWerkt false d (some d) d = false ∧
    ontslagCommissarisMogelijk .ondernemingsraad .verwaarlozing = true ∧ ontslagCommissarisMogelijk .anders .verwaarlozing = false ∧
    ontslagCommissarisMogelijk .algemeneVergadering .anders = false := by decide +kernel

/-! ## Besluiten waarvoor het bestuur goedkeuring nodig heeft (art. 2:63j en 2:164) -/

/-- Een besluit van het bestuur, met de letters van art. 2:164 lid 1. Art. 2:63j lid 1 kent dezelfde lijst zonder aandelen, certificaten en kapitaalvermindering. -/
@[artikel "2:63j" 1, artikel "2:164" 1]
inductive Structuurbesluit where
  /-- a: uitgifte van schuldbrieven ten laste van de rechtspersoon, of van een cv of vof waarvan zij volledig aansprakelijk vennoot is. -/
  | schuldbrieven
  /-- a: uitgifte of verkrijging van aandelen in de vennootschap. -/
  | aandelen
  /-- b: medewerking aan de uitgifte van certificaten van aandelen. -/
  | certificaten
  /-- c: toelating van de stukken onder a en b tot de handel, of intrekking daarvan. -/
  | notering
  /-- d: duurzame samenwerking aangaan of verbreken, "van ingrijpende betekenis". -/
  | samenwerking (ingrijpend : Bool)
  /-- e: een deelneming nemen van deze waarde. -/
  | deelneming (waarde : Nat)
  /-- e: een deelneming van ten minste die omvang "ingrijpend" vergroten of verminderen. -/
  | deelnemingWijzigen (ingrijpend : Bool)
  /-- f -/
  | investering (bedrag : Nat)
  /-- g -/ | statutenwijziging
  /-- h -/ | ontbinding
  /-- i -/ | faillissementOfSurseance
  /-- j: ontslag van een aanmerkelijk aantal werknemers, tegelijk of kort na elkaar. -/
  | massaontslag (aanmerkelijkAantal : Bool)
  /-- k: wijziging van de arbeidsomstandigheden van een aanmerkelijk aantal werknemers. -/
  | arbeidsomstandigheden (ingrijpend aanmerkelijkAantal : Bool)
  /-- l -/ | kapitaalvermindering
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:63j lid 1 en 2:164 lid 1: goedkeuring van de raad van commissarissen is nodig. `vennootschap`: een nv; anders een coöperatie of onderlinge. `vermogen`: het geplaatste kapitaal
met de reserves of het eigen vermogen, volgens de balans met toelichting. -/
@[artikel "2:63j" 1, artikel "2:164" 1]
def Structuurbesluit.goedkeuringNodig (vennootschap : Bool) (vermogen : Nat) : Structuurbesluit → Bool
  | .aandelen | .certificaten | .kapitaalvermindering => vennootschap
  | .schuldbrieven | .notering | .statutenwijziging | .ontbinding | .faillissementOfSurseance => true
  | .samenwerking i | .deelnemingWijzigen i => i
  | .deelneming w => decide (vermogen ≤ 4 * w)
  | .investering b => decide (vermogen ≤ 4 * b)
  | .massaontslag a => a
  | .arbeidsomstandigheden i a => i && a
  | .anders => false

/-- **Een kwart is genoeg.** Een investering van precies een kwart van het vermogen moet langs de commissarissen, een euro minder niet. Aandelen spelen alleen bij een vennootschap. -/
theorem goedkeuring_kwart (k : Nat) (v : Bool) : (Structuurbesluit.investering k).goedkeuringNodig v (4 * k) = true ∧ (Structuurbesluit.investering k).goedkeuringNodig v (4 * k + 1) = false ∧
    (Structuurbesluit.deelneming k).goedkeuringNodig v (4 * k) = true ∧ (Structuurbesluit.deelneming k).goedkeuringNodig v (4 * k + 1) = false ∧
    Structuurbesluit.aandelen.goedkeuringNodig v k = v ∧ Structuurbesluit.certificaten.goedkeuringNodig v k = v ∧ Structuurbesluit.kapitaalvermindering.goedkeuringNodig v k = v := by
  simp [Structuurbesluit.goedkeuringNodig]

/-- **Een stuk ontslag of een kleine samenwerking hoeft niet langs de raad, de ondergang van het bedrijf altijd.** -/
theorem goedkeuring_ingrijpend (v : Bool) (k : Nat) : (Structuurbesluit.massaontslag false).goedkeuringNodig v k = false ∧ (Structuurbesluit.massaontslag true).goedkeuringNodig v k = true ∧
    (Structuurbesluit.samenwerking false).goedkeuringNodig v k = false ∧ (Structuurbesluit.samenwerking true).goedkeuringNodig v k = true ∧
    (Structuurbesluit.deelnemingWijzigen false).goedkeuringNodig v k = false ∧ (Structuurbesluit.arbeidsomstandigheden true false).goedkeuringNodig v k = false ∧
    (Structuurbesluit.arbeidsomstandigheden false true).goedkeuringNodig v k = false ∧ (Structuurbesluit.arbeidsomstandigheden true true).goedkeuringNodig v k = true ∧
    [Structuurbesluit.schuldbrieven, .notering, .statutenwijziging, .ontbinding, .faillissementOfSurseance].all (·.goedkeuringNodig v k) = true := by
  cases v <;> simp [Structuurbesluit.goedkeuringNodig]

/-- Een bestuursbesluit en de goedkeuring die het kreeg. Uitkomst: (intern in orde, de vennootschap is naar buiten gebonden). -/
@[artikel "2:63j" 2, artikel "2:164" 2, artikel "2:107a" 2]
def zonderGoedkeuring (nodig gekregen bestuurVertegenwoordigt : Bool) : Bool × Bool := (!nodig || gekregen, bestuurVertegenwoordigt)

/-- **Wie met het bestuur een contract tekent, hoeft niet te vragen of de commissarissen ja zeiden.** Intern is het besluit dan niet in orde, naar buiten is de rechtspersoon gebonden. -/
theorem zonderGoedkeuring_bindt (v : Bool) (k : Nat) : zonderGoedkeuring (Structuurbesluit.statutenwijziging.goedkeuringNodig v k) false true = (false, true) ∧
    zonderGoedkeuring (Structuurbesluit.anders.goedkeuringNodig v k) false true = (true, true) := ⟨rfl, rfl⟩

/-! ## Grenzen -/

/-- **Zonder kapitaal en zonder vennoot is niemand afhankelijk, en met een cent minder dan de helft ook niet.** -/
theorem afhankelijk_grens : let c (k : Nat) : Concern := { vennootschappen := [⟨1, 0, 0, 0, 0⟩, ⟨2, 0, 0, 0, 1000⟩, ⟨3, 0, 0, 0, 0⟩], belangen := [{ houder := 1, van := 2, kapitaal := k }] }
    (c 500).afhankelijke true [] 1 = [2] ∧ (c 499).afhankelijke true [] 1 = [] := by decide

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
    aftredenUiterlijk (Datum.nr ⟨2022, 5, 10⟩) true 0 [Datum.nr ⟨2026, 5, 10⟩, Datum.nr ⟨2026, 6, 1⟩] = Datum.nr ⟨2026, 6, 1⟩ ∧ schorsingCommissarisWerkt true b none b = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
