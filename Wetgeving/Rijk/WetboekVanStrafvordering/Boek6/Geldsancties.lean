import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Algemeen

/-!
# Wetboek van Strafvordering, Boek 6: geldelijke en bijkomende straffen
(art. 6:4:1–6:4:29, 6:5:1–6:5:3 en 6:6:24–6:6:27)

Bron: BWBR0001903, toestand van 1 juli 2026. Bedragen in hele euro's, waar verhogingen worden berekend in eurocent.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (jaar maand)

/-! ## Betalen en aanmanen (art. 6:4:1 en 6:4:2) -/

/-- Art. 6:4:1: de minister bepaalt de betaaldag, licht tijdig in, en kan uitstel of termijnen toestaan. Bij een strafbeschikking volstaat de dag die daarin
staat. -/
@[artikel "6:4:1" 1, artikel "6:4:1" 2]
def art6_4_1_inlichten (dagStaatInStrafbeschikking : Bool) : Bool := !dagStaatInStrafbeschikking

/-- Een geldsanctie die moet worden betaald, in eurocent (art. 6:4:2). -/
@[artikel "6:4:2" 1, artikel "6:4:2" 2]
structure Geldsanctie where
  hoofdsom : Nat
  administratiekosten : Nat := 0
  /-- De verhogingen gelden pas als de beslissing onherroepelijk is. -/
  onherroepelijk : Bool := true
  /-- Lid 4: hij komt een nadere betalingsregeling na die hij kreeg na een verzuim buiten zijn schuld. -/
  nadereRegelingNagekomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:4:2 lid 1 en 4: na de eerste aanmaning komt er € 20 bij. -/
@[artikel "6:4:2" 1, artikel "6:4:2" 4]
def Geldsanctie.naEersteAanmaning (g : Geldsanctie) : Nat :=
  g.hoofdsom + g.administratiekosten + if g.onherroepelijk && !g.nadereRegelingNagekomen then 2000 else 0

/-- Art. 6:4:2 lid 2 en 4: daarna een vijfde van wat openstaat, minstens € 40. -/
@[artikel "6:4:2" 2, artikel "6:4:2" 4]
def Geldsanctie.naTweedeTermijn (g : Geldsanctie) (betaald : Nat := 0) : Nat :=
  let open_ := g.naEersteAanmaning - betaald
  if open_ = 0 then 0 else open_ + if g.onherroepelijk && !g.nadereRegelingNagekomen then max (open_ / 5) 4000 else 0

/-- **Een boete van € 50 wordt door niet te betalen € 119**, met € 9 administratiekosten: meer dan het dubbele. Bij € 1.000 is het een kwart extra. -/
theorem art6_4_2_kleineBoete : ({ hoofdsom := 5000, administratiekosten := 900 } : Geldsanctie).naTweedeTermijn = 11900 ∧
    ({ hoofdsom := 100000, administratiekosten := 900 } : Geldsanctie).naTweedeTermijn = 123480 := by decide

/-- Art. 6:4:2 lid 3: na een verhoging is alles ineens opeisbaar. -/
@[artikel "6:4:2" 3]
def art6_4_2_ineensOpeisbaar (verhoogd : Bool) : Bool := verhoogd

/-- Waar een betaling op wordt afgeboekt. -/
@[artikel "6:4:2" 5, artikel "6:4:2" 6]
structure Toerekening where
  administratiekosten : Nat
  verhogingen : Nat
  hoofdsom : Nat
  deriving DecidableEq, Repr

/-- **Art. 6:4:2 lid 5 en 6: de volgorde van afboeken.** Voor het slachtoffer eerst de hoofdsom; bij een boete eerst de kosten en verhogingen. -/
@[artikel "6:4:2" 5, artikel "6:4:2" 6]
def toerekenen (voorSlachtoffer : Bool) (betaald administratiekosten verhogingen hoofdsom : Nat) : Toerekening :=
  if voorSlachtoffer then
    let h := min betaald hoofdsom
    let a := min (betaald - h) administratiekosten
    ⟨a, min (betaald - h - a) verhogingen, h⟩
  else
    let a := min betaald administratiekosten
    let v := min (betaald - a) verhogingen
    ⟨a, v, min (betaald - a - v) hoofdsom⟩

/-- **Wie na de aanmaningen alsnog zijn boete van € 50 overmaakt, heeft van de boete zelf niets voldaan**: alles gaat op aan kosten en verhogingen
(€ 9 en € 60). Bij een schadevergoeding zou de hoofdsom voldaan zijn. -/
theorem toerekenen_verschil : (toerekenen false 5000 900 6000 5000).hoofdsom = 0 ∧ (toerekenen true 5000 900 6000 5000).hoofdsom = 5000 := by decide

/-- Art. 6:4:2 lid 7: het voorschot van de staat aan het slachtoffer. -/
@[artikel "6:4:2" 7, artikel "6:4:8" 3]
structure Voorschot where
  /-- Lid 7: "een strafbaar feit", sinds 1 juli 2024; daarvoor alleen een misdrijf. -/
  soort : WetboekVanStrafrecht.Feitsoort := .misdrijf
  rechtspersoon : Bool
  /-- Een geweldsmisdrijf of seksueel misdrijf. -/
  geweldOfSeksueel : Bool
  /-- Dagen sinds de uitspraak onherroepelijk werd. -/
  dagenOnherroepelijk : Nat
  openstaand : Nat
  /-- De bovengrens bij algemene maatregel van bestuur; minstens € 5.000 (art. 6:4:8 lid 3). -/
  bovengrens : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 6:4:2 lid 7 en 6:4:8 lid 3: na acht maanden betaalt de staat het restant, zonder bovengrens bij geweldsmisdrijven en seksuele misdrijven. -/
@[artikel "6:4:2" 7, artikel "6:4:8" 3]
def Voorschot.uitkering (v : Voorschot) : Nat :=
  if !v.rechtspersoon && decide (maand 8 ≤ v.dagenOnherroepelijk) then
    if v.geweldOfSeksueel then v.openstaand else min v.openstaand (v.bovengrens.getD v.openstaand)
  else 0

/-- **Ook het slachtoffer van een overtreding krijgt sinds 1 juli 2024 het hele bedrag voorgeschoten**, bijvoorbeeld na een verkeersongeval dat als
overtreding is bestraft, zolang er geen bovengrens is gesteld. -/
theorem Voorschot.ookBijOvertreding (v : Voorschot) (p : v.rechtspersoon = false) (d : maand 8 ≤ v.dagenOnherroepelijk)
    (b : v.bovengrens = none) :
    v.uitkering = v.openstaand := by
  simp [Voorschot.uitkering, p, d, b]

/-- Met een bovengrens van € 5.000 krijgt het slachtoffer van een overtreding daarvan niet meer, dat van een geweldsmisdrijf wel. -/
example :
    let v : Voorschot := { soort := .overtreding, rechtspersoon := false, geweldOfSeksueel := false, dagenOnherroepelijk := 240,
                           openstaand := 900000, bovengrens := some 500000 }
    v.uitkering = 500000 ∧ { v with soort := .misdrijf, geweldOfSeksueel := true }.uitkering = 900000 := by decide

/-! ## Verhaal (art. 6:4:3–6:4:6) -/

/-- De stappen als niet wordt betaald (art. 6:4:3). -/
@[artikel "6:4:3" 1, artikel "6:4:3" 3, artikel "6:4:3" 4]
structure Inning where
  verhaalGeprobeerdOfAfgezien : Bool
  waarschuwingVerzonden : Option Dag
  bekendAdres : Bool
  deriving DecidableEq, Repr

/-- Art. 6:4:3 lid 3–5: wanneer de vervangende hechtenis mag beginnen: na mislukt verhaal en een waarschuwing, en bij een bekend adres veertien dagen later.
De verwijzingen zijn een lid verschoven: lid 4 noemt voor het afzien "het tweede lid" (bedoeld: lid 3), lid 5 noemt voor de waarschuwing "het derde lid"
(bedoeld: lid 4). Zo gelezen. -/
@[artikel "6:4:3" 3, artikel "6:4:3" 4, artikel "6:4:3" 5]
def Inning.hechtenisMag (i : Inning) (nu : Dag) : Bool :=
  i.verhaalGeprobeerdOfAfgezien && i.waarschuwingVerzonden.any fun w => !i.bekendAdres || decide (w + 14 < nu)

/-- **Zonder vast adres geen bedenktijd**: wie dakloos is, kan op de dag van de waarschuwing worden vastgezet. -/
theorem Inning.zonderAdres : (Inning.mk true (some 100) false).hechtenisMag 100 = true ∧ (Inning.mk true (some 100) true).hechtenisMag 100 = false := by
  decide

/-- Art. 6:4:3 lid 1, 2 en 6 en 6:4:4: verhaal op voorwerpen, eerst die in conservatoir beslag; de kosten blijven verschuldigd, ook als het vonnis later wordt
vernietigd. -/
@[artikel "6:4:3" 1, artikel "6:4:3" 2, artikel "6:4:3" 6, artikel "6:4:4" 1, artikel "6:4:4" 2, artikel "6:4:4" 3]
def art6_4_3_kostenVerschuldigd (_vonnisVernietigd : Bool) : Bool := true

/-- **Wie wordt vrijgesproken in hoger beroep, betaalt nog de kosten van het verhaal voor de boete die hij niet verschuldigd was** (lid 6). -/
theorem art6_4_3_naVernietiging : art6_4_3_kostenVerschuldigd true = true := rfl

/-- Verzet tegen een dwangbevel (art. 6:4:5). -/
@[artikel "6:4:5" 3]
structure VerzetDwangbevel where
  betekend : Dag
  ingediend : Dag
  gemotiveerd : Bool
  /-- Gericht tegen het vonnis of de strafbeschikking zelf. -/
  tegenVeroordeling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:4:5 lid 1–3: twee weken, gemotiveerd, en nooit tegen de veroordeling zelf. -/
@[artikel "6:4:5" 1, artikel "6:4:5" 2, artikel "6:4:5" 3]
def VerzetDwangbevel.schorst (v : VerzetDwangbevel) : Bool := tijdig v.betekend 14 v.ingediend && v.gemotiveerd && !v.tegenVeroordeling

/-- Art. 6:4:5 lid 3–5: cassatie binnen veertien dagen; de veroordeelde moet eerst alles storten. -/
@[artikel "6:4:5" 3, artikel "6:4:5" 4, artikel "6:4:5" 5]
def art6_4_5_cassatieOntvankelijk (doorVeroordeelde : Bool) (verschuldigd gestort : Nat) : Bool := !doorVeroordeelde || decide (verschuldigd ≤ gestort)

/-- **Wie de boete niet kan betalen, kan niet in cassatie tegen de inning daarvan.** -/
theorem art6_4_5_eerstBetalen (v : Nat) (h : 0 < v) : art6_4_5_cassatieOntvankelijk true v 0 = false := by
  have : ¬ v ≤ 0 := by omega
  simp [art6_4_5_cassatieOntvankelijk]; omega

/-- Verhaal zonder dwangbevel (art. 6:4:6). -/
@[artikel "6:4:6" 1, artikel "6:4:6" 8]
inductive VerhaalOp where
  | loon
  | uitkeringOfPensioen
  | bankrekening
  | anders
  deriving DecidableEq, Repr

@[artikel "6:4:6" 1, artikel "6:4:6" 2, artikel "6:4:6" 8]
def VerhaalOp.zonderDwangbevel (schuldsanering : Bool) (v : VerhaalOp) : Bool := v != .anders && !schuldsanering

/-- Art. 6:4:6 lid 3–7: de werkgever of bank moet betalen, tot alles is voldaan en hoogstens twee jaar; belanghebbenden hebben zes weken voor verzet. -/
@[artikel "6:4:6" 3, artikel "6:4:6" 4, artikel "6:4:6" 5, artikel "6:4:6" 6, artikel "6:4:6" 7]
def art6_4_6_verzetTot (toezending : Dag) : Dag := uitersteDag toezending 42

/-! ## Vervangende hechtenis en gijzeling (art. 6:4:7, 6:4:9, 6:4:20 en 6:6:25) -/

/-- Art. 6:4:7: gedeeltelijke betaling, ook tijdens de hechtenis, vermindert haar naar evenredigheid; gijzeling voor hetzelfde feit gaat eraf. -/
@[artikel "6:4:7" 1, artikel "6:4:7" 2, artikel "6:4:7" 3]
def art6_4_7_hechtenis (dagen verschuldigd voldaan gegijzeld : Nat) : Nat := evenredigeRest dagen verschuldigd voldaan - gegijzeld

/-- Een dag eerder vrij kost bij € 1.000 en twintig dagen € 50; een euro minder helpt niets. -/
example : art6_4_7_hechtenis 20 1000 50 0 = 19 ∧ art6_4_7_hechtenis 20 1000 49 0 = 20 := by decide

/-- Art. 6:6:25 lid 4: een dag gijzeling per volle € 25, tot een maximum. Art. 36e lid 11 en 36f lid 5 Sr rekenen met dezelfde maatstaf. -/
@[artikel "6:6:25" 4]
def gijzelingPerBedrag (bedrag maximum : Nat) : Nat := min (bedrag / 25) maximum

/-- Waarvoor wordt gegijzeld. -/
@[artikel "6:4:20" 1, artikel "6:6:25" 1]
inductive Gijzelingsgrond where
  /-- Art. 6:6:25 lid 1 onder a, met het aantal feiten. -/
  | boeteStrafbeschikking (feiten : Nat)
  /-- Art. 6:6:25 lid 1 onder b, met het maximum van de ontnemingsrechter in dagen. -/
  | ontneming (doorRechterBepaald : Nat)
  /-- Art. 6:4:20: de schadevergoedingsmaatregel, met het maximum van de strafrechter. -/
  | schadevergoeding (doorRechterBepaald : Nat)
  deriving DecidableEq, Repr

/-- **Wie beslist over de gijzeling?** Bij boete en ontneming de rechter (art. 6:6:25), bij de schadevergoeding het openbaar ministerie zelf (art. 6:4:20
lid 1): de strafrechter bepaalde de duur al. -/
@[artikel "6:4:20" 1, artikel "6:6:25" 1, artikel "6:6:25" 2, artikel "6:6:25" 3]
def Gijzelingsgrond.doorRechter : Gijzelingsgrond → Bool
  | .schadevergoeding _ => false
  | _ => true

/-- De langste gijzeling in dagen (art. 6:4:20 lid 2 en 6:6:25 lid 4). -/
@[artikel "6:4:20" 2, artikel "6:6:25" 4, artikel "6:6:25" 5]
def Gijzelingsgrond.maximum (bedrag : Nat) : Gijzelingsgrond → Nat
  | .boeteStrafbeschikking n => gijzelingPerBedrag bedrag (7 * n)
  | .ontneming m => gijzelingPerBedrag bedrag m
  | .schadevergoeding m => m

/-- **Art. 6:4:20 lid 3 en 6:6:25 lid 6: wie aannemelijk maakt dat hij niet kan betalen, wordt niet gegijzeld.** -/
@[artikel "6:4:20" 2, artikel "6:4:20" 3, artikel "6:6:25" 6]
def Gijzelingsgrond.duur (g : Gijzelingsgrond) (bedrag : Nat) (kanNietBetalen : Bool) : Nat := if kanNietBetalen then 0 else g.maximum bedrag

/-- Art. 6:6:25 lid 4: is deze duur toegestaan? "Ten minste één dag" en niet meer dan een dag per volle € 25. -/
@[artikel "6:6:25" 4]
def art6_6_25_toegestaan (feiten bedrag dagen : Nat) : Bool := decide (1 ≤ dagen) && decide (dagen ≤ (Gijzelingsgrond.boeteStrafbeschikking feiten).maximum bedrag)

/-- **Onder € 25 kan de rechter niet gijzelen**: minstens een dag, maar geen volle € 25. Geen enkele duur voldoet dan. -/
theorem art6_6_25_onder25 (n b d : Nat) (h : b < 25) : art6_6_25_toegestaan n b d = false := by
  have h0 : b / 25 = 0 := Nat.div_eq_of_lt h
  simp only [art6_6_25_toegestaan, Gijzelingsgrond.maximum, gijzelingPerBedrag, h0, Nat.zero_min]
  cases d <;> simp

/-- Art. 6:4:20 lid 4 en 5 en 6:6:25 lid 7 en 8: gijzeling eindigt door betaling of door de minister, en laat de schuld in stand. Vervangende hechtenis treedt
daarentegen in de plaats van de boete. -/
@[artikel "6:4:20" 4, artikel "6:4:20" 5, artikel "6:6:25" 7, artikel "6:6:25" 8]
def art6_4_20_schuldNa (schuld _dagenGegijzeld : Nat) : Nat := schuld

/-- Art. 6:4:9: bij ontneming gelden art. 6:4:1, 6:4:3 lid 1–3, 6:4:4–6:4:6 en 6:4:8; de verhogingen van art. 6:4:2 en de vervangende hechtenis niet. -/
@[artikel "6:4:9"]
def art6_4_9_vanToepassing (artikel : String) (lid : Nat) : Bool :=
  ["6:4:1", "6:4:4", "6:4:5", "6:4:6", "6:4:8"].contains artikel || (artikel == "6:4:3" && lid ≤ 3)

/-- **Wie een ontnemingsbedrag niet betaalt, krijgt geen aanmaningsverhoging; wie zijn boete van € 50 vergeet wel.** -/
theorem art6_4_9_geenVerhoging : art6_4_9_vanToepassing "6:4:2" 1 = false ∧ art6_4_9_vanToepassing "6:4:3" 4 = false := by decide

/-- Art. 6:4:8 lid 1 en 2 en 6:4:19: nadere regels; over administratiekosten alleen bij geldboeten. -/
@[artikel "6:4:8" 1, artikel "6:4:8" 2, artikel "6:4:19"]
def art6_4_8_administratiekosten (geldboete : Bool) : Bool := geldboete

/-! ## Schikking en waarborgsom (art. 6:4:18 en 6:4:21) -/

/-- Art. 6:4:18: een schikking over ontneming schorst de termijn van art. 511b; voldoening beëindigt de zaak. Terugvragen kan tot drie jaar na betaling. -/
@[artikel "6:4:18" 1, artikel "6:4:18" 2, artikel "6:4:18" 3]
def art6_4_18_terugvragenTot (betaald : Dag) : Dag := Kalender.jarenLater betaald 3

/-- Art. 6:4:21: de waarborgsom bij een voorwaardelijke straf moet binnen hoogstens drie maanden worden gestort. -/
@[artikel "6:4:21" 1, artikel "6:4:21" 2, artikel "6:4:21" 3]
def art6_4_21_stortenTot (uitvoerbaar : Dag) : Dag := uitvoerbaar + art136_maand 3

/-! ## Vermogensonderzoek (art. 6:4:22–6:4:29) -/

/-- Een onderzoek naar het vermogen van de veroordeelde (art. 6:4:22). -/
@[artikel "6:4:22" 1, artikel "6:4:22" 4, artikel "6:4:22" 5]
structure Vermogensonderzoek where
  nietVolledigBetaald : Bool
  aanzienlijkBedrag : Bool
  aanwijzingenVermogen : Bool
  machtigingRC : Bool
  /-- De duur van de machtiging en van elke verlenging in maanden. -/
  perioden : List Nat
  deriving DecidableEq, Repr

/-- Art. 6:4:22 lid 1–5: met machtiging, telkens hoogstens zes maanden en samen hoogstens twee jaar. -/
@[artikel "6:4:22" 1, artikel "6:4:22" 2, artikel "6:4:22" 3, artikel "6:4:22" 4, artikel "6:4:22" 5]
def Vermogensonderzoek.toegestaan (o : Vermogensonderzoek) : Bool :=
  o.nietVolledigBetaald && o.aanzienlijkBedrag && o.aanwijzingenVermogen && o.machtigingRC && o.perioden.all (fun p => decide (p ≤ 6)) &&
    decide (o.perioden.sum ≤ 24)

/-- Art. 6:4:22 lid 6–9: onderbreking schorst de duur; het onderzoek eindigt door sluiting, afloop van de machtiging of betaling. -/
@[artikel "6:4:22" 6, artikel "6:4:22" 7, artikel "6:4:22" 8, artikel "6:4:22" 9]
def art6_4_22_geeindigd (gesloten machtigingVerstreken betaald : Bool) : Bool := gesloten || machtigingVerstreken || betaald

/-- Bevoegdheden in dat onderzoek (art. 6:4:23–6:4:28). -/
@[artikel "6:4:23", artikel "6:4:24" 1, artikel "6:4:26" 1, artikel "6:4:27" 1, artikel "6:4:28" 1]
inductive Vermogensbevoegdheid where
  | doorzoeken
  | opgaveVermogen
  | identificerendeGegevens
  | stelselmatigVolgen
  | inkijken
  | gegevensVorderen
  | communicatiegegevens
  | tappen
  deriving DecidableEq, Repr

/-- Heeft de bevoegdheid naast de machtiging voor het onderzoek een eigen beslissing van de rechter-commissaris nodig? -/
@[artikel "6:4:23", artikel "6:4:24" 1, artikel "6:4:26" 6, artikel "6:4:27" 1, artikel "6:4:28" 2, artikel "6:4:28" 5]
def Vermogensbevoegdheid.eigenMachtiging : Vermogensbevoegdheid → Bool
  | .doorzoeken | .tappen => true
  | _ => false

/-- **Om een openstaande geldboete te innen mag een telefoon worden afgeluisterd.** Art. 6:4:28 eist een machtiging en een aanzienlijk bedrag, maar geen
misdrijf van een bepaalde zwaarte, zoals art. 126m. De duur is hoogstens vier weken per bevel. -/
@[artikel "6:4:28" 1, artikel "6:4:28" 2, artikel "6:4:28" 3, artikel "6:4:28" 4, artikel "6:4:28" 5, artikel "6:4:28" 6]
def art6_4_28_tappen (o : Vermogensonderzoek) (machtigingTap : Bool) (dagen : Nat) : Bool := o.toegestaan && machtigingTap && decide (dagen ≤ 28)

theorem art6_4_28_boete : art6_4_28_tappen ⟨true, true, true, true, [6]⟩ true 28 = true := by decide

/-- Art. 6:4:24, 6:4:26 en 6:4:27: toekomstige gegevens hoogstens vier weken per keer; ontsleutelen kan niet van de veroordeelde worden gevraagd; een woning
mag niet heimelijk worden betreden. -/
@[artikel "6:4:24" 1, artikel "6:4:24" 2, artikel "6:4:24" 3, artikel "6:4:24" 4, artikel "6:4:24" 5, artikel "6:4:24" 6, artikel "6:4:26" 1,
  artikel "6:4:26" 2, artikel "6:4:26" 3, artikel "6:4:26" 4, artikel "6:4:26" 5, artikel "6:4:26" 6, artikel "6:4:26" 7, artikel "6:4:27" 1,
  artikel "6:4:27" 2, artikel "6:4:27" 3, artikel "6:4:27" 4]
def art6_4_26_toegestaan (dagenVooruit : Nat) (ontsleutelenDoorVeroordeelde betredenWoning : Bool) : Bool :=
  decide (dagenVooruit ≤ 28) && !ontsleutelenDoorVeroordeelde && !betredenWoning

/-- Art. 6:4:25: het bevel is schriftelijk, of mondeling en onverwijld op schrift, met naam, duur en wijze; de uitvoering staat in een proces-verbaal. -/
@[artikel "6:4:25" 1, artikel "6:4:25" 2, artikel "6:4:25" 3, artikel "6:4:25" 4, artikel "6:4:25" 5, artikel "6:4:25" 6]
def art6_4_25_geldig (schriftelijkOfOnverwijldVastgelegd naam duur plaatsBijBetreden : Bool) : Bool :=
  schriftelijkOfOnverwijldVastgelegd && naam && duur && plaatsBijBetreden

/-- Art. 6:4:29: twee maanden na het einde en de mededeling worden de gegevens vernietigd. -/
@[artikel "6:4:29" 1, artikel "6:4:29" 2]
def art6_4_29_vernietigenVanaf (geeindigd medegedeeld : Dag) : Dag := (max geeindigd medegedeeld : Nat) + art136_maand 2

/-! ## Bijkomende straffen (art. 6:5:1–6:5:3) -/

/-- Art. 6:5:1–6:5:3: verbeurdverklaring van voorwerpen buiten beslag: uitleveren of de geschatte waarde betalen, anders verhaal zoals bij een boete; een
vordering door betekening aan de schuldenaar. -/
@[artikel "6:5:1" 1, artikel "6:5:1" 2, artikel "6:5:1" 3, artikel "6:5:2", artikel "6:5:3"]
def art6_5_1_verhaal (uitgeleverd waardeBetaald termijnVerstreken : Bool) : Bool := termijnVerstreken && !uitgeleverd && !waardeBetaald

/-! ## De rechter over geldsancties (art. 6:6:24, 6:6:26 en 6:6:27) -/

/-- Art. 6:6:24 en 6:6:27: bezwaar binnen veertien dagen na de beslissing op een verzoek om teruggave, of als er na dertig dagen niets is beslist. -/
@[artikel "6:6:24" 1, artikel "6:6:24" 2, artikel "6:6:24" 3, artikel "6:6:27" 1, artikel "6:6:27" 2, artikel "6:6:27" 3, artikel "6:6:27" 4]
def art6_6_24_bezwaarMogelijk (verzoek : Dag) (beslissingBekend : Option Dag) (nu : Dag) : Bool :=
  match beslissingBekend with
  | some b => tijdig b 14 nu
  | none => decide (verzoek + 30 < nu)

/-- Art. 6:6:26 lid 1, 3, 4 en 5: vermindering of kwijtschelding van een ontnemingsbedrag, tot drie jaar na de laatste betaling. Zolang er nog iets openstaat
loopt die termijn niet. -/
@[artikel "6:6:26" 1, artikel "6:6:26" 3, artikel "6:6:26" 4, artikel "6:6:26" 5]
def art6_6_26_verzoekMogelijk (laatsteBetaling : Option Dag) (nu : Dag) : Bool := laatsteBetaling.all fun b => decide (nu ≤ Kalender.jarenLater b 3)

/-- **Na een schikking en na een vonnis heeft de veroordeelde even lang om geld terug te vragen**: drie jaar vanaf de laatste betaling (6:4:18 lid 3 en 6:6:26 lid 4), de schrikkeldag
meegeteld. Zolang nog iets openstaat, begint de termijn niet. -/
theorem art6_4_18_6_6_26_gelijk (betaald nu : Dag) :
    art6_6_26_verzoekMogelijk (some betaald) nu = decide (nu ≤ art6_4_18_terugvragenTot betaald) ∧ art6_6_26_verzoekMogelijk none nu = true ∧
      art6_4_18_terugvragenTot (Datum.nr ⟨2025, 3, 1⟩) = Datum.nr ⟨2028, 3, 1⟩ := ⟨rfl, rfl, by decide +kernel⟩

/-- Art. 6:6:26 lid 2: is te veel ontnomen, dan *moet* de rechter minstens het verschil teruggeven of kwijtschelden. -/
@[artikel "6:6:26" 2]
def art6_6_26_minimum (vastgesteld werkelijk : Nat) : Nat := vastgesteld - werkelijk

end Wetgeving.WetboekVanStrafvordering
