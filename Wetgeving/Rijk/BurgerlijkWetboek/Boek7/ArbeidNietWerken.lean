import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoonbetaling

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: loon zonder arbeid (art. 7:628)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. Het loon bij ziekte staat in `ArbeidZiekteloon.lean`, de oproepovereenkomst in `ArbeidOproep.lean`.

**Lezingen.**
1. *Zes maanden (lid 5).* Het tijdvak begint op de eerste dag van de arbeidsovereenkomst zelf en loopt zoals een loontijdvak (`maandenVanaf`): wie op 31 augustus begint, heeft zes maanden tot en met 28 februari.
2. *In totaal zes maanden (lid 6).* Alleen de tijd telt waarover eerder een uitsluiting was afgesproken; tussenpozen en tijd zonder uitsluiting tellen niet. Wat eerder is gebruikt, telt alsof het direct voor deze overeenkomst lag. Andere lezing: alleen de
   eerste zes maanden van de hele keten komen in aanmerking, ook als daarin niets was uitgesloten.
3. *Opvolging (lid 6).* Van art. 7:668a gebruiken wij de tussenpoos van ten hoogste zes maanden en de opvolgende werkgever. Of de overeenkomsten voor bepaalde tijd zijn, telt niet. Andere lezing: alleen overeenkomsten voor bepaalde tijd, want daarover gaat 7:668a lid 1.
4. *Verlenging (lid 7).* De cao verlengt de tijd waarin mag worden afgeweken; de uitsluiting zelf moet nog steeds op de manier van lid 5 zijn afgesproken. De langere periode geldt ook voor het totaal van lid 6, omdat dat over "een afwijking als bedoeld in lid 5" gaat. Andere
   lezingen: de cao sluit het loon zelf uit; en het totaal van lid 6 blijft zes maanden. Een grens aan de verlenging noemt de wet niet.
5. *Te lange uitsluiting (lid 5 en 10).* Alleen nietig voor de tijd na de grens; de rest blijft. Andere lezing: het hele beding is nietig.
6. *Verzekering of fonds (lid 2).* "waarin de deelneming is overeengekomen" hoort bij verzekering en bij fonds. Andere lezing: alleen bij fonds, zodat elke verzekeringsuitkering het loon verlaagt.
7. *Lid 8.* Zet de minister lid 5 opzij, dan kan er niets worden uitgesloten, want lid 6 en 7 bouwen daarop voort. Zet hij alleen lid 6 opzij, dan begint de periode bij elke overeenkomst opnieuw.
8. *Geheel of gedeeltelijk (lid 1).* `NietGewerkt` gaat over uren met één oorzaak. Komt een deel voor rekening van de werknemer en een deel niet, dan zijn dat twee gevallen.

**Invoer.** Wat "in redelijkheid voor rekening van de werknemer" komt, het gemiddelde loon van lid 3 (de wet zegt niet over welke tijd), en de ministeriële regelingen van lid 8 en 9. Die zijn niet gezocht.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Om welk loon het gaat (art. 7:628 lid 1 en 3) -/

/-- Hoe het loon is vastgesteld. -/
@[artikel "7:628" 1, artikel "7:628" 3]
inductive Loonbasis where
  /-- "naar tijdruimte vastgesteld": het loon over de niet gewerkte tijd. -/
  | naarTijdruimte (loon : Nat)
  /-- "op andere wijze": `gemiddeld` is "het gemiddelde loon dat de werknemer, wanneer hij niet verhinderd was geweest, gedurende die tijd had kunnen verdienen". -/
  | anders (gemiddeld : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 1 en 3: het loon over de tijd waarin niet is gewerkt. -/
@[artikel "7:628" 1, artikel "7:628" 3]
def Loonbasis.loon : Loonbasis → Nat
  | .naarTijdruimte l | .anders l => l

/-! ## Uitkeringen die van het loon afgaan (art. 7:628 lid 2) -/

/-- Waar een uitkering uit komt. -/
@[artikel "7:628" 2, artikel "7:629" 5]
inductive Uitkeringsbron where
  /-- "enige wettelijk voorgeschreven verzekering" -/
  | wettelijkeVerzekering
  /-- Een andere verzekering of een fonds. `volgtUitArbeidsovereenkomst`: de deelneming "is overeengekomen bij of voortvloeit uit de arbeidsovereenkomst". `neemtDeel`: de werknemer neemt erin deel (art. 7:629 lid 5). -/
  | verzekeringOfFonds (volgtUitArbeidsovereenkomst neemtDeel : Bool)
  /-- Iets anders, zoals een gift. -/
  | anders
  deriving DecidableEq, Repr

/-- Een geldelijke uitkering die de werknemer toekomt, ook als hij haar nog niet heeft ontvangen. -/
@[artikel "7:628" 2, artikel "7:629" 5]
structure Loonuitkering where
  bron : Uitkeringsbron
  bedrag : Nat
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 2: gaat deze uitkering van het loon af? -/
@[artikel "7:628" 2]
def Uitkeringsbron.verlaagtLoon628 : Uitkeringsbron → Bool
  | .wettelijkeVerzekering => true
  | .verzekeringOfFonds uitArbeid _ => uitArbeid
  | .anders => false

/-- Art. 7:628 lid 2: het bedrag waarmee het loon wordt verminderd. -/
@[artikel "7:628" 2]
def art7_628_lid2_vermindering (u : List Loonuitkering) : Nat := ((u.filter (·.bron.verlaagtLoon628)).map (·.bedrag)).sum

/-! ## Overeenkomsten die elkaar opvolgen (art. 7:628 lid 6 en 7:628a lid 5 tot en met 7) -/

/-- Een arbeidsovereenkomst van een werknemer, met de uitsluiting van het loon die daarin stond. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
structure Dienstverband where
  van : Dag
  /-- De laatste dag; `none`: zij loopt nog. -/
  totEnMet : Option Dag := none
  /-- De werkgever, als nummer. -/
  werkgever : Nat := 1
  /-- Is de werkgever een andere dan de vorige, dan moeten zij "ten aanzien van de verrichte arbeid redelijkerwijze geacht … worden elkaars opvolger te zijn". Of de nieuwe wist wat hij aan de werknemer had, telt niet. -/
  opvolgendWerkgever : Bool := false
  /-- Tot en met welke dag het loon zonder arbeid in deze overeenkomst was uitgesloten; `none`: niet. -/
  uitgeslotenTotEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 5 en 6 (en 7:668a lid 1): volgt een overeenkomst die op dag `nieuw` begint, een die op dag `einde` eindigde, op "met tussenpozen van ten hoogste zes maanden"? De tussenpoos begint op de dag na `einde`. -/
@[artikel "7:628a" 5, artikel "7:628a" 6, artikel "7:668a" 1]
def binnenZesMaanden (einde nieuw : Dag) : Bool := decide (einde < nieuw) && decide (nieuw ≤ termijnEindeMaanden einde 6 + 1)

/-- Volgt deze overeenkomst op een eerdere, bij dezelfde werkgever of een opvolger (art. 7:628a lid 7, 7:668a lid 2)? -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.volgtOp (nieuw oud : Dienstverband) : Bool := oud.totEnMet.any (binnenZesMaanden · nieuw.van) && (nieuw.werkgever == oud.werkgever || nieuw.opvolgendWerkgever)

/-- De eerdere overeenkomsten die zonder te lange onderbreking aan deze voorafgaan. `eerdere`: de laatste eerst. -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.voorgangers (nu : Dienstverband) : List Dienstverband → List Dienstverband
  | [] => []
  | e :: rest => if nu.volgtOp e then e :: e.voorgangers rest else []

/-- **Precies zes maanden ertussen is nog een opvolging, een dag meer niet.** Eindigt het werk op 31 maart, dan kan het tot en met 1 oktober weer beginnen. Eindigt het op 31 augustus, dan tot en met 1 maart. -/
theorem binnenZesMaanden_grens : let b (e n : Datum) := binnenZesMaanden e.nr n.nr
    b ⟨2026, 3, 31⟩ ⟨2026, 10, 1⟩ = true ∧ b ⟨2026, 3, 31⟩ ⟨2026, 10, 2⟩ = false ∧ b ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = true ∧ b ⟨2026, 8, 31⟩ ⟨2027, 3, 2⟩ = false ∧ b ⟨2026, 3, 31⟩ ⟨2026, 4, 1⟩ = true ∧ b ⟨2026, 3, 31⟩ ⟨2026, 3, 31⟩ = false := by decide +kernel

/-- **Een andere werkgever telt alleen mee als hij de opvolger is**, en één te lange onderbreking breekt de keten, ook voor alles wat ervoor lag. Een overeenkomst die nog loopt, is geen voorganger. -/
theorem Dienstverband.voorgangers_keten : let d (v t : Nat) (w : Nat) (o : Bool) : Dienstverband := { van := v, totEnMet := some t, werkgever := w, opvolgendWerkgever := o }
    let a := d 1 100 1 false; let b := d 110 200 1 false
    (d 210 300 1 false).voorgangers [b, a] = [b, a] ∧ (d 210 300 2 false).voorgangers [b, a] = [] ∧ (d 210 300 2 true).voorgangers [b, a] = [b, a] ∧ (d 500 600 1 false).voorgangers [b, a] = [] ∧
    (d 510 600 1 false).voorgangers [d 410 500 1 false, a] = [d 410 500 1 false] ∧ (d 210 300 1 false).voorgangers [{ van := 1 }] = [] := by decide +kernel

/-! ## Afwijken: het loon uitsluiten (art. 7:628 lid 5 tot en met 8 en lid 10) -/

/-- Een verlenging van de periode van lid 5 (art. 7:628 lid 7). -/
@[artikel "7:628" 7]
structure Periodeverlenging where
  bron : Afspraakbron := .cao
  /-- De functie staat in die cao of regeling: "voor bij die overeenkomst of regeling te bepalen functies". -/
  functieAangewezen : Bool := true
  /-- "incidenteel van aard" -/
  incidenteel : Bool := true
  /-- "geen vaste omvang" -/
  geenVasteOmvang : Bool := true
  /-- Hoe lang de periode wordt, in maanden vanaf het begin. -/
  maanden : Nat
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 7: mag de periode zo worden verlengd? -/
@[artikel "7:628" 7]
def Periodeverlenging.mag (p : Periodeverlenging) : Bool := collectieveBronnen.contains p.bron && p.functieAangewezen && p.incidenteel && p.geenVasteOmvang

/-- Een regeling van de minister voor een bedrijfstak of een deel daarvan (art. 7:628 lid 8). -/
@[artikel "7:628" 8]
structure Sectorregeling where
  /-- "op verzoek van de Stichting van de Arbeid" -/
  opVerzoekStichting : Bool := true
  /-- De leden die zij niet van toepassing verklaart. -/
  leden : List Nat
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 8: zet deze regeling dit lid opzij? Dat kan alleen met "lid 5, 6 of 7". -/
@[artikel "7:628" 8]
def Sectorregeling.sluitUit (s : Sectorregeling) (lid : Nat) : Bool := s.opVerzoekStichting && [5, 6, 7].contains lid && s.leden.contains lid

/-- Art. 7:628 lid 5: afwijken van lid 1 "bij schriftelijke overeenkomst of bij regeling door of namens een daartoe bevoegd bestuursorgaan". Lid 10: elk ander beding is nietig. Een cao staat niet in lid 5. -/
@[artikel "7:628" 5, artikel "7:628" 10]
def art7_628_lid5_dwang : Arbeidsdwang := .tenNadeleAlleen [.schriftelijk, .bestuursorgaan] (some .nietig)

/-- Art. 7:628 lid 10: "Elk beding dat ten nadele van de werknemer afwijkt van dit artikel is nietig". Zo is het bij de andere leden dan lid 1, en bij lid 1 buiten de periode van lid 5 tot en met 7. -/
@[artikel "7:628" 10]
def art7_628_lid10_dwang : Arbeidsdwang := .tenNadeleAlleen [] (some .nietig)

/-- Een beding dat de werkgever geen loon betaalt als er niet wordt gewerkt, met wat daarvoor telt. -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7, artikel "7:628" 8]
structure Loonuitsluiting where
  bron : Afspraakbron := .schriftelijk
  /-- De arbeidsovereenkomst waarin het beding staat. -/
  contract : Dienstverband
  /-- Eerdere arbeidsovereenkomsten, de laatste eerst. -/
  eerdere : List Dienstverband := []
  /-- Tot en met welke dag de uitsluiting is afgesproken; `none`: zonder einde. -/
  totEnMet : Option Dag := none
  verlenging : Option Periodeverlenging := none
  sector : Option Sectorregeling := none
  deriving DecidableEq, Repr

/-- Zet de sectorregeling dit lid opzij? -/
@[artikel "7:628" 8]
def Loonuitsluiting.ligtStil (u : Loonuitsluiting) (lid : Nat) : Bool := u.sector.any (·.sluitUit lid)

/-- Art. 7:628 lid 5 en 7: hoeveel maanden er mag worden uitgesloten: zes, of de langere periode van lid 7. -/
@[artikel "7:628" 5, artikel "7:628" 7]
def Loonuitsluiting.maanden (u : Loonuitsluiting) : Nat := match u.verlenging with
  | some p => if p.mag && !u.ligtStil 7 then max 6 p.maanden else 6
  | none => 6

/-- Art. 7:628 lid 6: hoeveel dagen het loon al was uitgesloten in de overeenkomsten die aan deze voorafgaan. -/
@[artikel "7:628" 6]
def Loonuitsluiting.alGebruikt (u : Loonuitsluiting) : Nat :=
  if u.ligtStil 6 then 0 else ((u.contract.voorgangers u.eerdere).map fun e => match e.uitgeslotenTotEnMet, e.totEnMet with
    | some x, some t => min x t + 1 - e.van
    | _, _ => 0).sum

/-- Art. 7:628 lid 5, 6 en 7: de laatste dag waarop het loon in deze overeenkomst kan zijn uitgesloten (lezing 2). -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7]
def Loonuitsluiting.grens (u : Loonuitsluiting) : Dag := maandenVanaf (u.contract.van - u.alGebruikt) u.maanden

/-- Art. 7:628 lid 5 tot en met 8 en lid 10: hoe staat de uitsluiting ervoor voor dag `op`? -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7, artikel "7:628" 8, artikel "7:628" 10]
def Loonuitsluiting.geldigheid (u : Loonuitsluiting) (op : Dag) : Geldigheid :=
  (if decide (op ≤ u.grens) && !u.ligtStil 5 then art7_628_lid5_dwang else art7_628_lid10_dwang).beding u.bron true

/-- Heeft de werknemer op dag `op` door dit beding "geen recht … op het naar tijdruimte vastgestelde loon, indien hij de overeengekomen arbeid niet heeft verricht" (de woorden van art. 7:628a lid 9 onder b)? -/
@[artikel "7:628" 5, artikel "7:628" 7, artikel "7:628a" 9]
def Loonuitsluiting.werkt (u : Loonuitsluiting) (op : Dag) : Bool := decide (u.contract.van ≤ op) && u.totEnMet.all (op ≤ ·) && u.geldigheid op == .geldig

/-- **Zes maanden, op papier.** Wie op 1 januari 2026 begint, kan zonder loon zitten tot en met 30 juni; op 1 juli niet meer, ook niet als het contract dat zegt. Mondeling of alleen in een cao is het beding nietig, niet vernietigbaar. -/
theorem art7_628_lid5_zesMaanden : let u (b : Afspraakbron) : Loonuitsluiting := { bron := b, contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }
    (u .schriftelijk).werkt (Datum.nr ⟨2026, 6, 30⟩) = true ∧ (u .schriftelijk).geldigheid (Datum.nr ⟨2026, 7, 1⟩) = .nietig ∧ (u .schriftelijk).werkt (Datum.nr ⟨2026, 7, 1⟩) = false ∧ (u .bestuursorgaan).werkt (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    (u .cao).geldigheid (Datum.nr ⟨2026, 1, 1⟩) = .nietig ∧ (u .mondeling).geldigheid (Datum.nr ⟨2026, 1, 1⟩) = .nietig ∧ (u .schriftelijk).werkt (Datum.nr ⟨2025, 12, 31⟩) = false ∧
    { u .schriftelijk with totEnMet := some (Datum.nr ⟨2026, 3, 31⟩) }.werkt (Datum.nr ⟨2026, 4, 1⟩) = false ∧ { u .schriftelijk with totEnMet := some (Datum.nr ⟨2026, 3, 31⟩) }.werkt (Datum.nr ⟨2026, 3, 31⟩) = true ∧
    { u .schriftelijk with contract := { van := Datum.nr ⟨2026, 8, 31⟩ } }.grens = Datum.nr ⟨2027, 2, 28⟩ := by decide +kernel

/-- **Een nieuw contract geeft geen nieuwe zes maanden.** Was het loon eerst al drie maanden uitgesloten (januari tot en met maart, 90 dagen), dan blijven er in een contract vanaf 1 mei nog drie over, tot en met 30 juli. Liep er zonder uitsluiting een contract, of meer dan zes maanden geen, dan
begint de telling opnieuw. Bij een andere werkgever telt het eerdere alleen als hij de opvolger is. -/
theorem art7_628_lid6_samen : let eerst (x : Option Datum) : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 3, 31⟩), uitgeslotenTotEnMet := x.map Datum.nr }
    let grens (x : Option Datum) (van : Datum) (w : Nat) (o : Bool) := Kalender.datumVan (Loonuitsluiting.grens { contract := { van := van.nr, werkgever := w, opvolgendWerkgever := o }, eerdere := [eerst x] })
    grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 1 false = ⟨2026, 7, 30⟩ ∧ grens (some ⟨2026, 6, 30⟩) ⟨2026, 5, 1⟩ 1 false = ⟨2026, 7, 30⟩ ∧ grens none ⟨2026, 5, 1⟩ 1 false = ⟨2026, 10, 31⟩ ∧ grens (some ⟨2026, 3, 31⟩) ⟨2026, 10, 2⟩ 1 false = ⟨2027, 4, 1⟩ ∧
    grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 2 false = ⟨2026, 10, 31⟩ ∧ grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 2 true = ⟨2026, 7, 30⟩ := by decide +kernel

/-- **Was alles al opgebruikt, dan is er vanaf de eerste dag recht op loon.** -/
theorem art7_628_lid6_op : let eerst : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 6, 30⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 6, 30⟩) }
    let u : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 8, 1⟩ }, eerdere := [eerst] }
    u.werkt (Datum.nr ⟨2026, 8, 1⟩) = false ∧ { u with eerdere := [] }.werkt (Datum.nr ⟨2026, 8, 1⟩) = true := by decide +kernel

/-- **Langer dan zes maanden alleen in een cao of regeling, voor aangewezen los werk zonder vaste omvang.** Alle eisen zijn nodig. Een cao die de periode op vier maanden zet, maakt haar niet korter. -/
theorem art7_628_lid7_eisen : let u (p : Periodeverlenging) : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 1, 1⟩ }, verlenging := some p }; let p : Periodeverlenging := { maanden := 12 }
    (u p).grens = Datum.nr ⟨2026, 12, 31⟩ ∧ (u { p with bron := .bestuursorgaan }).maanden = 12 ∧ (u { p with bron := .schriftelijk }).maanden = 6 ∧ (u { p with functieAangewezen := false }).maanden = 6 ∧
    (u { p with incidenteel := false }).maanden = 6 ∧ (u { p with geenVasteOmvang := false }).maanden = 6 ∧ (u { p with maanden := 4 }).maanden = 6 ∧ ({ u p with bron := .cao }).werkt (Datum.nr ⟨2026, 2, 1⟩) = false := by decide +kernel

/-- **De minister kan een bedrijfstak de uitsluiting helemaal afnemen, of alleen de verlenging**, maar alleen op verzoek van de Stichting van de Arbeid. Zonder lid 6 telt een eerder contract niet mee. Andere leden kan hij niet opzijzetten. -/
theorem art7_628_lid8_bedrijfstak : let eerst : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 3, 31⟩), uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 3, 31⟩) }
    let u (s : Sectorregeling) : Loonuitsluiting := { contract := { van := Datum.nr ⟨2026, 5, 1⟩ }, eerdere := [eerst], verlenging := some { maanden := 12 }, sector := some s }; let mei := Datum.nr ⟨2026, 5, 1⟩
    (u ⟨true, [5]⟩).geldigheid mei = .nietig ∧ (u ⟨false, [5]⟩).geldigheid mei = .geldig ∧ (u ⟨true, [7]⟩).maanden = 6 ∧ (u ⟨true, [7]⟩).geldigheid mei = .geldig ∧ (u ⟨true, [6]⟩).alGebruikt = 0 ∧ (u ⟨true, [7]⟩).alGebruikt = 90 ∧
    (Sectorregeling.mk true [1, 2, 4, 10]).sluitUit 2 = false := by decide +kernel

/-! ## Hoeveel loon er is verschuldigd (art. 7:628 lid 1 tot en met 4 en lid 9) -/

/-- De regeling van de minister voor buitengewone omstandigheden (art. 7:628 lid 9), zoals zij dit geval raakt. -/
@[artikel "7:628" 9]
structure Calamiteitenregeling where
  /-- Het niet werken "het gevolg is van bij die regeling te bepalen buitengewone omstandigheden". -/
  gevolgVanOmstandigheid : Bool := true
  /-- "aan bij die regeling te bepalen voorwaarden wordt voldaan" -/
  voorwaardenVervuld : Bool := true
  /-- Het deel van het loon waarvoor de verplichting niet geldt; `none`: "geheel". -/
  vrijgesteld : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 7:628 lid 9: wat er van de verplichting overblijft. -/
@[artikel "7:628" 9]
def Calamiteitenregeling.rest (c : Calamiteitenregeling) (loon : Nat) : Nat := if c.gevolgVanOmstandigheid && c.voorwaardenVervuld then c.vrijgesteld.elim 0 (loon - ·) else loon

/-- Tijd op dag `op` waarin de overeengekomen arbeid door één oorzaak niet is verricht. -/
@[artikel "7:628" 1]
structure NietGewerkt where
  op : Dag
  basis : Loonbasis
  /-- Het niet werken behoort "in redelijkheid voor rekening van de werknemer … te komen" (open norm). Lid 1 maakt dit de uitzondering: blijft het in het midden, dan is er recht op loon. -/
  voorRekeningWerknemer : Bool := false
  uitsluiting : Option Loonuitsluiting := none
  calamiteit : Option Calamiteitenregeling := none
  uitkeringen : List Loonuitkering := []
  /-- Lid 4: "de onkosten die de werknemer zich door het niet-verrichten van de arbeid heeft bespaard". -/
  bespaard : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:628: hoeveel loon is verschuldigd over tijd waarin niet is gewerkt? -/
@[artikel "7:628" 1, artikel "7:628" 2, artikel "7:628" 3, artikel "7:628" 4, artikel "7:628" 5, artikel "7:628" 9]
def NietGewerkt.loon (n : NietGewerkt) : Nat :=
  if n.voorRekeningWerknemer || n.uitsluiting.any (·.werkt n.op) then 0
  else n.calamiteit.elim n.basis.loon (·.rest n.basis.loon) - art7_628_lid2_vermindering n.uitkeringen - n.bespaard

/-- **Geen werk, wel loon, tenzij het aan de werknemer ligt.** Ligt de machine stil, dan is het hele loon verschuldigd. Voor stukloon is dat het gemiddelde dat hij had kunnen verdienen. -/
theorem art7_628_lid1_lid3 (d l : Nat) : ({ op := d, basis := .naarTijdruimte l } : NietGewerkt).loon = l ∧ ({ op := d, basis := .anders l } : NietGewerkt).loon = l ∧
    ({ op := d, basis := .naarTijdruimte l, voorRekeningWerknemer := true } : NietGewerkt).loon = 0 := by
  simp [NietGewerkt.loon, Loonbasis.loon, art7_628_lid2_vermindering]

/-- **Een WW-uitkering en de bespaarde reiskosten gaan van het loon af.** Van € 200 loon blijft bij een uitkering van € 50 en € 10 reiskosten € 140 over. Een uitkering uit een fonds telt alleen als de deelneming uit het werk volgt; wat iemand zelf verzekerde, houdt hij. -/
theorem art7_628_lid2_lid4 : let n (b : Uitkeringsbron) : NietGewerkt := { op := 1, basis := .naarTijdruimte 20000, uitkeringen := [⟨b, 5000⟩], bespaard := 1000 }
    (n .wettelijkeVerzekering).loon = 14000 ∧ (n (.verzekeringOfFonds true true)).loon = 14000 ∧ (n (.verzekeringOfFonds false true)).loon = 19000 ∧ (n .anders).loon = 19000 ∧
    { n .wettelijkeVerzekering with bespaard := 20000 }.loon = 0 ∧ { n .wettelijkeVerzekering with uitkeringen := [⟨.wettelijkeVerzekering, 5000⟩, ⟨.anders, 1⟩, ⟨.wettelijkeVerzekering, 100⟩] }.loon = 13900 := by decide

/-- **Een oproepkracht zonder oproep krijgt de eerste zes maanden niets en daarna zijn loon.** -/
theorem art7_628_lid5_gevolg : let n (d : Datum) : NietGewerkt := { op := d.nr, basis := .naarTijdruimte 20000, uitsluiting := some { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } } }
    (n ⟨2026, 6, 30⟩).loon = 0 ∧ (n ⟨2026, 7, 1⟩).loon = 20000 := by decide +kernel

/-- **Bij extreem weer kan een regeling de werkgever vrijstellen, geheel of voor een deel.** Beide eisen van lid 9 gelden. Een uitkering gaat af van wat dan nog verschuldigd is. -/
theorem art7_628_lid9_weer : let n (c : Calamiteitenregeling) : NietGewerkt := { op := 1, basis := .naarTijdruimte 20000, calamiteit := some c }
    (n {}).loon = 0 ∧ (n { vrijgesteld := some 15000 }).loon = 5000 ∧ (n { gevolgVanOmstandigheid := false }).loon = 20000 ∧ (n { voorwaardenVervuld := false }).loon = 20000 ∧
    { n { vrijgesteld := some 15000 } with uitkeringen := [⟨.wettelijkeVerzekering, 2000⟩] }.loon = 3000 := by decide

/-- **Andere nadelige afspraken over dit artikel zijn nietig, in welke vorm ook**: bijvoorbeeld dat ook een eigen verzekering van het loon afgaat. Daarvoor hoeft de werknemer niets te vernietigen (art. 7:614). Beter dan de wet mag altijd. -/
theorem art7_628_lid10_nietig (b : Afspraakbron) (beroep : Option Dag) : art7_628_lid10_dwang.beding b true = .nietig ∧ art7_614_grond art7_628_lid10_dwang b true beroep = none ∧ art7_628_lid10_dwang.beding b false = .geldig ∧ art7_628_lid5_dwang.beding b false = .geldig := by
  cases b <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Ook dit loon moet op tijd worden betaald**: de wettelijke verhoging van art. 7:625 loopt over wat na lid 2 en 4 overblijft. -/
theorem art7_628_naast_625 : let n : NietGewerkt := { op := Datum.nr ⟨2026, 6, 15⟩, basis := .naarTijdruimte 20000, uitkeringen := [⟨.wettelijkeVerzekering, 5000⟩], bespaard := 1000 }
    ({ betaaldag := Datum.nr ⟨2026, 7, 1⟩, loon := n.loon } : Loonachterstand).verhoging (Datum.nr ⟨2026, 7, 7⟩) = 5 * 14000 := by decide +kernel

end Wetgeving.BurgerlijkWetboek
