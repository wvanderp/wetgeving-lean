import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoonbetaling

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 2: loon zonder arbeid (art. 7:628)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. Het loon bij ziekte staat in `ArbeidZiekteloon.lean`, de oproepovereenkomst in `ArbeidOproep.lean`.

**Lezingen.**
1. *Zes maanden (lid 5).* Het tijdvak begint op de eerste dag van de arbeidsovereenkomst zelf en loopt zoals een loontijdvak (`maandenVanaf`): wie op 31 augustus begint, heeft zes maanden tot en met 28 februari.
2. *In totaal zes maanden (lid 6).* Alleen de tijd telt waarover eerder een uitsluiting was afgesproken; tussenpozen en tijd zonder uitsluiting tellen niet. Elk eerder stuk telt in hele maanden vanaf zijn eigen begin, plus losse dagen (`maandenEnDagen`). De maanden gaan in maanden van de zes af,
   en daarna de losse dagen in dagen. Andere lezingen: alles in dagen, zodat zes maanden in de ene tijd van het jaar langer zijn dan in de andere; of alleen de eerste zes maanden van de hele keten komen in aanmerking, ook als daarin niets was uitgesloten.
3. *Opvolging (lid 6).* Van art. 7:668a gebruiken wij de tussenpoos van ten hoogste zes maanden (lid 1) en de opvolgende werkgever (lid 2). De rest doet niet mee: of de overeenkomsten voor bepaalde tijd zijn, de 36 maanden en het aantal van drie, en de uitzonderingen en afwijkingen van lid 3 en verder.
   Andere lezing: "als bedoeld in artikel 668a" sluit alles uit waarop dat artikel niet van toepassing is, zoals overeenkomsten voor onbepaalde tijd of een kortere tussenpoos uit de cao. Een baan bij een ander, die geen opvolger is, breekt de keten niet.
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
  /-- De eerdere werkgevers van wie deze "ten aanzien van de verrichte arbeid redelijkerwijze geacht moet … worden" de opvolger te zijn. Of hij wist wat hij aan de werknemer had, telt niet. -/
  opvolgerVan : List Nat := []
  /-- Tot en met welke dag het loon zonder arbeid in deze overeenkomst was uitgesloten; `none`: niet. -/
  uitgeslotenTotEnMet : Option Dag := none
  /-- Waar die uitsluiting stond. -/
  uitsluitingIn : Afspraakbron := .schriftelijk
  deriving DecidableEq, Repr

/-- Art. 7:628a lid 5 en 6 (en 7:668a lid 1): volgt een overeenkomst die op dag `nieuw` begint, een die op dag `einde` eindigde, op "met tussenpozen van ten hoogste zes maanden"? De tussenpoos begint op de dag na `einde`. -/
@[artikel "7:628a" 5, artikel "7:628a" 6, artikel "7:668a" 1]
def binnenZesMaanden (einde nieuw : Dag) : Bool := decide (einde < nieuw) && decide (nieuw ≤ termijnEindeMaanden einde 6 + 1)

/-- Hoort een eerdere overeenkomst bij dezelfde reeks: bij dezelfde werkgever, of bij een werkgever van wie deze de opvolger is (art. 7:628a lid 7, 7:668a lid 2)? -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.zelfdeReeks (nieuw oud : Dienstverband) : Bool := nieuw.werkgever == oud.werkgever || nieuw.opvolgerVan.contains oud.werkgever

/-- De eerdere overeenkomsten die zonder te lange onderbreking aan deze voorafgaan. `eerdere`: de laatste eerst. Werk bij een ander, die geen opvolger is, telt niet mee en breekt niets: de tussenpoos loopt van de ene overeenkomst in de reeks tot de volgende. -/
@[artikel "7:628" 6, artikel "7:628a" 5, artikel "7:628a" 7]
def Dienstverband.voorgangers (nu : Dienstverband) : List Dienstverband → List Dienstverband
  | [] => []
  | e :: rest =>
    if !nu.zelfdeReeks e then nu.voorgangers rest
    else if e.totEnMet.any (binnenZesMaanden · nu.van) then e :: e.voorgangers rest else []

/-- Loopt de overeenkomst op dag `op`? -/
@[artikel "7:628a" 8]
def Dienstverband.loopt (d : Dienstverband) (op : Dag) : Bool := decide (d.van ≤ op) && d.totEnMet.all (op ≤ ·)

/-- Hoeveel hele maanden, geteld vanaf het begin, en hoeveel dagen daarna er in dit tijdvak zitten. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def maandenEnDagen (van totEnMet : Dag) : Nat × Nat :=
  let m := ((List.range ((totEnMet + 1 - van) / 28 + 1)).filter fun i => maandenVanaf van (i + 1) ≤ totEnMet).length
  (m, totEnMet - maandenVanaf van m)

/-- De laatste dag van een tijd van `maanden` maanden die op dag `van` verder loopt, als er al `gebruikt` voorbij is. Is alles op, dan ligt die dag voor `van`. -/
@[artikel "7:628" 6, artikel "7:628a" 5]
def eindeNaGebruik (van maanden : Nat) (gebruikt : Nat × Nat) : Dag := (if maanden ≤ gebruikt.1 then van - 1 else maandenVanaf van (maanden - gebruikt.1)) - gebruikt.2

/-- **Zoveel maanden zijn altijd zoveel maanden, in welk deel van het jaar ook**, ook als het tijdvak halverwege of op de 31e begint. Wat overblijft, zijn losse dagen. -/
theorem maandenEnDagen_telling : ([(1, 1), (2, 1), (3, 15), (7, 1), (8, 31), (10, 31), (12, 1)].all fun (m, d) => (List.range 7).all fun k => let van := (⟨2026, m, d⟩ : Datum).nr; maandenEnDagen van (maandenVanaf van k) == (k, 0)) = true ∧
    maandenEnDagen (Datum.nr ⟨2026, 2, 1⟩) (Datum.nr ⟨2026, 7, 30⟩) = (5, 30) ∧ maandenEnDagen (Datum.nr ⟨2026, 1, 1⟩) (Datum.nr ⟨2026, 1, 10⟩) = (0, 10) ∧ maandenEnDagen 10 9 = (0, 0) := by decide +kernel

/-- **Precies zes maanden ertussen is nog een opvolging, een dag meer niet.** Eindigt het werk op 31 maart, dan kan het tot en met 1 oktober weer beginnen. Eindigt het op 31 augustus, dan tot en met 1 maart. -/
theorem binnenZesMaanden_grens : let b (e n : Datum) := binnenZesMaanden e.nr n.nr
    b ⟨2026, 3, 31⟩ ⟨2026, 10, 1⟩ = true ∧ b ⟨2026, 3, 31⟩ ⟨2026, 10, 2⟩ = false ∧ b ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = true ∧ b ⟨2026, 8, 31⟩ ⟨2027, 3, 2⟩ = false ∧ b ⟨2026, 3, 31⟩ ⟨2026, 4, 1⟩ = true ∧ b ⟨2026, 3, 31⟩ ⟨2026, 3, 31⟩ = false := by decide +kernel

/-- **Een andere werkgever telt alleen mee als hij de opvolger is**, en één te lange onderbreking breekt de keten, ook voor alles wat ervoor lag. Een overeenkomst die nog loopt, is geen voorganger. -/
theorem Dienstverband.voorgangers_keten : let d (v t : Nat) (w : Nat) (o : List Nat) : Dienstverband := { van := v, totEnMet := some t, werkgever := w, opvolgerVan := o }
    let a := d 1 100 1 []; let b := d 110 200 1 []
    (d 210 300 1 []).voorgangers [b, a] = [b, a] ∧ (d 210 300 2 []).voorgangers [b, a] = [] ∧ (d 210 300 2 [1]).voorgangers [b, a] = [b, a] ∧ (d 500 600 1 []).voorgangers [b, a] = [] ∧
    (d 510 600 1 []).voorgangers [d 410 500 1 [], a] = [d 410 500 1 []] ∧ (d 210 300 1 []).voorgangers [{ van := 1 }] = [] := by decide +kernel

/-- **Een baantje ergens anders ertussen maakt niets uit.** Wie na een contract even bij een ander werkt en binnen zes maanden terugkomt, begint niet opnieuw. De zes maanden lopen vanaf het einde van het eerste contract, niet van het baantje. -/
theorem Dienstverband.voorgangers_tussenbaan : let d (v t : Nat) (w : Nat) : Dienstverband := { van := v, totEnMet := some t, werkgever := w }
    (d 210 300 1).voorgangers [d 110 200 2, d 1 100 1] = [d 1 100 1] ∧ (d 310 400 1).voorgangers [d 110 300 2, d 1 100 1] = [] := by decide +kernel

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
  /-- De arbeidsovereenkomst waarin het beding staat. Geen uitzendovereenkomst: daarvoor is `Loonuitsluitingsweg.uitzendkracht`. -/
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

/-- Art. 7:628 lid 6: hoe lang, in hele maanden en losse dagen, het loon al geldig was uitgesloten in de overeenkomsten die aan deze voorafgaan. Een mondelinge uitsluiting, of een die alleen in een cao stond, was nietig en telt niet. Was een uitsluiting langer dan mocht, dan zijn de maanden hoe dan ook op. -/
@[artikel "7:628" 6, artikel "7:628" 10]
def Loonuitsluiting.alGebruikt (u : Loonuitsluiting) : Nat × Nat :=
  if u.ligtStil 6 then (0, 0) else
    let stukken := ((u.contract.voorgangers u.eerdere).filter fun e => art7_628_lid5_dwang.beding e.uitsluitingIn true == .geldig).filterMap fun e => e.uitgeslotenTotEnMet.map fun x => maandenEnDagen e.van (min x (e.totEnMet.getD x))
    ((stukken.map (·.1)).sum, (stukken.map (·.2)).sum)

/-- Art. 7:628 lid 5, 6 en 7: de laatste dag waarop het loon in deze overeenkomst kan zijn uitgesloten (lezing 2). -/
@[artikel "7:628" 5, artikel "7:628" 6, artikel "7:628" 7]
def Loonuitsluiting.grens (u : Loonuitsluiting) : Dag := eindeNaGebruik u.contract.van u.maanden u.alGebruikt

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

/-- **Een nieuw contract geeft geen nieuwe zes maanden.** Was het loon eerst al drie maanden uitgesloten (januari tot en met maart), dan blijven er in een contract vanaf 1 mei nog drie over, tot en met 31 juli. Liep er zonder uitsluiting een contract, of meer dan zes maanden geen, dan
begint de telling opnieuw. Bij een andere werkgever telt het eerdere alleen als hij de opvolger is. Waren er tien losse dagen gebruikt, dan eindigt het tien dagen eerder. -/
theorem art7_628_lid6_samen : let eerst (x : Option Datum) : Dienstverband := { van := Datum.nr ⟨2026, 1, 1⟩, totEnMet := some (Datum.nr ⟨2026, 3, 31⟩), uitgeslotenTotEnMet := x.map Datum.nr }
    let grens (x : Option Datum) (van : Datum) (w : Nat) (o : List Nat) := Kalender.datumVan (Loonuitsluiting.grens { contract := { van := van.nr, werkgever := w, opvolgerVan := o }, eerdere := [eerst x] })
    grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 7, 31⟩ ∧ grens (some ⟨2026, 6, 30⟩) ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 7, 31⟩ ∧ grens none ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 10, 31⟩ ∧ grens (some ⟨2026, 3, 31⟩) ⟨2026, 10, 2⟩ 1 [] = ⟨2027, 4, 1⟩ ∧
    grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 2 [] = ⟨2026, 10, 31⟩ ∧ grens (some ⟨2026, 3, 31⟩) ⟨2026, 5, 1⟩ 2 [1] = ⟨2026, 7, 31⟩ ∧ grens (some ⟨2026, 1, 10⟩) ⟨2026, 5, 1⟩ 1 [] = ⟨2026, 10, 21⟩ := by decide +kernel

/-- **Zijn de maanden op, dan is er vanaf de eerste dag recht op loon**, wanneer de nieuwe overeenkomst ook begint. -/
theorem art7_628_lid6_nooitMeer (u : Loonuitsluiting) (op : Dag) (h : u.maanden ≤ u.alGebruikt.1) (hv : 0 < u.contract.van) : u.werkt op = false := by
  by_cases hop : u.contract.van ≤ op
  · have hk : u.grens ≤ u.contract.van - 1 := by simp [Loonuitsluiting.grens, eindeNaGebruik, h]
    have hg : ¬ op ≤ u.grens := Nat.not_le.mpr (Nat.lt_of_le_of_lt hk (Nat.lt_of_lt_of_le (Nat.sub_lt hv Nat.one_pos) hop))
    have hb : art7_628_lid10_dwang.beding u.bron true = .nietig := by cases u.bron <;> rfl
    simp [Loonuitsluiting.werkt, Loonuitsluiting.geldigheid, hg, hb]
  · simp [Loonuitsluiting.werkt, hop]

/-- **Februari tot en met juli is zes maanden**, al zijn het maar 181 dagen: een contract vanaf 1 september geeft meteen loon. Ook twee stukken van drie maanden maken het vol. Een mondelinge uitsluiting was nietig, heeft niets gekost en telt dus niet mee. -/
theorem art7_628_lid6_korteMaanden : let stuk (a b : Datum) (bron : Afspraakbron) : Dienstverband := { van := a.nr, totEnMet := some b.nr, uitgeslotenTotEnMet := some b.nr, uitsluitingIn := bron }
    let w (l : List Dienstverband) := ({ contract := { van := Datum.nr ⟨2026, 9, 1⟩ }, eerdere := l } : Loonuitsluiting).werkt (Datum.nr ⟨2026, 9, 1⟩)
    w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩ .schriftelijk] = false ∧ w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 15⟩ .schriftelijk] = true ∧ w [stuk ⟨2026, 5, 1⟩ ⟨2026, 7, 31⟩ .schriftelijk, stuk ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩ .schriftelijk] = false ∧
    w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩ .mondeling] = true ∧ w [stuk ⟨2026, 2, 1⟩ ⟨2026, 7, 31⟩ .cao] = true := by decide +kernel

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
    (u ⟨true, [5]⟩).geldigheid mei = .nietig ∧ (u ⟨false, [5]⟩).geldigheid mei = .geldig ∧ (u ⟨true, [7]⟩).maanden = 6 ∧ (u ⟨true, [7]⟩).geldigheid mei = .geldig ∧ (u ⟨true, [6]⟩).alGebruikt = (0, 0) ∧ (u ⟨true, [7]⟩).alGebruikt = (3, 0) ∧
    (Sectorregeling.mk true [1, 2, 4, 10]).sluitUit 2 = false := by decide +kernel

/-- De weg waarlangs het loon zonder arbeid is uitgesloten. Zij gaan niet samen: bij een uitzendovereenkomst is "Artikel 628, leden 5, 6 en 7, … niet van toepassing" (art. 7:691 lid 7). -/
@[artikel "7:628" 5, artikel "7:691" 7]
inductive Loonuitsluitingsweg where
  /-- Art. 7:628 lid 5 tot en met 7. -/
  | gewoon (u : Loonuitsluiting)
  /-- Art. 7:691 lid 7. `totEnMet`: de laatste dag waarop het loon volgens dat lid is uitgesloten. Hoe die wordt geteld, hoort bij art. 7:691. -/
  | uitzendkracht (totEnMet : Dag)
  deriving DecidableEq, Repr

/-- Is het loon op dag `op` langs deze weg uitgesloten? -/
@[artikel "7:628" 5, artikel "7:628a" 9, artikel "7:691" 7]
def Loonuitsluitingsweg.werkt (op : Dag) : Loonuitsluitingsweg → Bool
  | .gewoon u => u.werkt op
  | .uitzendkracht tot => decide (op ≤ tot)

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
  uitsluiting : Option Loonuitsluitingsweg := none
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

/-- **Een oproepkracht zonder oproep krijgt de eerste zes maanden niets en daarna zijn loon.** Bij een uitzendkracht telt niet die grens, maar die van art. 7:691 lid 7. -/
theorem art7_628_lid5_gevolg : let n (d : Datum) : NietGewerkt := { op := d.nr, basis := .naarTijdruimte 20000, uitsluiting := some (.gewoon { contract := { van := Datum.nr ⟨2026, 1, 1⟩ } }) }
    (n ⟨2026, 6, 30⟩).loon = 0 ∧ (n ⟨2026, 7, 1⟩).loon = 20000 ∧ { n ⟨2026, 7, 1⟩ with uitsluiting := some (.uitzendkracht (Datum.nr ⟨2026, 7, 1⟩)) }.loon = 0 ∧ { n ⟨2026, 7, 2⟩ with uitsluiting := some (.uitzendkracht (Datum.nr ⟨2026, 7, 1⟩)) }.loon = 20000 := by decide +kernel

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
