import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Cooperatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vereniging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opzegverboden

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: instemmen met het einde en daarop terugkomen (art. 7:670a lid 2 onder a en lid 5 tot en met 8, 7:670b en 7:671)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De werkgever kan alleen opzeggen met schriftelijke instemming, of in een van de gevallen van art. 7:671 lid 1 onder a tot en met h (`Werkgeversopzegging.wegen`). Partijen kunnen de arbeidsovereenkomst ook samen beëindigen (art. 7:670b). In beide gevallen heeft de werknemer bedenktijd. Wat de werknemer kan doen als
de werkgever zich hier niet aan houdt, staat in art. 7:681 en 7:682.

**Lezingen.**
1. *Binnen veertien dagen (7:670a lid 5, 7:670b lid 2 en 7:671 lid 2).* De termijn begint op de dag na de dagtekening of de totstandkoming. De Algemene termijnenwet geldt: eindigt hij op een zaterdag, zondag of feestdag, dan loopt hij door tot de volgende werkdag.
   Ook op de dag zelf, na het tekenen, kan de werknemer terugkomen: het recht is er zodra de overeenkomst of de instemming er is. Een brief die de werkgever al eerder bereikte, werkt niet, want er was nog niets om te ontbinden of te herroepen. Andere lezing: het recht begint pas de dag erna.
   Stemt hij later in dan de dagtekening zegt, dan loopt de termijn toch vanaf de dagtekening en kan hij al voorbij zijn voordat de instemming er is; herroepen kan dan niet meer. Andere lezing: dan loopt de termijn vanaf de dag waarop hij instemde.
2. *De verklaring moet de werkgever binnen de termijn bereiken* (art. 3:37 lid 3). Andere lezing: op tijd versturen is genoeg.
3. *Uiterlijk twee werkdagen na de instemming (7:671 lid 3).* Werkdagen zijn maandag tot en met vrijdag zonder feestdagen. Wijst de werkgever de werknemer al eerder op zijn recht, bijvoorbeeld in het formulier zelf, dan is dat op tijd.
4. *Binnen zes maanden opnieuw (7:670b lid 4 en 7:671 lid 5).* Tot en met de dag zes maanden na de eerdere herroeping of ontbinding, en ook op dezelfde dag. De Algemene termijnenwet verlengt dit niet: de termijn is langer dan drie maanden.
5. *Eén instemming.* De schriftelijke instemming van art. 7:670a lid 2 onder a en die van art. 7:671 lid 1 zijn dezelfde verklaring. Wie haar herroept, herroept haar voor beide. Andere lezing: het zijn twee verklaringen, en een herroeping op grond van art. 7:670a lid 5 telt niet mee voor art. 7:670b lid 4.
6. *De opzegging geacht niet te hebben plaatsgevonden (7:671 lid 4 en 7:670a lid 6).* Dat gebeurt alleen als de instemming nodig was: omdat er geen geval van lid 1 onder a tot en met h was, of omdat zonder instemming een opzegverbod gold.
7. *De bestuurder.* Art. 7:670a lid 7 en 7:670b lid 5 nemen hem het recht van bedenken af. Art. 7:671 doet dat niet, maar voor hem was de instemming niet vereist (lid 1 onder e), zodat herroepen niets uitricht.
8. *Een mondelinge beëindiging (7:670b lid 1)* is nietig (art. 3:39).
9. *Bedingen (7:670a lid 8, 7:670b lid 6 en 7:671 lid 6).* Nietig is wat het recht uitsluit of beperkt; een langere bedenktijd mag.

**Invoer.** Of toestemming is verleend als bedoeld in art. 7:671a; dat artikel rekent verder met dit bestand. Of handelen onverenigbaar is met de grondslag van een school. De laatste dag van de proeftijd (art. 7:652). De Wet voortgezet onderwijs 2020 en de Wet op de expertisecentra staan niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De bestuurder van een rechtspersoon (art. 7:671 lid 1 onder e) -/

/-- Of de werknemer bestuurder is, en waarvan. -/
@[artikel "7:670a" 7, artikel "7:670b" 5, artikel "7:671" 1]
inductive Bestuurdersfunctie where
  | geen
  | vanRechtspersoon (vorm : Rechtsvorm)
  /-- Een rechtspersoon waarvoor Boek 2 herstel niet uitsluit, zoals een kerkgenootschap of een publiekrechtelijk lichaam. -/
  | vanAndereRechtspersoon
  /-- "een vergelijkbare buitenlandse rechtspersoon" -/
  | vergelijkbaarBuitenlands
  deriving DecidableEq, Repr

/-- Art. 7:670a lid 7, 7:670b lid 5 en 7:671 lid 1 onder e: is "herstel van de arbeidsovereenkomst op grond van Boek 2 … niet mogelijk", of is het een vergelijkbare buitenlandse rechtspersoon? Zie art. 2:37 lid 6, 2:53a lid 1, 2:134 lid 3, 2:244 lid 3 en 2:298a lid 1. -/
@[artikel "7:670a" 7, artikel "7:670b" 5, artikel "7:671" 1]
def Bestuurdersfunctie.herstelUitgesloten : Bestuurdersfunctie → Bool
  | .geen | .vanAndereRechtspersoon => false
  | .vergelijkbaarBuitenlands => true
  | .vanRechtspersoon vorm => match vorm with
    | .naamlozeVennootschap | .beslotenVennootschap | .stichting => !herstelArbeidsovereenkomstMogelijk true
    | v => Verenigingsbepaling.andere.geldt false v && !(art2_37_ontslagEnFuncties .algemeneVergadering .algemeneVergadering false).2.1

/-- **De directeur van een bv, een stichting of een vereniging heeft minder ontslagbescherming**, want de rechter kan zijn arbeidsovereenkomst niet herstellen. Wie een kerkgenootschap of een vennootschap onder firma bestuurt, heeft de gewone bescherming. -/
theorem Bestuurdersfunctie.welke : [Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij, .naamlozeVennootschap, .beslotenVennootschap, .stichting, .personenvennootschap, .natuurlijkPersoon].map (fun v => (Bestuurdersfunctie.vanRechtspersoon v).herstelUitgesloten) =
    [true, true, true, true, true, true, false, false] ∧ [Bestuurdersfunctie.geen, .vanAndereRechtspersoon, .vergelijkbaarBuitenlands].map (·.herstelUitgesloten) = [false, false, true] := by decide

/-! ## De bedenktijd -/

/-- Een verklaring waarmee de werknemer terugkomt op zijn instemming of op de beëindigingsovereenkomst. Een reden hoeft hij niet te geven. -/
@[artikel "7:670a" 5, artikel "7:670b" 2, artikel "7:671" 2]
structure Bedenkverklaring where
  schriftelijk : Bool := true
  /-- "aan de werkgever gericht" -/
  aanWerkgever : Bool := true
  /-- Wanneer zij de werkgever bereikte (art. 3:37 lid 3). -/
  bezorging : Bezorging
  deriving DecidableEq, Repr

/-- De dag waarop de verklaring werkt; `none`: zij werkt niet. -/
@[artikel "7:670a" 5, artikel "7:670b" 2, artikel "7:671" 2, artikel "3:37" 3]
def Bedenkverklaring.werktOp (b : Bedenkverklaring) : Option Dag := if b.schriftelijk && b.aanWerkgever then b.bezorging.werktOp else none

/-- De laatste dag van de bedenktijd die op de dag na `vanaf` begint: veertien dagen, of drie weken als de werkgever niet op het recht wees. -/
@[artikel "7:670a" 5, artikel "7:670b" 2, artikel "7:670b" 3, artikel "7:671" 2, artikel "7:671" 3]
def einddagBedenktijd (vanaf : Dag) (gewezen : Bool) : Dag := (AlgemeneTermijnenwet.einddag vanaf (if gewezen then .dagen 14 else .weken 3)).getD vanaf

/-- Art. 7:670b lid 4 en 7:671 lid 5: kwam de werknemer hoogstens zes maanden eerder al terug op een instemming of een beëindigingsovereenkomst? `eerder`: de dagen waarop hij dat deed. -/
@[artikel "7:670a" 6, artikel "7:670b" 4, artikel "7:671" 5]
def eerderBedacht (eerder : List Dag) (op : Dag) : Bool := eerder.any fun d => decide (d ≤ op) && decide (op ≤ termijnEindeMaanden d 6)

/-- **Een verklaring per brief telt vanaf de dag dat zij aankomt.** Mondeling of aan een ander gericht werkt zij niet. -/
theorem Bedenkverklaring.vorm (d : Dag) : let b : Bedenkverklaring := { bezorging := { bereikt := some d, zouBereikt := d } }
    b.werktOp = some d ∧ { b with schriftelijk := false }.werktOp = none ∧ { b with aanWerkgever := false }.werktOp = none ∧ ({ bezorging := { bereikt := none, zouBereikt := d } } : Bedenkverklaring).werktOp = none := ⟨rfl, rfl, rfl, rfl⟩

/-- **Wie op zaterdag tekent, heeft bedenktijd tot en met maandag ruim twee weken later.** Van dinsdag 1 september 2026 loopt zij tot en met 15 september, en zonder uitleg van de werkgever tot en met 22 september. -/
theorem einddagBedenktijd_dagen : let e (d : Datum) (g : Bool) := Kalender.datumVan (einddagBedenktijd d.nr g)
    e ⟨2026, 9, 1⟩ true = ⟨2026, 9, 15⟩ ∧ e ⟨2026, 9, 1⟩ false = ⟨2026, 9, 22⟩ ∧ e ⟨2026, 9, 5⟩ true = ⟨2026, 9, 21⟩ ∧ e ⟨2026, 9, 5⟩ false = ⟨2026, 9, 28⟩ := by decide +kernel

/-! ## Samen beëindigen (art. 7:670b) -/

/-- "Een overeenkomst waarmee een arbeidsovereenkomst wordt beëindigd". -/
@[artikel "7:670b" 1, artikel "7:670b" 2, artikel "7:670b" 3, artikel "7:670b" 4, artikel "7:670b" 5]
structure Beeindigingsovereenkomst where
  schriftelijk : Bool := true
  /-- "de datum waarop de overeenkomst tot stand is gekomen" -/
  gesloten : Dag
  /-- Lid 3: het recht om te ontbinden staat in de overeenkomst. -/
  rechtVermeld : Bool := true
  /-- Lid 4: de dagen van een eerdere ontbinding (lid 2) of herroeping (art. 7:671 lid 2). -/
  eerder : List Dag := []
  bestuurder : Bestuurdersfunctie := .geen
  /-- De verklaring waarmee de werknemer haar ontbindt. -/
  ontbinding : Option Bedenkverklaring := none
  deriving DecidableEq, Repr

/-- Art. 7:670b lid 1: zij is "slechts geldig indien deze schriftelijk is aangegaan". -/
@[artikel "7:670b" 1]
def Beeindigingsovereenkomst.geldigheid (b : Beeindigingsovereenkomst) : Geldigheid := if b.schriftelijk then .geldig else (Gebrek.vorm none).gevolg .meerzijdig

/-- Art. 7:670b lid 2 tot en met 5: tot en met welke dag kan de werknemer haar ontbinden? `none`: hij heeft dat recht niet. -/
@[artikel "7:670b" 2, artikel "7:670b" 3, artikel "7:670b" 4, artikel "7:670b" 5]
def Beeindigingsovereenkomst.ontbindbaarTot (b : Beeindigingsovereenkomst) : Option Dag :=
  if !b.schriftelijk || b.bestuurder.herstelUitgesloten || eerderBedacht b.eerder b.gesloten then none else some (einddagBedenktijd b.gesloten b.rechtVermeld)

/-- Art. 7:670b lid 2: heeft de werknemer haar op tijd ontbonden: niet voordat zij tot stand kwam en niet na de bedenktijd? -/
@[artikel "7:670b" 2]
def Beeindigingsovereenkomst.ontbonden (b : Beeindigingsovereenkomst) : Bool := (b.ontbinding.bind (·.werktOp)).any fun d => decide (b.gesloten ≤ d) && b.ontbindbaarTot.any (d ≤ ·)

/-- Art. 7:670b: beëindigt zij de arbeidsovereenkomst? -/
@[artikel "7:670b" 1, artikel "7:670b" 2]
def Beeindigingsovereenkomst.beeindigt (b : Beeindigingsovereenkomst) : Bool := b.geldigheid == .geldig && !b.ontbonden

/-- Een brief die de werkgever op dag `d` bereikt. -/
def voorbeeldBedenkbrief (d : Datum) : Option Bedenkverklaring := some { bezorging := { bereikt := some d.nr, zouBereikt := d.nr } }

/-- **Wie een vaststellingsovereenkomst tekent, kan er veertien dagen op terugkomen, of drie weken als dat er niet in staat.** Een mondelinge afspraak om uit elkaar te gaan is nietig. -/
theorem art7_670b_bedenktijd : let b (brief : Datum) (vermeld : Bool) : Beeindigingsovereenkomst := { gesloten := Datum.nr ⟨2026, 9, 1⟩, rechtVermeld := vermeld, ontbinding := voorbeeldBedenkbrief brief }
    (b ⟨2026, 9, 15⟩ true).beeindigt = false ∧ (b ⟨2026, 9, 16⟩ true).beeindigt = true ∧ (b ⟨2026, 9, 22⟩ false).beeindigt = false ∧ (b ⟨2026, 9, 23⟩ false).beeindigt = true ∧
    { b ⟨2026, 9, 2⟩ true with ontbinding := none }.beeindigt = true ∧ { b ⟨2026, 9, 2⟩ true with ontbinding := none, schriftelijk := false }.geldigheid = .nietig ∧ { b ⟨2026, 9, 2⟩ true with ontbinding := none, schriftelijk := false }.beeindigt = false ∧
    { b ⟨2026, 9, 2⟩ true with schriftelijk := false }.ontbindbaarTot = none := by decide +kernel

/-- **Bedenken kan één keer per half jaar, en een statutair bestuurder kan het nooit.** Na een ontbinding op 31 augustus 2026 is een nieuwe overeenkomst tot en met 28 februari 2027 meteen definitief; vanaf 1 maart is er weer bedenktijd. -/
theorem art7_670b_lid4_lid5 : let b (gesloten : Datum) : Beeindigingsovereenkomst := { gesloten := gesloten.nr, eerder := [Datum.nr ⟨2026, 8, 31⟩] }
    (b ⟨2026, 8, 31⟩).ontbindbaarTot = none ∧ (b ⟨2027, 2, 28⟩).ontbindbaarTot = none ∧ (b ⟨2027, 3, 1⟩).ontbindbaarTot = some (Datum.nr ⟨2027, 3, 15⟩) ∧ (b ⟨2026, 8, 30⟩).ontbindbaarTot.isSome = true ∧
    { b ⟨2027, 3, 1⟩ with bestuurder := .vanRechtspersoon .beslotenVennootschap }.ontbindbaarTot = none ∧
    { b ⟨2027, 2, 28⟩ with ontbinding := voorbeeldBedenkbrief ⟨2027, 3, 1⟩ }.beeindigt = true ∧ { b ⟨2027, 3, 1⟩ with ontbinding := voorbeeldBedenkbrief ⟨2027, 3, 1⟩ }.beeindigt = false ∧ { b ⟨2027, 3, 1⟩ with bestuurder := .vanAndereRechtspersoon }.ontbindbaarTot.isSome = true := by decide +kernel

/-- **Een brief van voor de handtekening ontbindt niets**, een brief van dezelfde dag wel. -/
theorem art7_670b_lid2_nietVooraf : let b (brief : Datum) : Beeindigingsovereenkomst := { gesloten := Datum.nr ⟨2026, 9, 1⟩, ontbinding := voorbeeldBedenkbrief brief }
    (b ⟨2026, 8, 31⟩).ontbonden = false ∧ (b ⟨2026, 9, 1⟩).ontbonden = true := by decide +kernel

/-! ## Instemmen met een opzegging (art. 7:671 lid 2 tot en met 5 en 7:670a lid 5 tot en met 7) -/

/-- De instemming van de werknemer met de opzegging. -/
@[artikel "7:671" 1, artikel "7:671" 2, artikel "7:671" 3, artikel "7:671" 5, artikel "7:670a" 2, artikel "7:670a" 5]
structure Opzeginstemming where
  schriftelijk : Bool := true
  /-- De dag van "de dagtekening ervan". -/
  dagtekening : Dag
  /-- De dag waarop hij instemde. -/
  gegevenOp : Dag := dagtekening
  /-- Lid 3: de dag waarop de werkgever hem schriftelijk op het recht wees; `none`: dat deed hij niet. -/
  gewezenOp : Option Dag := none
  /-- Lid 5: de dagen van een eerdere herroeping, of ontbinding op grond van art. 7:670b lid 2. -/
  eerder : List Dag := []
  /-- De verklaring waarmee hij de instemming herroept. -/
  herroeping : Option Bedenkverklaring := none
  deriving DecidableEq, Repr

/-- Art. 7:671 lid 3: wees de werkgever hem "uiterlijk twee werkdagen na de instemming" op het recht? Dan ligt er hoogstens één werkdag tussen. -/
@[artikel "7:671" 3, artikel "7:670a" 6]
def Opzeginstemming.tijdigGewezen (i : Opzeginstemming) : Bool := i.gewezenOp.any fun d => decide (AlgemeneTermijnenwet.werkdagenTussen i.gegevenOp d ≤ 1)

/-- Art. 7:671 lid 2, 3 en 5: tot en met welke dag kan hij de instemming herroepen? `none`: hij heeft dat recht niet. -/
@[artikel "7:671" 2, artikel "7:671" 3, artikel "7:671" 5, artikel "7:670a" 5, artikel "7:670a" 6]
def Opzeginstemming.herroepbaarTot (i : Opzeginstemming) : Option Dag := if !i.schriftelijk || eerderBedacht i.eerder i.gegevenOp then none else some (einddagBedenktijd i.dagtekening i.tijdigGewezen)

/-- Art. 7:671 lid 2: heeft hij de instemming op tijd herroepen: niet voordat hij haar gaf en niet na de bedenktijd? -/
@[artikel "7:671" 2, artikel "7:670a" 5]
def Opzeginstemming.herroepen (i : Opzeginstemming) : Bool := (i.herroeping.bind (·.werktOp)).any fun d => decide (i.gegevenOp ≤ d) && i.herroepbaarTot.any (d ≤ ·)

/-- Art. 7:671 lid 1, aanhef, met lid 2: is er een schriftelijke instemming die niet is herroepen? -/
@[artikel "7:671" 1, artikel "7:671" 2]
def Opzeginstemming.geldt (i : Opzeginstemming) : Bool := i.schriftelijk && !i.herroepen

/-- Art. 7:670a lid 2 onder a met lid 5 en 7: haalt de instemming de opzegverboden weg? De bestuurder van lid 7 kan haar hiervoor niet herroepen. -/
@[artikel "7:670a" 2, artikel "7:670a" 5, artikel "7:670a" 7]
def Opzeginstemming.geldtVoor670a (i : Opzeginstemming) (b : Bestuurdersfunctie) : Bool := i.schriftelijk && (b.herstelUitgesloten || !i.herroepen)

/-- **Wijst de werkgever de werknemer niet binnen twee werkdagen op zijn recht, dan duurt de bedenktijd drie weken.** Wie op vrijdag 4 september 2026 instemt, moet dat uiterlijk dinsdag 8 september horen. Wat al in het formulier stond, is op tijd. -/
theorem art7_671_lid2_lid3 : let i (gewezen : Option Datum) (brief : Datum) : Opzeginstemming := { dagtekening := Datum.nr ⟨2026, 9, 4⟩, gewezenOp := gewezen.map (·.nr), herroeping := voorbeeldBedenkbrief brief }
    (i (some ⟨2026, 9, 8⟩) ⟨2026, 9, 18⟩).geldt = false ∧ (i (some ⟨2026, 9, 8⟩) ⟨2026, 9, 19⟩).geldt = true ∧ (i (some ⟨2026, 9, 9⟩) ⟨2026, 9, 25⟩).geldt = false ∧ (i (some ⟨2026, 9, 9⟩) ⟨2026, 9, 26⟩).geldt = true ∧
    (i none ⟨2026, 9, 25⟩).geldt = false ∧ (i none ⟨2026, 9, 26⟩).geldt = true ∧ (i (some ⟨2026, 9, 4⟩) ⟨2026, 9, 19⟩).geldt = true ∧ { i none ⟨2026, 9, 25⟩ with herroeping := none }.geldt = true ∧
    { i none ⟨2026, 9, 25⟩ with herroeping := none, schriftelijk := false }.geldt = false ∧ { i none ⟨2026, 9, 25⟩ with schriftelijk := false }.herroepbaarTot = none := by decide +kernel

/-- **De veertien dagen lopen vanaf de datum op het papier, de twee werkdagen en de zes maanden vanaf de instemming zelf.** Staat er 1 september op en stemde hij pas op 10 september in, dan heeft hij nog tot en met 15 september. -/
theorem art7_671_dagtekening : let i : Opzeginstemming := { dagtekening := Datum.nr ⟨2026, 9, 1⟩, gegevenOp := Datum.nr ⟨2026, 9, 10⟩, gewezenOp := some (Datum.nr ⟨2026, 9, 14⟩) }
    i.herroepbaarTot = some (Datum.nr ⟨2026, 9, 15⟩) ∧ { i with gewezenOp := some (Datum.nr ⟨2026, 9, 15⟩) }.herroepbaarTot = some (Datum.nr ⟨2026, 9, 22⟩) ∧
    { i with eerder := [Datum.nr ⟨2026, 3, 10⟩] }.herroepbaarTot = none ∧ { i with eerder := [Datum.nr ⟨2026, 3, 9⟩] }.herroepbaarTot = some (Datum.nr ⟨2026, 9, 15⟩) := by decide +kernel

/-- **Wat er nog niet is, kan niet worden herroepen.** Staat er 1 september op en stemde hij op 10 september in, dan werkt een brief van 9 september niet, ook al ligt die na de dagtekening. Een brief van de dag zelf werkt wel. -/
theorem art7_671_lid2_nietVooraf : let i (brief : Datum) : Opzeginstemming := { dagtekening := Datum.nr ⟨2026, 9, 1⟩, gegevenOp := Datum.nr ⟨2026, 9, 10⟩, herroeping := voorbeeldBedenkbrief brief }
    (i ⟨2026, 9, 9⟩).herroepen = false ∧ (i ⟨2026, 9, 10⟩).herroepen = true ∧ (i ⟨2026, 9, 9⟩).geldtVoor670a .geen = true ∧ (i ⟨2026, 9, 10⟩).geldtVoor670a .geen = false := by decide +kernel

/-- **Wie een oud formulier tekent, kan zijn bedenktijd al kwijt zijn.** Staat er 1 september op en stemt hij op 16 september in, dan helpt geen enkele brief meer. Wees de werkgever hem niet op tijd op zijn recht, dan is er nog tijd tot en met 22 september. -/
theorem art7_671_lid2_oudFormulier (b : Option Bedenkverklaring) : let i : Opzeginstemming := { dagtekening := Datum.nr ⟨2026, 9, 1⟩, gegevenOp := Datum.nr ⟨2026, 9, 16⟩, gewezenOp := some (Datum.nr ⟨2026, 9, 16⟩), herroeping := b }
    i.herroepen = false ∧ { i with gewezenOp := none, herroeping := voorbeeldBedenkbrief ⟨2026, 9, 22⟩ }.herroepen = true := by
  have laat : (⟨true, Datum.nr ⟨2026, 9, 1⟩, Datum.nr ⟨2026, 9, 16⟩, none, [], voorbeeldBedenkbrief ⟨2026, 9, 22⟩⟩ : Opzeginstemming).herroepen = true := by decide +kernel
  refine ⟨?_, laat⟩
  have h : (⟨true, Datum.nr ⟨2026, 9, 1⟩, Datum.nr ⟨2026, 9, 16⟩, some (Datum.nr ⟨2026, 9, 16⟩), [], none⟩ : Opzeginstemming).herroepbaarTot = some (Datum.nr ⟨2026, 9, 15⟩) := by decide +kernel
  have h' : (⟨true, Datum.nr ⟨2026, 9, 1⟩, Datum.nr ⟨2026, 9, 16⟩, some (Datum.nr ⟨2026, 9, 16⟩), [], b⟩ : Opzeginstemming).herroepbaarTot = some (Datum.nr ⟨2026, 9, 15⟩) := h
  have k : Datum.nr ⟨2026, 9, 15⟩ < Datum.nr ⟨2026, 9, 16⟩ := by decide +kernel
  simp only [Opzeginstemming.herroepen, h']
  cases b.bind (·.werktOp) with
  | none => rfl
  | some d =>
    simp only [Option.any_some, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    rcases Nat.lt_or_ge d (Datum.nr ⟨2026, 9, 16⟩) with l | l
    · exact .inl (Nat.not_le.2 l)
    · exact .inr (Nat.not_le.2 (Nat.lt_of_lt_of_le k l))

/-! ## Opzeggen zonder instemming (art. 7:671 lid 1 onder a tot en met h) -/

/-- De onderwijswetten die art. 7:671 lid 1 onder h noemt. -/
@[artikel "7:671" 1]
inductive Schoolwet where
  /-- Art. 1 Wet op het primair onderwijs. -/
  | primair
  /-- Art. 1.1 Wet voortgezet onderwijs 2020. -/
  | voortgezet
  /-- Art. 1 Wet op de expertisecentra. -/
  | expertisecentra
  /-- Art. 1.1.1 Wet educatie en beroepsonderwijs. -/
  | beroeps
  /-- Art. 1.1 Wet op het hoger onderwijs en wetenschappelijk onderzoek. -/
  | hoger
  deriving DecidableEq, Repr

vereist WetOpHetPrimairOnderwijs art "1" voor Schoolwet omdat "art. 7:671 lid 1 onder h: wat een bijzondere school is"
vereist WetEducatieEnBeroepsonderwijs art "1.1.1" voor Schoolwet omdat "art. 7:671 lid 1 onder h: wat een bijzondere instelling is"
vereist WetHogerOnderwijsEnWetenschappelijkOnderzoek art "1.1" voor Schoolwet omdat "art. 7:671 lid 1 onder h: wat een bijzondere instelling is"

/-- De onderwerpen waarover regels moeten zijn gesteld voor een ontslagcommissie (art. 7:671a lid 2 onder a tot en met d). -/
@[artikel "7:671a" 2, artikel "7:671" 1]
inductive Commissieregel where
  /-- a -/
  | hoorEnWederhoor
  /-- b: "de vertrouwelijke behandeling van overgelegde gegevens". -/
  | vertrouwelijkheid
  /-- c: "redelijke termijnen voor reacties van werkgever en werknemer". -/
  | reactietermijnen
  /-- d: "een redelijke beslistermijn". -/
  | beslistermijn
  deriving DecidableEq, Repr

/-- Art. 7:671a lid 2 onder a tot en met d: zijn over alle vier regels gesteld? -/
@[artikel "7:671a" 2, artikel "7:671" 1]
def Commissieregel.volledig (regels : List Commissieregel) : Bool := [Commissieregel.hoorEnWederhoor, .vertrouwelijkheid, .reactietermijnen, .beslistermijn].all regels.contains

/-- Een ontslag bij een school of instelling om haar grondslag (art. 7:671 lid 1 onder h). -/
@[artikel "7:671" 1]
structure Grondslagontslag where
  /-- De wet waaronder zij valt; `none`: geen van de genoemde. -/
  wet : Option Schoolwet
  /-- "een bijzondere school of instelling" -/
  bijzonder : Bool := true
  /-- De reden is "handelen of nalaten van de werknemer dat onverenigbaar is met de uit de godsdienstige of levensbeschouwelijke grondslag voortvloeiende identiteit" (oordeel). -/
  onverenigbaar : Bool := true
  /-- De commissie gaf toestemming. -/
  toestemming : Bool := true
  /-- Zij is "van de werkgever onafhankelijk en onpartijdig". -/
  onafhankelijk : Bool := true
  /-- De regels die voor haar gelden. -/
  regels : List Commissieregel := [.hoorEnWederhoor, .vertrouwelijkheid, .reactietermijnen, .beslistermijn]
  deriving DecidableEq, Repr

/-- Art. 7:671 lid 1 onder h: is aan alle voorwaarden voldaan? -/
@[artikel "7:671" 1]
def Grondslagontslag.voldoet (g : Grondslagontslag) : Bool := g.wet.isSome && g.bijzonder && g.onverenigbaar && g.toestemming && g.onafhankelijk && Commissieregel.volledig g.regels

/-- **Een bijzondere school kan een leraar om haar grondslag ontslaan, maar alleen na een onafhankelijke commissie met nette regels.** Een openbare school kan dit niet, en een zorginstelling met een grondslag ook niet. -/
theorem art7_671_lid1_h (w : Schoolwet) (r : Commissieregel) : let g : Grondslagontslag := { wet := some w }
    g.voldoet = true ∧ { g with wet := none }.voldoet = false ∧ { g with bijzonder := false }.voldoet = false ∧ { g with onverenigbaar := false }.voldoet = false ∧ { g with toestemming := false }.voldoet = false ∧
    { g with onafhankelijk := false }.voldoet = false ∧ { g with regels := g.regels.filter (· != r) }.voldoet = false := by cases w <;> cases r <;> decide

/-- Een opzegging door de werkgever, met alles wat art. 7:670a en 7:671 willen weten. -/
@[artikel "7:671" 1]
structure Werkgeversopzegging where
  /-- De dag, de grond, de proeftijd, de dringende reden en de leeftijd. Het veld `instemming` daarvan wordt hier uit `instemming` afgeleid. -/
  geval : Opzeggeval
  instemming : Option Opzeginstemming := none
  /-- a: "voor de opzegging toestemming is verleend als bedoeld in artikel 671a". -/
  toestemming671a : Bool := false
  /-- d -/
  huis : Option Huishoudwerk := none
  /-- e -/
  bestuurder : Bestuurdersfunctie := .geen
  /-- f: hij "een geestelijk ambt bekleedt". -/
  geestelijkAmbt : Bool := false
  /-- h -/
  school : Option Grondslagontslag := none
  deriving DecidableEq, Repr

/-- Art. 7:671 lid 1 onder a tot en met h: doet dit geval zich voor? -/
@[artikel "7:671" 1]
def Werkgeversopzegging.viaWeg (w : Werkgeversopzegging) : OpzegrouteZonderInstemming → Bool
  | .toestemming => w.toestemming671a
  | .proeftijd => tijdensProeftijd w.geval.proeftijdTot w.geval.op
  | .dringendeReden => w.geval.staandeVoet.any (·.terecht)
  | .huishouden => w.huis.any (·.valtOnderUitzondering)
  | .bestuurder => w.bestuurder.herstelUitgesloten
  | .geestelijkAmbt => w.geestelijkAmbt
  | .leeftijd => w.geval.leeftijd.any (·.opzegbaar w.geval.op)
  | .grondslag => w.school.any (·.voldoet)

/-- Art. 7:671 lid 1: de gevallen waarin de werkgever geen instemming nodig heeft. -/
@[artikel "7:671" 1]
def Werkgeversopzegging.wegen (w : Werkgeversopzegging) : List OpzegrouteZonderInstemming :=
  [OpzegrouteZonderInstemming.toestemming, .proeftijd, .dringendeReden, .huishouden, .bestuurder, .geestelijkAmbt, .leeftijd, .grondslag].filter w.viaWeg

/-- Art. 7:670 en 7:670a: de opzegverboden die overblijven, met de instemming zoals die er nog is. -/
@[artikel "7:670a" 2, artikel "7:670a" 5, artikel "7:670a" 7]
def Werkgeversopzegging.verboden (w : Werkgeversopzegging) (f : Opzegfeiten) : List Opzegverbod := Opzeggeval.resterend { w.geval with instemming := w.instemming.any (·.geldtVoor670a w.bestuurder) } f

/-- Art. 7:671 lid 4 met 7:670a lid 6: was de instemming vereist? Volgens art. 7:671 als er geen andere weg was; volgens art. 7:670a als er zonder haar een verbod gold dat zij opzijzet. Voor de bestuurder geldt art. 7:670a lid 6 niet. -/
@[artikel "7:671" 4, artikel "7:670a" 6, artikel "7:670a" 7]
def Werkgeversopzegging.instemmingVereist (w : Werkgeversopzegging) (f : Opzegfeiten) : Bool :=
  w.wegen.isEmpty || (!w.bestuurder.herstelUitgesloten && (Opzeggeval.resterend { w.geval with instemming := false } f).any (·.gedurendeLid.isSome))

/-- Hoe het met de opzegging staat volgens art. 7:671. -/
@[artikel "7:671" 1, artikel "7:671" 4]
inductive Opzeggingsstand where
  | rechtsgeldig
  /-- Lid 4: zij "wordt … geacht niet te hebben plaatsgevonden". -/
  | geachtNietGedaan
  /-- Lid 1: de werkgever kon "niet rechtsgeldig opzeggen". De rechter kan haar vernietigen (art. 7:681 lid 1 onder a). -/
  | nietRechtsgeldig
  deriving DecidableEq, Repr

/-- Art. 7:671 lid 1 en 4 en 7:670a lid 6: hoe staat het met de opzegging? Of een opzegverbod overblijft, zegt `Werkgeversopzegging.verboden`. -/
@[artikel "7:671" 1, artikel "7:671" 4, artikel "7:670a" 6]
def Werkgeversopzegging.stand (w : Werkgeversopzegging) (f : Opzegfeiten) : Opzeggingsstand :=
  if w.instemming.any (·.herroepen) && w.instemmingVereist f then .geachtNietGedaan
  else if w.wegen.isEmpty && !w.instemming.any (·.geldt) then .nietRechtsgeldig else .rechtsgeldig

/-- **Zonder instemming is een opzegging alleen rechtsgeldig in een van de gevallen van lid 1**, wat er verder ook over de werknemer bekend is. -/
theorem art7_671_lid1_zonderInstemming (w : Werkgeversopzegging) (f : Opzegfeiten) (h : w.instemming = none) : w.stand f = .nietRechtsgeldig ↔ w.wegen = [] := by
  cases k : w.wegen <;> simp [Werkgeversopzegging.stand, h, k]

/-- **Zonder handtekening van de werknemer en zonder een van de acht gevallen kan de werkgever niet opzeggen.** Elk geval is op zichzelf genoeg. -/
theorem art7_671_lid1_achtGevallen (o : Dag) : let w : Werkgeversopzegging := { geval := { op := o } }
    w.wegen = [] ∧ w.stand {} = .nietRechtsgeldig ∧ { w with geestelijkAmbt := true }.stand {} = .rechtsgeldig ∧ { w with toestemming671a := true }.wegen = [.toestemming] ∧ { w with geval := { op := o, proeftijdTot := some o } }.wegen = [.proeftijd] ∧ { w with geval := { op := o, staandeVoet := some ⟨true, true, true⟩ } }.wegen = [.dringendeReden] ∧
    { w with geval := { op := o, staandeVoet := some ⟨true, true, false⟩ } }.wegen = [] ∧ { w with huis := some { dagenPerWeek := 3, taken := [.zorgAanLid] } }.wegen = [.huishouden] ∧ { w with huis := some { dagenPerWeek := 4, taken := [.huishouden] } }.wegen = [] ∧
    { w with bestuurder := .vanRechtspersoon .stichting }.wegen = [.bestuurder] ∧ { w with geestelijkAmbt := true }.wegen = [.geestelijkAmbt] ∧ { w with geval := { op := o, leeftijd := some { ingang := o, aow := o + 1 } } }.wegen = [.leeftijd] ∧
    { w with school := some { wet := some .primair } }.wegen = [.grondslag] := by
  have a : tijdensProeftijd (some o) o = true := by simp [tijdensProeftijd]
  have l : ({ ingang := o, aow := o + 1 } : Leeftijdsontslag).opzegbaar o = true := by simp [Leeftijdsontslag.opzegbaar, Leeftijdsontslag.grens]
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl⟩
  · simp [Werkgeversopzegging.wegen, Werkgeversopzegging.viaWeg, a, List.filter, Bestuurdersfunctie.herstelUitgesloten]
  · simp [Werkgeversopzegging.wegen, Werkgeversopzegging.viaWeg, l, tijdensProeftijd, List.filter, Bestuurdersfunctie.herstelUitgesloten]

/-- Een instemming van 1 september 2026, herroepen met een brief van 10 september. -/
def voorbeeldHerroepen : Opzeginstemming := { dagtekening := Datum.nr ⟨2026, 9, 1⟩, herroeping := voorbeeldBedenkbrief ⟨2026, 9, 10⟩ }

/-- **Wie zijn instemming op tijd intrekt, is nooit ontslagen.** Had de werkgever toestemming van het UWV, dan was de instemming niet nodig en blijft de opzegging staan. Is de werknemer ziek, dan was zij wel nodig, om het opzegverbod opzij te zetten, en vervalt de opzegging toch. -/
theorem art7_671_lid4_herroepen : let op := Datum.nr ⟨2026, 9, 1⟩; let w : Werkgeversopzegging := { geval := { op := op }, instemming := some voorbeeldHerroepen }; let ziek : Opzegfeiten := { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ }
    w.stand {} = .geachtNietGedaan ∧ { w with instemming := none }.stand {} = .nietRechtsgeldig ∧ { w with instemming := some { voorbeeldHerroepen with herroeping := none } }.stand {} = .rechtsgeldig ∧
    { w with instemming := some { voorbeeldHerroepen with schriftelijk := false } }.stand {} = .nietRechtsgeldig ∧
    { w with toestemming671a := true }.stand {} = .rechtsgeldig ∧ { w with toestemming671a := true }.stand ziek = .geachtNietGedaan ∧ { w with toestemming671a := true, instemming := none }.stand ziek = .rechtsgeldig ∧
    { w with toestemming671a := true, instemming := none }.verboden ziek = [.lid 1] ∧ { w with toestemming671a := true, instemming := some { voorbeeldHerroepen with herroeping := none } }.verboden ziek = [] ∧
    { w with toestemming671a := true }.stand { redenen := [.vakbond true .lidmaatschap] } = .rechtsgeldig := by decide +kernel

/-- **Een zieke bestuurder die schriftelijk instemt, zit eraan vast.** Zijn herroeping haalt niets uit: het opzegverbod komt niet terug en de opzegging blijft staan. Een gewone werknemer krijgt beide wel terug. -/
theorem art7_670a_lid7_bestuurder : let w : Werkgeversopzegging := { geval := { op := Datum.nr ⟨2026, 9, 1⟩ }, instemming := some voorbeeldHerroepen }; let ziek : Opzegfeiten := { ziekte := voorbeeldZiek ⟨2026, 8, 1⟩ }; let b := { w with bestuurder := .vanRechtspersoon .naamlozeVennootschap }
    b.verboden ziek = [] ∧ b.stand ziek = .rechtsgeldig ∧ w.verboden ziek = [.lid 1] ∧ w.stand ziek = .geachtNietGedaan ∧ { b with instemming := none }.verboden ziek = [.lid 1] := by decide +kernel

/-! ## Bedingen (art. 7:670a lid 8, 7:670b lid 6 en 7:671 lid 6) -/

/-- Art. 7:670a lid 8, 7:670b lid 6 en 7:671 lid 6: elk beding dat de eis van schriftelijke instemming of het recht om terug te komen "uitsluit of beperkt", is nietig, waar het ook in staat. Via art. 7:670a lid 6 geldt art. 7:671 lid 6 ook voor de instemming van art. 7:670a. -/
@[artikel "7:670a" 8, artikel "7:670a" 6, artikel "7:670b" 6, artikel "7:671" 6]
def bedenkrechtDwang : Arbeidsdwang := .tenNadeleAlleen [] (some .nietig)

/-- Het aantal dagen bedenktijd dat geldt als partijen `afgesproken` dagen afspreken en de wet `wettelijk` dagen geeft. -/
@[artikel "7:670b" 6, artikel "7:671" 6]
def bedenkdagenNaBeding (wettelijk afgesproken : Nat) (bron : Afspraakbron) : Nat := if bedenkrechtDwang.beding bron (decide (afgesproken < wettelijk)) == .geldig then afgesproken else wettelijk

/-- **Afstand doen van de bedenktijd kan niet, ook niet in een cao.** Een beding van nul of dertien dagen is nietig en dan gelden gewoon de veertien; een maand bedenktijd mag wel. -/
theorem bedenkrechtDwang_nietig (b : Afspraakbron) : bedenkrechtDwang.beding b true = .nietig ∧ bedenkrechtDwang.beding b false = .geldig ∧ [0, 13, 14, 30].map (bedenkdagenNaBeding 14 · b) = [14, 14, 14, 30] := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
