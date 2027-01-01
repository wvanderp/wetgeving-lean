import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidOproep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Ketenregeling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H01.Begrippen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 11: payrolling (art. 7:692 en 7:692a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Hoe lid 1 van art. 7:692a art. 7:691 en 7:628 lid 5 en 6 opzijzet, staat in `Uitzendovereenkomst.lean`, net als de vraag welke weg om loon uit te sluiten geldt.

**Lezingen.**
1. *In totaal zes maanden (7:692a lid 3).* Geteld zoals art. 7:628 lid 6, dat bijna dezelfde woorden heeft (`ArbeidNietWerken.lean`, lezing 2 en 3): alleen de tijd telt waarover eerder een geldige afwijking was afgesproken, tussenpozen niet, en in maanden. Was er toen geen grond volgens lid 2, dan was de afspraak nietig en kost zij niets. Alleen eerdere payrollovereenkomsten tellen, niet een gewone overeenkomst met een uitsluiting volgens art. 7:628 lid 5. Andere lezing: de zes maanden lopen vanaf de ingang van de eerste overeenkomst door, ook in de tussenpozen.
   Ging het gebruik of de cao bij de inlener minder ver dan zes maanden, dan gaat ook de afwijking niet verder: "deze afwijking" moet daar voorzien zijn. Wat verder gaat, is alleen voor dat deel nietig. Andere lezing: is er een afwijking, dan mag het altijd zes maanden.
   Zet de Minister alleen lid 3 opzij (lid 4), dan begint de periode bij elke overeenkomst opnieuw; zet hij lid 2 opzij, dan kan er niets worden uitgesloten.
2. *Een afwijking via de cao van de inlener (7:692a lid 5).* De cao van de payrollwerkgever zelf is geen grond; zij kan alleen verbieden of beperken. Zij "prevaleert": wat verder gaat, geldt vanzelf niet, en haar grens komt ervoor in de plaats. Andere lezing: het hele beding vervalt. Een afwijking in het voordeel van de werknemer heeft lid 5 niet nodig. Ging de cao van de inlener zelf verder dan de wet haar toelaat, dan dekt zij niet meer dan de wet toelaat.
   Voor wie de AOW-leeftijd heeft, zijn de wettelijke getallen 48 maanden en zes overeenkomsten (art. 7:668a lid 12). Een cao kan volgens lid 5 niet verder gaan, dus is er dan niets extra's af te spreken. Een afspraak die niets over die leeftijd zegt, verlaagt die getallen niet (`Ketenregeling.lean`, lezing 12).
   Lid 5 is uitgewerkt voor art. 7:668a lid 5 (periode en aantal), lid 6 (opvolgende werkgevers) en lid 13 (tussenpozen) en art. 7:628a lid 4 (oproeptermijn). Voor andere bepalingen waarvan alleen in een cao kan worden afgeweken, zoals art. 7:668a lid 8 en 9, staat het hier niet.

**Invoer.** Of werkgevers elkaars opvolger zijn, en het bestendige gebruik bij de inlener.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Payrollovereenkomst (art. 7:692) -/

/-- De twee vragen van art. 7:692 over de opdracht tussen de werkgever en de derde. -/
@[artikel "7:692"]
structure Payrollkenmerken where
  /-- De opdracht is tot stand gekomen "in het kader van het samenbrengen van vraag en aanbod op de arbeidsmarkt". -/
  vraagEnAanbod : Bool := true
  /-- De werkgever is "alleen met toestemming van de derde bevoegd … de werknemer aan een ander ter beschikking te stellen". -/
  toestemmingNodig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:692: is deze uitzendovereenkomst een payrollovereenkomst? Beide kenmerken zijn nodig. -/
@[artikel "7:692"]
def art7_692_payrollovereenkomst (c : Contract) (t : Terbeschikkingstelling) (k : Payrollkenmerken) : Bool := art7_690_uitzendovereenkomst c t && !k.vraagEnAanbod && k.toestemmingNodig

/-- **Payrolling is een soort uitzenden.** Wie zelf de werknemer zocht of hem vrij aan een ander kan uitlenen, is een gewoon uitzendbureau. -/
theorem art7_692_kenmerken (c : Contract) (t : Terbeschikkingstelling) (v n : Bool) :
    (art7_692_payrollovereenkomst c t ⟨v, n⟩ = true ↔ art7_690_uitzendovereenkomst c t = true ∧ v = false ∧ n = true) ∧ (art7_692_payrollovereenkomst c t ⟨v, n⟩ = true → art7_610_arbeidsovereenkomst c = true) := by
  refine ⟨by simp [art7_692_payrollovereenkomst, and_assoc], fun h => ?_⟩
  simp only [art7_692_payrollovereenkomst, Bool.and_eq_true] at h
  exact (art7_690_werknemer c t h.1.1).1

/-! ## Geen werk, geen loon bij payrolling (art. 7:692a lid 2, 3, 4 en 6) -/

/-- Wat bij de inlener over loon zonder werk gold toen de payrollovereenkomst liep. -/
@[artikel "7:692a" 2, artikel "7:692a" 4, artikel "7:692a" 6]
structure Payrollgrond where
  /-- Waar de werknemer werkt. -/
  inlener : WetOpDeOndernemingsraden.Verband := ⟨true, true⟩
  /-- Hoeveel maanden zonder loon "in de functie waarin de werknemer werkzaam is bij de onderneming … bestendig gebruik" zijn; `none`: dat is geen gebruik. -/
  bestendigGebruik : Option Nat := none
  /-- Waarin "in deze afwijking is voorzien" en wat "van toepassing is op deze onderneming", en voor hoeveel maanden; `none`: nergens. -/
  voorzienIn : Option (Afspraakbron × Nat) := none
  /-- Lid 4 met art. 7:628 lid 8: een regeling van de Minister voor deze bedrijfstak. De leden zijn hier die van art. 7:692a. -/
  sector : Option Sectorregeling := none
  deriving DecidableEq, Repr

/-- Art. 7:692a lid 4: zet de regeling van de Minister dit lid opzij? "Artikel 628, lid 8, is van overeenkomstige toepassing op de leden 2 en 3": elk van beide, en alleen "op verzoek van de Stichting van de Arbeid". -/
@[artikel "7:692a" 4, artikel "7:628" 8]
def Payrollgrond.ligtStil (p : Payrollgrond) (lid : Nat) : Bool := p.sector.any fun s => s.opVerzoekStichting && [2, 3].contains lid && s.leden.contains lid

/-- Art. 7:692a lid 2, 4 en 6: hoeveel maanden mag in deze overeenkomst worden afgeweken? Ten hoogste "de eerste zes maanden", en niet verder dan het bestendige gebruik óf de cao of regeling bij de inlener, als dat een onderneming is zoals de Wet op de ondernemingsraden die kent. -/
@[artikel "7:692a" 2, artikel "7:692a" 4, artikel "7:692a" 6]
def Payrollgrond.maanden (p : Payrollgrond) : Nat :=
  if p.inlener.isOnderneming && !p.ligtStil 2 then min 6 (max (p.bestendigGebruik.getD 0) ((p.voorzienIn.filter fun (b, _) => collectieveBronnen.contains b).elim 0 (·.2))) else 0

/-- Art. 7:692a lid 2: "In de payrollovereenkomst kan schriftelijk worden bedongen". Elk ander beding is nietig (art. 7:628 lid 10). -/
@[artikel "7:692a" 2, artikel "7:628" 10]
def art7_692a_lid2_dwang : Arbeidsdwang := .tenNadeleAlleen [.schriftelijk] (some .nietig)

/-- Eén payrollovereenkomst. In `dienst` staat tot en met welke dag en waarin is afgesproken dat zonder werk geen loon is verschuldigd; `toegestaneMaanden` doet hier niet mee, want dat zegt `grond`. -/
@[artikel "7:692a" 2, artikel "7:692a" 3]
structure Payrollschakel where
  dienst : Dienstverband
  grond : Payrollgrond := {}
  deriving DecidableEq, Repr

/-- Art. 7:692a lid 2, 3 en 4: de laatste dag waarop het loon in deze overeenkomst kan zijn uitgesloten, na de eerdere payrollovereenkomsten `ouder`. Het totaal van lid 3 wordt geteld zoals dat van art. 7:628 lid 6. -/
@[artikel "7:692a" 2, artikel "7:692a" 3, artikel "7:692a" 4]
def Payrollschakel.grens (s : Payrollschakel) (ouder : List (Dienstverband × Option Tijdstuk)) : Dag :=
  min (eindeMaanden s.dienst.van s.grond.maanden) (s.dienst.uitsluitingsgrens 6 (if s.grond.ligtStil 3 then [] else s.dienst.uitgeslotenVoor ouder))

/-- Art. 7:692a lid 2 en 3: de tijd waarin het loon in deze overeenkomst geldig is uitgesloten. Alleen zolang zij loopt. -/
@[artikel "7:692a" 2, artikel "7:692a" 3, artikel "7:628" 10]
def Payrollschakel.uitgesloten (s : Payrollschakel) (ouder : List (Dienstverband × Option Tijdstuk)) : Option Tijdstuk :=
  if art7_692a_lid2_dwang.beding s.dienst.uitsluitingIn true == .geldig then s.dienst.uitgeslotenTotEnMet.bind fun x =>
    let tot := min (min x (s.dienst.totEnMet.getD x)) (s.grens ouder)
    if s.dienst.van ≤ tot then some ⟨s.dienst.van, some tot⟩ else none
  else none

/-- Elke payrollovereenkomst, de laatste eerst, met de tijd waarin het loon geldig was uitgesloten. Wat nietig was, telt later niet als gebruikt. -/
@[artikel "7:692a" 3]
def geldigPayroll : List Payrollschakel → List (Dienstverband × Option Tijdstuk)
  | [] => []
  | s :: rest => let ouder := geldigPayroll rest; (s.dienst, s.uitgesloten ouder) :: ouder

/-- Een payrollovereenkomst met de eerdere. -/
@[artikel "7:692a" 2, artikel "7:692a" 3]
structure Payrollgeval where
  laatste : Payrollschakel
  /-- De eerdere payrollovereenkomsten, de laatste eerst. -/
  eerdere : List Payrollschakel := []
  deriving DecidableEq, Repr

/-- Art. 7:692a lid 2 en 3: de tijd waarin in de laatste overeenkomst zonder werk geen loon is verschuldigd. -/
@[artikel "7:692a" 2, artikel "7:692a" 3]
def Payrollgeval.uitgesloten (p : Payrollgeval) : Option Tijdstuk := p.laatste.uitgesloten (geldigPayroll p.eerdere)

/-- Art. 7:692a lid 2 en 3: is op dag `op` zonder werk geen loon verschuldigd? -/
@[artikel "7:692a" 2, artikel "7:692a" 3]
def Payrollgeval.zonderWerkGeenLoon (p : Payrollgeval) (op : Dag) : Bool := p.uitgesloten.any fun t => decide (t.van ≤ op) && t.totEnMet.all (op ≤ ·)

/-- Art. 7:692a lid 2 als `Loonuitsluitingsweg`. -/
@[artikel "7:692a" 2]
def Payrollgeval.weg (p : Payrollgeval) : Option Loonuitsluitingsweg := p.uitgesloten.bind fun t => t.totEnMet.map (.payroll t.van)

/-- **De payrollweg van art. 7:628 sluit het loon precies uit op de dagen waarop art. 7:692a dat toelaat**, dus niet voor het begin van het contract. Begint het op 15 januari 2026, dan is er over 14 januari gewoon loon. -/
theorem art7_692a_lid2_weg (p : Payrollgeval) (op : Dag) : p.weg.any (·.sluitLoonUit op) = p.zonderWerkGeenLoon op ∧
    (let p : Payrollgeval := { laatste := { dienst := { van := Datum.nr ⟨2026, 1, 15⟩, uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 12, 31⟩) }, grond := { bestendigGebruik := some 6 } } }; let loon (d : Datum) := ({ op := d.nr, basis := .naarTijdruimte 20000, uitsluiting := p.weg } : NietGewerkt).loon
      loon ⟨2026, 1, 14⟩ = 20000 ∧ loon ⟨2026, 1, 15⟩ = 0 ∧ loon ⟨2026, 7, 14⟩ = 0 ∧ loon ⟨2026, 7, 15⟩ = 20000) := by
  refine ⟨?_, by decide +kernel⟩
  have e : p.uitgesloten.all (·.totEnMet.isSome) = true := by
    unfold Payrollgeval.uitgesloten Payrollschakel.uitgesloten
    split
    · cases p.laatste.dienst.uitgeslotenTotEnMet with
      | none => rfl
      | some x => simp only [Option.bind_some]; split <;> rfl
    · rfl
  unfold Payrollgeval.weg Payrollgeval.zonderWerkGeenLoon
  cases k : p.uitgesloten with
  | none => rfl
  | some t => cases l : t.totEnMet with
    | none => simp [k, l] at e
    | some x => simp [l, Loonuitsluitingsweg.sluitLoonUit]

/-- Een payrollovereenkomst van dag `a` tot en met dag `b`, waarin het loonbeding de hele tijd geldt en zes maanden zonder loon bij de inlener gebruikelijk zijn. -/
def voorbeeldPayroll (a b : Datum) (werkgever : Nat := 1) (opvolgerVan : List Nat := []) : Payrollschakel :=
  { dienst := { van := a.nr, totEnMet := some b.nr, werkgever := werkgever, opvolgerVan := opvolgerVan, uitgeslotenTotEnMet := some b.nr }, grond := { bestendigGebruik := some 6 } }

/-- **Bij payrolling kan het loon zonder werk alleen de eerste zes maanden vervallen, en alleen als dat bij de inlener zo gaat.** Gebruik óf een cao daar is genoeg; een schriftelijke afspraak van de inlener met zijn eigen mensen niet. Zonder onderneming gaat het niet, en mondeling of alleen in een cao afspreken ook niet. -/
theorem art7_692a_lid2_grond : let p := voorbeeldPayroll ⟨2026, 1, 15⟩ ⟨2026, 12, 31⟩; let w (p : Payrollschakel) (d : Datum) := ({ laatste := p } : Payrollgeval).zonderWerkGeenLoon d.nr; let cao (b : Afspraakbron) := { p with grond := { voorzienIn := some (b, 6) } }; let feb : Datum := ⟨2026, 2, 1⟩
    w p ⟨2026, 1, 14⟩ = false ∧ w p ⟨2026, 1, 15⟩ = true ∧ w p ⟨2026, 7, 14⟩ = true ∧ w p ⟨2026, 7, 15⟩ = false ∧ w { p with grond := {} } feb = false ∧ w (cao .cao) ⟨2026, 7, 14⟩ = true ∧ w (cao .bestuursorgaan) ⟨2026, 7, 14⟩ = true ∧ w (cao .schriftelijk) feb = false ∧
    w { p with dienst := { p.dienst with uitsluitingIn := .mondeling } } feb = false ∧ w { p with dienst := { p.dienst with uitsluitingIn := .cao } } feb = false ∧ w { p with dienst := { p.dienst with uitsluitingIn := .bestuursorgaan } } feb = false ∧ w { p with dienst := { p.dienst with uitgeslotenTotEnMet := none } } feb = false ∧
    w { p with dienst := { p.dienst with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 2, 28⟩) } } ⟨2026, 2, 28⟩ = true ∧ w { p with dienst := { p.dienst with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 2, 28⟩) } } ⟨2026, 3, 1⟩ = false ∧
    w { p with grond := { p.grond with inlener := ⟨false, true⟩ } } feb = false ∧ w { p with grond := { p.grond with inlener := ⟨true, false⟩ } } feb = false := by decide +kernel

/-- **Laat de cao van de inlener drie maanden toe, dan zijn het er drie, en met twaalf blijven het er zes.** Is ook een langer gebruik aangetoond, dan telt dat. Na het einde van het contract is er niets meer uit te sluiten, ook al noemt het beding een latere dag. -/
theorem art7_692a_lid2_hoever : let p := voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩; let tot (p : Payrollschakel) := ({ laatste := p } : Payrollgeval).uitgesloten.bind (·.totEnMet) |>.map Kalender.datumVan; let g (gebruik : Option Nat) (cao : Option (Afspraakbron × Nat)) := tot { p with grond := { bestendigGebruik := gebruik, voorzienIn := cao } }
    g none (some (.cao, 3)) = some ⟨2026, 3, 31⟩ ∧ g none (some (.cao, 12)) = some ⟨2026, 6, 30⟩ ∧ g (some 2) none = some ⟨2026, 2, 28⟩ ∧ g (some 4) (some (.cao, 3)) = some ⟨2026, 4, 30⟩ ∧ g none none = none ∧
    (let kort := { p with dienst := { p.dienst with totEnMet := some (Datum.nr ⟨2026, 2, 15⟩) } }; tot kort = some ⟨2026, 2, 15⟩ ∧ tot { p with dienst := { p.dienst with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 1, 1⟩) } } = some ⟨2026, 1, 1⟩ ∧ ({ laatste := kort } : Payrollgeval).zonderWerkGeenLoon (Datum.nr ⟨2026, 2, 16⟩) = false) := by decide +kernel

/-- **Met een nieuw payrollcontract beginnen de zes maanden niet opnieuw.** Was het loon van januari tot en met juni uitgesloten, dan is er in een contract vanaf 1 januari daarna niets meer over, hoeveel dagen die maanden ook hadden. Na drie maanden blijven er drie over, ook bij een opvolgende werkgever, en niet bij een vreemde. Een mondelinge afspraak kostte niets, en na ruim een half jaar ertussen begint het opnieuw.
Eindigde het eerste contract eerder dan het beding, dan telt alleen de tijd dat het liep. -/
theorem art7_692a_lid3_totaal : let u (l : List Payrollschakel) (ingang : Datum) (w : Nat) (o : List Nat) := (({ laatste := voorbeeldPayroll ingang ⟨2027, 12, 31⟩ w o, eerdere := l } : Payrollgeval).uitgesloten.bind (·.totEnMet)).map Kalender.datumVan
    let een := voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩; let april : Datum := ⟨2026, 4, 1⟩; let half := voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩
    u [half] ⟨2027, 1, 1⟩ 1 [] = none ∧ u [half] ⟨2026, 7, 1⟩ 1 [] = none ∧ u [half] ⟨2027, 1, 2⟩ 1 [] = some ⟨2027, 7, 1⟩ ∧ u [] april 1 [] = some ⟨2026, 9, 30⟩ ∧ u [een] april 1 [] = some ⟨2026, 6, 30⟩ ∧ u [een] ⟨2026, 9, 1⟩ 1 [] = some ⟨2026, 11, 30⟩ ∧
    u [{ een with dienst := { een.dienst with uitgeslotenTotEnMet := none } }] april 1 [] = some ⟨2026, 9, 30⟩ ∧ u [{ een with dienst := { een.dienst with uitsluitingIn := .mondeling } }] april 1 [] = some ⟨2026, 9, 30⟩ ∧ u [{ een with dienst := { een.dienst with uitgeslotenTotEnMet := some (Datum.nr ⟨2026, 12, 31⟩) } }] april 1 [] = some ⟨2026, 6, 30⟩ ∧
    u [een] april 2 [] = some ⟨2026, 9, 30⟩ ∧ u [een] april 2 [1] = some ⟨2026, 6, 30⟩ ∧ u [een] ⟨2026, 10, 2⟩ 1 [] = some ⟨2027, 4, 1⟩ ∧ u [voorbeeldPayroll ⟨2026, 2, 1⟩ ⟨2026, 3, 31⟩, voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 1, 31⟩] april 1 [] = some ⟨2026, 6, 30⟩ := by decide +kernel

/-- **Een eerdere afspraak die niet mocht, kost de werkgever niets.** Was er bij de vorige inlener geen gebruik en geen cao, dan was zij nietig en zijn de zes maanden nog vol. Liet de cao daar één maand toe, dan is er één op. -/
theorem art7_692a_lid3_zonderGrond : let een := voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩; let u (g : Payrollgrond) := (({ laatste := voorbeeldPayroll ⟨2026, 5, 1⟩ ⟨2027, 12, 31⟩, eerdere := [{ een with grond := g }] } : Payrollgeval).uitgesloten.bind (·.totEnMet)).map Kalender.datumVan
    u {} = some ⟨2026, 10, 31⟩ ∧ u { voorzienIn := some (.cao, 1) } = some ⟨2026, 9, 30⟩ ∧ u een.grond = some ⟨2026, 7, 31⟩ := by decide +kernel

/-- **De Minister kan een bedrijfstak de afwijking afnemen, of alleen het totaal over meer contracten**, telkens op verzoek van de Stichting van de Arbeid. Zonder lid 3 begint de periode bij elk contract opnieuw. Andere leden kan hij niet opzijzetten. -/
theorem art7_692a_lid4_leden : let u (s : Sectorregeling) := let nu := voorbeeldPayroll ⟨2026, 5, 1⟩ ⟨2027, 12, 31⟩; (({ laatste := { nu with grond := { nu.grond with sector := some s } }, eerdere := [voorbeeldPayroll ⟨2026, 1, 1⟩ ⟨2026, 3, 31⟩] } : Payrollgeval).uitgesloten.bind (·.totEnMet)).map Kalender.datumVan
    u ⟨true, [2]⟩ = none ∧ u ⟨true, [3]⟩ = some ⟨2026, 10, 31⟩ ∧ u ⟨true, [2, 3]⟩ = none ∧ u ⟨false, [2, 3]⟩ = some ⟨2026, 7, 31⟩ ∧ u ⟨true, [5, 6, 7]⟩ = some ⟨2026, 7, 31⟩ ∧ ({ sector := some ⟨true, [1, 5]⟩ } : Payrollgrond).ligtStil 5 = false := by decide +kernel

/-! ## Andere afwijkingen bij payrolling (art. 7:692a lid 5) -/

/-- Wat de cao die op de payrollwerkgever van toepassing is, "uitdrukkelijk" over de afwijking zegt (art. 7:692a lid 5, tweede zin). -/
@[artikel "7:692a" 5]
inductive Payrollcaogrens (α : Type) where
  /-- Er is geen cao, of zij sluit de afwijking niet uitdrukkelijk uit en beperkt haar niet. -/
  | zwijgt
  /-- Gebruikmaking is "uitdrukkelijk uitgesloten". -/
  | uitgesloten
  /-- Gebruikmaking is "beperkt": niet verder dan dit. -/
  | beperktTot (grens : α)
  deriving DecidableEq, Repr

/-- Een bepaling waarvan "slechts bij collectieve arbeidsovereenkomst of bij regeling door of namens een daartoe bevoegd bestuursorgaan" kan worden afgeweken, met wat daarover bij de inlener is geregeld voor de functie waarin de werknemer werkt; `none`: niets. -/
@[artikel "7:692a" 5]
inductive Payrollbepaling where
  /-- Art. 7:668a lid 5: de 36 maanden van de ketenregeling. -/
  | periode (inlener : Option Ketenafspraak)
  /-- Art. 7:668a lid 5: het aantal van drie. -/
  | aantal (inlener : Option Ketenafspraak)
  /-- Art. 7:668a lid 13: de tussenpoos van zes maanden. -/
  | tussenpoos (inlener : Option Tussenpoosafspraak)
  /-- Art. 7:628a lid 4: de oproeptermijn van vier dagen, in minuten. -/
  | oproeptermijn (inlener : Option (Nat × Afspraakbron))
  deriving DecidableEq, Repr

/-- Het getal dat zonder afwijking geldt. `aow`: voor wie de AOW-leeftijd heeft (art. 7:668a lid 12). -/
@[artikel "7:692a" 5, artikel "7:668a" 1, artikel "7:668a" 12, artikel "7:628a" 2]
def Payrollbepaling.wettelijk (aow : Bool) : Payrollbepaling → Nat
  | .periode _ => ketenperiode aow
  | .aantal _ => ketenaantal aow
  | .tussenpoos _ => 6
  | .oproeptermijn _ => 4 * 1440

/-- Is een hoger getal hier nadelig voor de werknemer? Bij de tussenpoos en de oproeptermijn is een lager getal dat. -/
@[artikel "7:692a" 5]
def Payrollbepaling.hogerIsNadelig : Payrollbepaling → Bool
  | .periode _ | .aantal _ => true
  | .tussenpoos _ | .oproeptermijn _ => false

/-- Is getal `a` nadeliger voor de werknemer dan getal `b`? -/
@[artikel "7:692a" 5]
def Payrollbepaling.nadeliger (p : Payrollbepaling) (a b : Nat) : Bool := if p.hogerIsNadelig then decide (b < a) else decide (a < b)

/-- Art. 7:692a lid 5, eerste zin: is bij de inlener "in deze afwijking … voorzien", dus tot dit getal? Nooit verder dan de wet een cao toelaat: 48 maanden, zes overeenkomsten, een tussenpoos van ten hoogste drie maanden en 24 uur. -/
@[artikel "7:692a" 5, artikel "7:668a" 5, artikel "7:668a" 13, artikel "7:628a" 4]
def Payrollbepaling.dekt (aow : Bool) (w : Nat) : Payrollbepaling → Bool
  | .periode k => k.any fun k => collectieveBronnen.contains k.bron && k.verruimt .gewoon && decide (w ≤ min 48 (k.getal (k.periodeDwang .gewoon false) ketenperiode aow))
  | .aantal k => k.any fun k => collectieveBronnen.contains k.bron && k.verruimt .gewoon && decide (w ≤ min 6 (k.getal (k.aantalDwang .gewoon) ketenaantal aow))
  | .tussenpoos t => t.any fun t => collectieveBronnen.any (t.bron == .afspraak ·) && t.functie.voldoet && decide (t.geldend ≤ w) && decide (w ≤ 3)
  | .oproeptermijn o => o.any fun (m, bron) => art7_628a_lid4_beding w bron == .geldig && decide (m ≤ w)

/-- Een afwijking in een payrollovereenkomst. -/
@[artikel "7:692a" 5]
structure Payrollafwijking where
  bepaling : Payrollbepaling
  /-- Waarin de afwijking is afgesproken. -/
  bron : Afspraakbron := .schriftelijk
  waarde : Nat
  vernietigd : Bool := false
  onderneming : WetOpDeOndernemingsraden.Verband := ⟨true, true⟩
  caoWerkgever : Payrollcaogrens Nat := .zwijgt
  /-- De werknemer heeft de AOW-leeftijd. -/
  aow : Bool := false
  /-- Gaat een afspraak over de periode of het aantal uitdrukkelijk over die leeftijd? -/
  bereik : Ketenbereik := .lid1
  deriving DecidableEq, Repr

/-- Art. 7:692a lid 5, eerste zin, en lid 6: wat zonder de cao van de werkgever geldt. De afwijking kan "alleen schriftelijk", en alleen als de cao of regeling bij de inlener haar dekt; anders is zij vernietigbaar. -/
@[artikel "7:692a" 5, artikel "7:692a" 6]
def Payrollafwijking.volgensInlener (a : Payrollafwijking) (aow : Bool) : Nat :=
  let mag := if a.onderneming.isOnderneming && a.bepaling.dekt aow a.waarde then [Afspraakbron.schriftelijk] else []
  if ketenafspraakWerkt ((Arbeidsdwang.tenNadeleAlleen mag none).beding a.bron (a.bepaling.nadeliger a.waarde (a.bepaling.wettelijk aow))) a.vernietigd then a.waarde else a.bepaling.wettelijk aow

/-- Art. 7:692a lid 5: het getal dat volgt uit de afspraak en de cao van de werkgever, gemeten aan de wettelijke getallen voor of na de AOW-leeftijd. De uitsluiting of beperking in de cao van de werkgever "prevaleert": zij werkt vanzelf, zonder dat de werknemer iets vernietigt, en brengt hem nooit onder wat de wet zonder afwijking geeft. -/
@[artikel "7:692a" 5]
def Payrollafwijking.geldendBij (a : Payrollafwijking) (aow : Bool) : Nat :=
  let v := a.volgensInlener aow
  let grens := match a.caoWerkgever with
    | .zwijgt => v
    | .uitgesloten => (a.bepaling.wettelijk aow)
    | .beperktTot g => if a.bepaling.nadeliger g (a.bepaling.wettelijk aow) then g else (a.bepaling.wettelijk aow)
  if a.bepaling.nadeliger v grens then grens else v

/-- Art. 7:692a lid 5 met 7:668a lid 12: het getal dat voor de payrollkracht geldt. Een afspraak over de periode of het aantal die niet uitdrukkelijk over AOW'ers gaat, geeft hun nooit minder dan lid 12; een die alleen over hen gaat, raakt een ander niet. -/
@[artikel "7:692a" 5, artikel "7:668a" 12]
def Payrollafwijking.geldend (a : Payrollafwijking) : Nat := match a.bepaling.hogerIsNadelig, a.aow, a.bereik with
  | true, true, .lid1 => max (a.bepaling.wettelijk true) (a.geldendBij false)
  | true, false, .alleenAow => a.bepaling.wettelijk false
  | _, aow, _ => a.geldendBij aow

/-- **Een payrollkracht krijgt de ruimere ketenregeling van de cao van de inlener alleen als dat in zijn eigen contract staat.** Zonder ruimte bij de inlener blijft het bij 36 maanden en drie contracten, als de werknemer een andere afspraak vernietigt. Gaat de cao daar zelf verder dan de wet toelaat, dan dekt zij 48 maanden en niet 60. Minder mag altijd. -/
theorem art7_692a_lid5_keten : let cao : Ketenafspraak := { waarde := 48, vernietigd := true }; let m (k : Option Ketenafspraak) (w : Nat) (b : Afspraakbron) := ({ bepaling := .periode k, waarde := w, bron := b, vernietigd := true } : Payrollafwijking).geldend; let s := Afspraakbron.schriftelijk
    m (some cao) 48 s = 48 ∧ m (some cao) 48 .mondeling = 36 ∧ m (some cao) 48 .cao = 36 ∧ m none 48 s = 36 ∧ m none 24 .mondeling = 24 ∧ m (some { cao with bron := s, vernietigd := false }) 48 s = 36 ∧ m (some { cao with bron := .bestuursorgaan }) 48 s = 48 ∧
    m (some { cao with waarde := 60, vernietigd := false }) 60 s = 36 ∧ m (some { cao with waarde := 60, vernietigd := false }) 48 s = 48 ∧ m (some { cao with waarde := 60, vernietigd := true }) 48 s = 36 ∧ m (some { cao with waarde := 60, vernietigd := false }) 49 s = 36 ∧ m (some { cao with waarde := 60, bron := .bestuursorgaan }) 48 s = 36 ∧ m (some { cao with waarde := 60, bron := .bestuursorgaan }) 60 s = 36 ∧ m (some { cao with aardVereist := false, vernietigd := false }) 48 s = 36 ∧
    m (some { cao with waarde := 42 }) 48 s = 36 ∧ m (some { cao with waarde := 42 }) 42 s = 42 ∧ ({ bepaling := .periode (some cao), waarde := 48, vernietigd := true, onderneming := ⟨true, false⟩ } : Payrollafwijking).geldend = 36 ∧ ({ bepaling := .periode none, waarde := 48 } : Payrollafwijking).geldend = 48 ∧
    (let n (k : Ketenafspraak) (w : Nat) := ({ bepaling := .aantal (some k), waarde := w, vernietigd := true } : Payrollafwijking).geldend; n { waarde := 6 } 6 = 6 ∧ n { waarde := 7 } 7 = 3 ∧ n { waarde := 5 } 6 = 3 ∧ n { waarde := 5 } 5 = 5 ∧ n { waarde := 6, aardVereist := false } 6 = 3 ∧ n { waarde := 6, bron := .schriftelijk } 6 = 3 ∧ n { waarde := 6 } 2 = 2) := by decide +kernel

/-- **Beperkt de cao van het payrollbedrijf de periode tot 40 maanden, dan wordt 48 vanzelf 40.** De werknemer hoeft niets te vernietigen. Sluit zij de afwijking uit, dan is het 36. Een grens die verder gaat dan wat is afgesproken, verandert niets, en een grens onder de 36 maanden ook niet: lid 5 gaat alleen over de afwijking. -/
theorem art7_692a_lid5_beperkt : let g (w : Nat) (c : Payrollcaogrens Nat) := ({ bepaling := .periode (some { waarde := 48 }), waarde := w, caoWerkgever := c } : Payrollafwijking).geldend
    g 48 (.beperktTot 40) = 40 ∧ g 40 (.beperktTot 40) = 40 ∧ g 38 (.beperktTot 40) = 38 ∧ g 48 .uitgesloten = 36 ∧ g 48 (.beperktTot 60) = 48 ∧ g 48 (.beperktTot 30) = 36 ∧ g 24 .uitgesloten = 24 ∧ g 24 (.beperktTot 30) = 24 ∧ g 48 .zwijgt = 48 ∧
    ({ bepaling := .tussenpoos none, waarde := 2, caoWerkgever := .beperktTot 3 } : Payrollafwijking).geldend = 3 ∧ ({ bepaling := .tussenpoos none, waarde := 2, caoWerkgever := .beperktTot 8 } : Payrollafwijking).geldend = 6 := by decide +kernel

/-- **Ook een kortere tussenpoos bij seizoenswerk en een kortere oproeptermijn kunnen via de cao van de inlener.** De tussenpoos tot drie maanden of minder (niet vier), de oproeptermijn tot 24 uur, telkens niet verder dan die cao gaat. Langer mag altijd. -/
theorem art7_692a_lid5_korter : let f : Seizoensketenfunctie := { maandenPerJaar := 9, aansluitend := 9 }; let t (c : Tussenpoosafspraak) (w : Nat) := ({ bepaling := .tussenpoos (some c), waarde := w, vernietigd := true } : Payrollafwijking).geldend; let drie : Tussenpoosafspraak := { maanden := 3, functie := f }
    let o (c : Option (Nat × Afspraakbron)) (w : Nat) := ({ bepaling := .oproeptermijn c, waarde := w, vernietigd := true } : Payrollafwijking).geldend
    t drie 3 = 3 ∧ t drie 2 = 6 ∧ t drie 4 = 6 ∧ t drie 8 = 8 ∧ t { drie with maanden := 1 } 2 = 2 ∧ t { drie with functie := { f with maandenPerJaar := 10 } } 3 = 6 ∧ t { drie with bron := .afspraak .schriftelijk } 3 = 6 ∧ t { drie with bron := .afspraak .bestuursorgaan } 3 = 3 ∧ t { drie with bron := .ministerieel true } 3 = 6 ∧
    ({ bepaling := .tussenpoos none, waarde := 3, vernietigd := true } : Payrollafwijking).geldend = 6 ∧ o (some (1440, .cao)) 1440 = 1440 ∧ o (some (1440, .cao)) 1439 = 5760 ∧ o (some (720, .cao)) 1439 = 5760 ∧ o (some (720, .cao)) 1440 = 1440 ∧ o (some (2880, .cao)) 1440 = 5760 ∧ o (some (2880, .cao)) 2880 = 2880 ∧ o (some (1440, .schriftelijk)) 1440 = 5760 ∧ o none 1440 = 5760 ∧ o none 7200 = 7200 := by decide +kernel

/-- **De cao van het payrollbedrijf kan alleen ruimte wegnemen, nooit toevoegen**, en maakt de regel nooit gunstiger dan de wet zonder afwijking, tenzij partijen dat zelf al afspraken. -/
theorem art7_692a_lid5_prevaleert (a : Payrollafwijking) (aow : Bool) : a.bepaling.nadeliger (a.geldendBij aow) (a.volgensInlener aow) = false ∧ (a.bepaling.nadeliger (a.bepaling.wettelijk aow) (a.geldendBij aow) = true → a.geldendBij aow = a.volgensInlener aow) ∧
    (a.caoWerkgever = .zwijgt → a.geldendBij aow = a.volgensInlener aow) ∧ (a.caoWerkgever = .uitgesloten → a.bepaling.nadeliger (a.geldendBij aow) (a.bepaling.wettelijk aow) = false) := by
  unfold Payrollafwijking.geldendBij
  generalize a.volgensInlener aow = v
  generalize a.caoWerkgever = c
  unfold Payrollbepaling.nadeliger
  generalize a.bepaling.wettelijk aow = w
  cases a.bepaling.hogerIsNadelig <;> cases c <;> simp <;> (repeat' split) <;> omega

/-- **Wie de AOW-leeftijd heeft, kan ook via payrolling tot 48 maanden en zes contracten tijdelijk werken, zonder cao en zonder afspraak, maar niet langer.** Vijftig maanden kan de werknemer vernietigen, wat de cao van de inlener ook zegt. Een afspraak van 40 maanden die niets over die leeftijd zegt, verlaagt de 48 niet; een die er uitdrukkelijk over gaat wel. Voor wie jonger is, doet een afspraak alleen voor AOW'ers niets. Voor de tussenpoos en de oproeptermijn maakt de leeftijd niet uit. -/
theorem art7_692a_lid5_aow : let p (w : Nat) (b : Ketenbereik) (aow : Bool) (c : Option Ketenafspraak) := ({ bepaling := .periode c, waarde := w, vernietigd := true, aow := aow, bereik := b } : Payrollafwijking).geldend; let n (w : Nat) (b : Ketenbereik) := ({ bepaling := .aantal none, waarde := w, vernietigd := true, aow := true, bereik := b } : Payrollafwijking).geldend; let cao : Ketenafspraak := { waarde := 48 }
    p 48 .ookAow true none = 48 ∧ p 48 .ookAow false none = 36 ∧ p 50 .ookAow true (some { cao with waarde := 50, bereik := .ookAow }) = 48 ∧ p 40 .lid1 true none = 48 ∧ p 40 .lid1 true (some cao) = 48 ∧ p 40 .lid1 false (some cao) = 40 ∧ p 40 .ookAow true none = 40 ∧ p 40 .alleenAow true none = 40 ∧ p 40 .alleenAow false (some cao) = 36 ∧ p 30 .alleenAow false none = 36 ∧
    p 48 .lid1 false (some { cao with bereik := .alleenAow }) = 36 ∧ n 6 .ookAow = 6 ∧ n 7 .ookAow = 6 ∧ n 4 .lid1 = 6 ∧ n 4 .ookAow = 4 ∧ ({ bepaling := .periode none, waarde := 48, aow := true, bereik := .ookAow, caoWerkgever := .uitgesloten } : Payrollafwijking).geldend = 48 ∧
    ({ bepaling := .oproeptermijn (some (1440, .cao)), waarde := 1440, aow := true } : Payrollafwijking).geldend = 1440 ∧ ({ bepaling := .oproeptermijn (some (1440, .cao)), waarde := 1440, bereik := .alleenAow } : Payrollafwijking).geldend = 1440 := by decide +kernel

/-- Art. 7:692a lid 5 met 7:668a lid 6: voor welke paren werkgevers geldt art. 7:668a lid 2 niet voor de payrollkracht? `afgesproken`: de afwijking in de payrollovereenkomst; `inlener`: die in de cao of regeling bij de inlener, voor deze functie. Een afwijking in een cao of regeling is geldig (art. 7:668a lid 6) en dus niet te vernietigen: `inlener.vernietigd` doet niets. Paren die de inlener niet noemt, zijn in de payrollovereenkomst vernietigbaar; wat de cao van de werkgever uitsluit of niet noemt, vervalt vanzelf. De volgorde in een paar maakt niet uit. -/
@[artikel "7:692a" 5, artikel "7:668a" 6]
def art7_692a_lid5_opvolgers (onderneming : WetOpDeOndernemingsraden.Verband) (afgesproken : Opvolgerafwijking) (inlener : Option Opvolgerafwijking) (caoWerkgever : Payrollcaogrens (List (Nat × Nat))) : List (Nat × Nat) :=
  let bevat (l : List (Nat × Nat)) (p : Nat × Nat) := l.contains p || l.contains (p.2, p.1)
  afgesproken.paren.filter fun p =>
    let mag := onderneming.isOnderneming && inlener.any fun i => collectieveBronnen.contains i.bron && bevat i.paren p
    ketenafspraakWerkt ((Arbeidsdwang.tenNadeleAlleen (if mag then [.schriftelijk] else []) none).beding afgesproken.bron true) afgesproken.vernietigd && match caoWerkgever with
      | .zwijgt => true
      | .uitgesloten => false
      | .beperktTot l => bevat l p

/-- **Dat werk bij een vorige werkgever niet meetelt, kan bij payrolling alleen als de cao van de inlener dat ook zegt**, voor dezelfde werkgevers en op papier. Wie die cao probeert te vernietigen, bereikt niets. Het payrollbedrijf kan door zijn eigen cao gebonden zijn aan minder of niets. -/
theorem art7_692a_lid5_opvolgers_gevallen : let a : Opvolgerafwijking := { bron := .schriftelijk, paren := [(0, 1), (0, 2)], vernietigd := true }; let f (a : Opvolgerafwijking) (i : Option Opvolgerafwijking) (c : Payrollcaogrens (List (Nat × Nat))) := art7_692a_lid5_opvolgers ⟨true, true⟩ a i c; let cao : Opvolgerafwijking := { paren := [(1, 0)] }
    f a (some cao) .zwijgt = [(0, 1)] ∧ f { a with vernietigd := false } (some cao) .zwijgt = [(0, 1), (0, 2)] ∧ f a none .zwijgt = [] ∧ f a (some { cao with bron := .schriftelijk }) .zwijgt = [] ∧ f a (some { cao with vernietigd := true }) .zwijgt = [(0, 1)] ∧ f { a with bron := .mondeling } (some cao) .zwijgt = [] ∧
    f { a with vernietigd := false } (some cao) .uitgesloten = [] ∧ f { a with vernietigd := false } (some cao) (.beperktTot [(2, 0)]) = [(0, 2)] ∧ art7_692a_lid5_opvolgers ⟨false, true⟩ a (some cao) .zwijgt = [] := by decide

end Wetgeving.BurgerlijkWetboek
