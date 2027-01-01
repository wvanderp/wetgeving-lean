import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zekerheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verrekening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Opdracht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Verzekering

/-!
# Burgerlijk Wetboek Boek 7, titel 17, afdeling 1: premie, tussenpersoon, opzegging, melding, verjaring en dwingend recht (art. 7:934–7:943)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Het begin van de afdeling staat in `Verzekering.lean`. Voor de andere afdelingen van de titel: `Verzekeringsdwang` en `Verzekeringsdwang.gevolg` zijn de vorm van de tabel van dwingend recht (7:943, en straks 7:963, 7:974 en 7:986).

**Geen regel.** Art. 7:940 lid 6, tweede zin, maakt regels bij algemene maatregel van bestuur mogelijk "ten aanzien van de verzending van opzeggingen langs elektronische weg"; of een opzegging daaraan voldoet, is invoer. De voordracht van lid 7 staat bij 7:933 lid 3.

**Herverzekering (7:927).** Een regel met een `Verzekering` als invoer toetst zelf of de titel geldt. De andere regels gaan over een verzekering waarvoor de titel geldt.

**Lezingen.**
1. *Veertien dagen (7:934).* Een langere termijn mag ook. Valt de veertiende dag in een weekend of op een feestdag, dan kan de schuldenaar nog op de eerstvolgende werkdag betalen (Algemene termijnenwet art. 1).
2. *Eén premiepost (7:936 lid 1).* Per post geldt "voor rekening van de tussenpersoon … gekomen of aan deze … voldaan". Wat de verzekeringnemer al aan de tussenpersoon betaalde, hoeft hij niet nog eens te vergoeden.
3. *Tien dagen (7:936 lid 3).* Ook deze termijn verschuift naar een werkdag. Is het opgegeven bedrag hoger dan de uitkering, dan draagt de verzekeraar "voor zoveel mogelijk" de hele uitkering af.
4. *Opzet en premie (7:938 lid 1).* "Behoudens het geval van opzet" geldt ook voor de tweede zin: anders was na opzet toch geen premie verschuldigd over de volle jaren zonder risico. Andere lezing: alleen voor de eerste zin.
5. *Risico voor de opzegging (7:938 lid 2).* Risico op de dag van de opzegging zelf telt als gelopen ervoor.
6. *Opzegtermijnen (7:940).* Zij worden teruggerekend van de laatste dag van de verzekering en niet verschoven. Opzeggen op 31 oktober kan tegen 31 december, op 1 november niet meer.
7. *Opzeggen na de wijziging (7:940 lid 4).* Wie binnen de maand maar na de ingangsdag opzegt, is vanaf de dag van de opzegging vrij. Andere lezing: met terugwerkende kracht vanaf de ingangsdag.
8. *Beëindigen (7:940 lid 5).* Het verbod geldt voor elke opzegging door de verzekeraar, ook tegen het einde van een periode.
9. *Wachten op antwoord (7:942 lid 2 en 3).* Tussen de stuiting en de reactie van de verzekeraar loopt geen termijn. Een eis of erkenning stuit daarnaast volgens 3:316 en 3:318; voor een brief geldt lid 2 in plaats van 3:317.
10. *Onderhandelen (7:942 lid 3).* "in afwijking van lid 2, eerste zin": bij aansprakelijkheidsverzekering stuit de onderhandeling en niet een brief waarop geen onderhandeling volgt. Andere lezing: de onderhandeling komt erbij.
11. *Afwijken (7:943).* Een beding in strijd met lid 1 is nietig; een beding in strijd met lid 2 of 3 vernietigbaar, omdat die leden één kant beschermen (3:40 lid 2). Dat geldt ook als het beding alleen de tot uitkering gerechtigde benadeelt. Andere lezing: die is geen partij, en dan is het beding nietig, want 3:40 lid 2 maakt alleen bij bescherming van een van de partijen een uitzondering.
12. *Een maand (7:938 lid 2 en 7:940 lid 4).* Begint de termijn na de laatste dag van een korte maand, dan telt de hele volgende maand mee: na een mededeling op 28 februari kan opzeggen tot en met 31 maart (`termijnEindeMaanden`). Andere lezing: tot en met 28 maart. Het einde verschuift naar een werkdag.
13. *Tussentijds (7:940 lid 3).* De verzekeringnemer heeft geen grond nodig: de laatste zin beperkt alleen de verzekeraar. Andere lezing: "een gelijke bevoegdheid" is er alleen op dezelfde of even zware gronden. Bedong de verzekeringnemer zelf een recht om op te zeggen, dan geldt de termijn die hij bedong; de twee maanden gaan over het beding van de verzekeraar.
14. *Eén melding (7:941 lid 1).* Meldt de verzekeringnemer of de gerechtigde, dan hoeft de ander het niet nog eens te doen, als de melding ook voor hem op tijd is. Andere lezing: ieder moet zelf melden. De inlichtingen van lid 2 beoordelen wij wel per persoon.
15. *Opzeggen na een verboden wijziging (7:940 lid 4 en 5).* Wijzigt de verzekeraar de voorwaarden om een reden die lid 5 verbiedt, dan gaat de wijziging niet in, maar kan de verzekeringnemer toch opzeggen: lid 4 vraagt alleen dat de verzekeraar wijzigt. Andere lezing: er is niets gewijzigd, dus ook geen recht om op te zeggen.
16. *De vervaldag zelf (7:934).* Op de vervaldag kan de schuldenaar nog de hele dag betalen. Zonder aanmaning (eerste premie) is er daarom pas de dag erna een niet-nakoming, zoals bij 6:83 onder a. Liet hij weten dat hij niet betaalt (6:83 onder c), dan al op de vervaldag.

**Invoer.** Open normen zoals "billijke vergoeding", "redelijke termijn" en "redelijk belang". Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)
open AlgemeneTermijnenwet (verschuif)

/-! ## De vervolgpremie blijft uit (art. 7:934) -/

/-- Een aanmaning van de verzekeraar om de vervolgpremie te betalen (art. 7:934). -/
@[artikel "7:934"]
structure Premieaanmaning where
  mededeling : Verzekeraarsmededeling
  /-- "onder vermelding van de gevolgen van het uitblijven van betaling" -/
  gevolgenVermeld : Bool := true
  /-- De gestelde termijn in dagen, "aanvangende de dag na aanmaning". -/
  termijn : Nat := 14
  deriving DecidableEq, Repr

/-- Art. 7:934: de laatste dag om na deze aanmaning te betalen; `none`: zij telt niet. Zij moet na de vervaldag zijn gedaan, schriftelijk (7:933), met de gevolgen en met ten minste veertien dagen (lezing 1). -/
@[artikel "7:934", artikel "7:933" 1]
def Premieaanmaning.laatsteDag (a : Premieaanmaning) (vervaldag : Dag) : Option Dag :=
  if a.gevolgenVermeld && decide (14 ≤ a.termijn) then (a.mededeling.werktOp.filter (vervaldag < ·)).map fun op => max (op + a.termijn) (verschuif (op + 14)) else none

/-- Art. 7:934: laat dit artikel toe dat het uitblijven van de premie op dag `d` leidt tot beëindiging of schorsing van de verzekering of de dekking? `t`: de premieschuld; `t.opeisbaar` is de vervaldag. Bij de eerste premie stelt dit artikel geen eis. Voor de vervaldag is er geen niet-nakoming, en bij de eerste premie pas de dag erna (lezing 16). Een aanmaning is ook niet nodig als de verzekeraar uit een mededeling van de schuldenaar moest afleiden dat hij niet zou betalen (6:83 onder c). -/
@[artikel "7:934", artikel "6:83"]
def art7_934_magStoppen (t : Tekortkoming) (vervolgpremie : Bool) (aanmaningen : List Premieaanmaning) (d : Dag) : Bool :=
  decide (t.opeisbaar ≤ d) && t.openstaand d && ((!vervolgpremie && decide (t.opeisbaar < d)) || t.gronden.any (fun g => match g with | .mededeling ontvangen => decide (ontvangen ≤ d) | _ => false) || aanmaningen.any fun a => (a.laatsteDag t.opeisbaar).any (· < d))

vereist Zorgverzekeringswet art "8" lid 3 voor art7_934_magStoppen omdat "bij een zorgverzekering geldt 7:934 ook voor de eerste premie"

/-- **De dekking stopt niet op de vervaldag, maar pas vijftien dagen na een goede aanmaning.** Vervaldag 1 juni 2026, aanmaning ontvangen op 8 juni: betalen kan tot en met 22 juni. Kwam zij op zaterdag 6 juni, dan ook, want 20 juni is een zaterdag. Te vroeg aanmanen, bellen, dertien dagen geven of de gevolgen verzwijgen helpt de verzekeraar niet. -/
theorem art7_934_veertienDagen : let j (n : Nat) := Datum.nr ⟨2026, 6, n⟩; let schuld : Tekortkoming := { opeisbaar := j 1 }; let na (a : Premieaanmaning) (d : Dag) := art7_934_magStoppen schuld true [a] d; let brief (n : Nat) : Premieaanmaning := { mededeling := .brief (j n) }
    na (brief 8) (j 22) = false ∧ na (brief 8) (j 23) = true ∧ na (brief 6) (j 22) = false ∧ na (brief 6) (j 23) = true ∧ na (brief 1) (j 30) = false ∧ na (brief 2) (j 30) = true ∧
    na { brief 8 with termijn := 13 } (j 30) = false ∧ na { brief 8 with termijn := 20 } (j 28) = false ∧ na { brief 8 with termijn := 20 } (j 29) = true ∧ na { brief 8 with gevolgenVermeld := false } (j 30) = false ∧
    na { mededeling := { Verzekeraarsmededeling.brief (j 8) with vorm := .mondeling } } (j 30) = false ∧ art7_934_magStoppen { schuld with nagekomen := some (j 22) } true [brief 8] (j 23) = false := by decide +kernel

/-- **Te laat zijn is niet genoeg om de dekking te verliezen**, ook niet als de schuldenaar volgens 6:83 onder a al in verzuim is. Bij de eerste premie, of als hij zelf laat weten dat hij niet betaalt, is geen aanmaning nodig. -/
theorem art7_934_en_6_83 : let t (g : Verzuimgrond) : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [g] }
    (t (.termijn 10)).inVerzuim 40 = true ∧ art7_934_magStoppen (t (.termijn 10)) true [] 40 = false ∧ art7_934_magStoppen (t (.termijn 10)) false [] 40 = true ∧
    art7_934_magStoppen (t (.mededeling 12)) true [] 12 = true ∧ art7_934_magStoppen (t (.mededeling 12)) true [] 11 = false := by decide +kernel

/-- **Voor de vervaldag verliest niemand zijn dekking**, ook niet wie al liet weten dat hij niet zal betalen, en ook niet bij de eerste premie. Die kan op de vervaldag nog worden betaald: pas de dag erna is er een gevolg, op dezelfde dag als het verzuim van 6:83 onder a. -/
theorem art7_934_nietVoorVervaldag (t : Tekortkoming) (v : Bool) (a : List Premieaanmaning) (d : Dag) (h : d < t.opeisbaar) : art7_934_magStoppen t v a d = false ∧
    ([9, 10].map fun dag => art7_934_magStoppen { opeisbaar := 10, gronden := [.mededeling 5] } true [] dag) = [false, true] ∧ (let eerste : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }; [9, 10, 11].map (art7_934_magStoppen eerste false []) = [false, false, true] ∧ [9, 10, 11].map eerste.inVerzuim = [false, false, true]) := by
  refine ⟨?_, by decide, by decide⟩
  simp [art7_934_magStoppen, Nat.not_le.2 h]

/-! ## Premie verrekenen (art. 7:935) -/

/-- Wat de verzekeraar aan premie en wat daarbij hoort te vorderen heeft (art. 7:935 lid 1). -/
@[artikel "7:935" 1]
structure Premievordering where
  premie : Nat
  /-- De schade wegens vertraging. -/
  vertragingsschade : Nat := 0
  /-- De kosten van art. 6:96 lid 2 onder c: om buiten de rechter betaling te krijgen. -/
  incassokosten : Nat := 0
  /-- Zij betreft dezelfde verzekering als de uitkering. -/
  zelfdeVerzekering : Bool := true
  deriving DecidableEq, Repr

@[artikel "7:935" 1]
def Premievordering.totaal (p : Premievordering) : Nat := p.premie + p.vertragingsschade + p.incassokosten

/-- Art. 7:935 met 6:127: mag de verzekeraar deze premievordering verrekenen met de uitkering? `t`: de vordering tegenover zijn schuld aan de gerechtigde; `zelfdeWederpartij` is waar als de gerechtigde zelf de premie schuldig is, en `afdwingbaar` als de premie opeisbaar is.
Lid 1: ook tegenover wie de premie niet schuldig is, maar alleen voor dezelfde verzekering en niet bij toonder of order. Lid 2: bij aansprakelijkheidsverzekering alleen premie voor dezelfde verzekering, ook tegenover de schuldenaar zelf. Bij herverzekering geldt alleen 6:127. -/
@[artikel "7:935" 1, artikel "7:935" 2, artikel "6:127" 2, artikel "7:927"]
def art7_935_magVerrekenen (v : Verzekering) (t : Tegenvordering) (p : Premievordering) : Bool :=
  if !v.onderTitel then t.magVerrekenen
  else if t.zelfdeWederpartij then t.magVerrekenen && (!v.soort.isAansprakelijkheid || p.zelfdeVerzekering)
  else ({ t with zelfdeWederpartij := true } : Tegenvordering).magVerrekenen && !v.toonderOfOrder && p.zelfdeVerzekering

/-- Art. 7:935 met 6:127 lid 1: wat na verrekening overblijft van de uitkering en van de premievordering. -/
@[artikel "7:935" 1, artikel "7:935" 2, artikel "6:127" 1]
def art7_935_rest (v : Verzekering) (t : Tegenvordering) (p : Premievordering) (verklaard : Bool) (uitkering : Nat) : Nat × Nat :=
  if art7_935_magVerrekenen v t p then art6_127_lid1_rest { t with zelfdeWederpartij := true } verklaard uitkering p.totaal else (uitkering, p.totaal)

/-- **De verzekeraar mag achterstallige premie ook inhouden op de uitkering aan iemand die de premie niet schuldig is**, wat volgens 6:127 niet kan. Maar alleen premie voor deze polis, en niet bij een toonderpolis. Wie zelf de premie schuldig is, kan ook met premie voor andere polissen te maken krijgen, behalve bij een aansprakelijkheidsverzekering. -/
theorem art7_935_wie : let derde : Tegenvordering := { zelfdeWederpartij := false, beantwoordt := true, magBetalen := true, afdwingbaar := true }; let nemer : Tegenvordering := { derde with zelfdeWederpartij := true }
    let eigen : Premievordering := { premie := 500, vertragingsschade := 20, incassokosten := 40 }; let andere : Premievordering := { eigen with zelfdeVerzekering := false }; let wa : Verzekering := { soort := .aansprakelijkheid false }; let toonder : Verzekering := { toonderOfOrder := true }
    derde.magVerrekenen = false ∧ art7_935_rest {} derde eigen true 1000 = (440, 0) ∧ art7_935_rest {} derde eigen false 1000 = (1000, 560) ∧ art7_935_rest {} derde andere true 1000 = (1000, 560) ∧ art7_935_rest toonder derde eigen true 1000 = (1000, 560) ∧
    art7_935_rest {} nemer andere true 1000 = (440, 0) ∧ art7_935_rest toonder nemer eigen true 1000 = (440, 0) ∧ art7_935_rest wa nemer andere true 1000 = (1000, 560) ∧ art7_935_rest wa nemer eigen true 1000 = (440, 0) ∧ art7_935_rest wa derde eigen true 1000 = (440, 0) ∧
    art7_935_rest {} { derde with afdwingbaar := false } eigen true 1000 = (1000, 560) := by decide

/-- **Bij herverzekering gelden voor verrekening de gewone regels van 6:127**, welke premie het ook is en ook bij aansprakelijkheid. Tegenover wie de premie niet schuldig is, kan het dan niet. -/
theorem art7_935_en_927 (v : Verzekering) (t : Tegenvordering) (p : Premievordering) (h : v.herverzekering = true) : art7_935_magVerrekenen v t p = t.magVerrekenen ∧ (t.zelfdeWederpartij = false → art7_935_magVerrekenen v t p = false) := by
  constructor
  · simp [art7_935_magVerrekenen, Verzekering.onderTitel, h]
  · intro hz; simp [art7_935_magVerrekenen, Verzekering.onderTitel, h, Tegenvordering.magVerrekenen, hz]

/-! ## De tussenpersoon (art. 7:936 en 7:937) -/

/-- Een bedrag aan premie of kosten (art. 7:936 lid 1). -/
@[artikel "7:936" 1]
structure Premiepost where
  bedrag : Nat
  /-- Het is "voor rekening van de tussenpersoon … gekomen": hij schoot het voor of werd ervoor belast. -/
  voorRekeningTussenpersoon : Bool := true
  /-- De verzekeringnemer betaalde het aan de tussenpersoon. -/
  aanTussenpersoonVoldaan : Bool := false
  deriving DecidableEq, Repr

/-- De premie en kosten van één verzekering met een tussenpersoon (art. 7:936 lid 1). -/
@[artikel "7:936" 1]
structure Premierekening where
  /-- De tussenpersoon heeft zich tegenover de verzekeraar "tot betaling van premie en kosten als eigen schuld verbonden". -/
  eigenSchuld : Bool := true
  posten : List Premiepost := []
  deriving DecidableEq, Repr

/-- Art. 7:936 lid 1, eerste zin: voor hoeveel is de verzekeringnemer tegenover de verzekeraar gekweten? -/
@[artikel "7:936" 1]
def Premierekening.gekweten (r : Premierekening) : Nat := if r.eigenSchuld then ((r.posten.filter fun p => p.voorRekeningTussenpersoon || p.aanTussenpersoonVoldaan).map (·.bedrag)).sum else 0

/-- Art. 7:936 lid 1, tweede zin: wat de tussenpersoon van de verzekeringnemer heeft te vorderen (lezing 2). -/
@[artikel "7:936" 1]
def Premierekening.teVorderen (r : Premierekening) : Nat := if r.eigenSchuld then ((r.posten.filter fun p => p.voorRekeningTussenpersoon && !p.aanTussenpersoonVoldaan).map (·.bedrag)).sum else 0

/-- **Wie de premie aan zijn tussenpersoon betaalt, hoeft niet bang te zijn dat die haar niet doorbetaalt**, als de tussenpersoon zelf voor de premie instaat. Schoot die haar voor, dan is de verzekeringnemer haar aan hem schuldig in plaats van aan de verzekeraar. -/
theorem art7_936_lid1_gekweten : let posten : List Premiepost := [{ bedrag := 100 }, { bedrag := 20, aanTussenpersoonVoldaan := true }, { bedrag := 3, voorRekeningTussenpersoon := false, aanTussenpersoonVoldaan := true }, { bedrag := 4000, voorRekeningTussenpersoon := false }]
    ({ posten := posten } : Premierekening).gekweten = 123 ∧ ({ posten := posten } : Premierekening).teVorderen = 100 ∧ ({ eigenSchuld := false, posten := posten } : Premierekening).gekweten = 0 ∧ ({ eigenSchuld := false, posten := posten } : Premierekening).teVorderen = 0 := by decide

/-- Een andere verzekering waarvoor de tussenpersoon nog premie tegoed heeft (art. 7:936 lid 2, tweede zin). -/
@[artikel "7:936" 2]
structure AnderePolis where
  rekening : Premierekening
  zelfdeNemer : Bool := true
  zelfdeTussenpersoon : Bool := true
  deriving DecidableEq, Repr

/-- Een verschuldigde uitkering waarbij een tussenpersoon is betrokken (art. 7:936 lid 2, 4 en 5). -/
@[artikel "7:936" 2, artikel "7:936" 4, artikel "7:936" 5]
structure Tussenpersoonszaak where
  verzekering : Verzekering := {}
  rekening : Premierekening
  /-- De verzekeringnemer is zelf krachtens de verzekering tot de uitkering gerechtigd. -/
  nemerGerechtigd : Bool := true
  anderePolissen : List AnderePolis := []
  /-- Lid 5 onder a: op het recht op uitkering rust een pandrecht als bedoeld in art. 3:229. -/
  pandrecht : Bool := false
  /-- Lid 5 onder a: er rust een voorrecht op als bedoeld in art. 3:283. -/
  voorrecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:936 lid 4: missen de leden 2 en 3 toepassing? Bij toonder of order als de verzekeringnemer niet gerechtigd is, en bij verplichte aansprakelijkheidsverzekering. Bij herverzekering geldt het hele artikel niet. -/
@[artikel "7:936" 4, artikel "7:927"]
def Tussenpersoonszaak.uitgezonderd (z : Tussenpersoonszaak) : Bool := !z.verzekering.onderTitel || (z.verzekering.toonderOfOrder && !z.nemerGerechtigd) || z.verzekering.soort == .aansprakelijkheid true

/-- Art. 7:936 lid 2, tweede zin, en lid 5: tellen ook de andere verzekeringen van deze verzekeringnemer mee? -/
@[artikel "7:936" 2, artikel "7:936" 5]
def Tussenpersoonszaak.ookAndere (z : Tussenpersoonszaak) : Bool := z.nemerGerechtigd && !z.pandrecht && !z.voorrecht && z.verzekering.soort != .aansprakelijkheid false

/-- Art. 7:936 lid 2, 4 en 5: tot welk bedrag de tussenpersoon aanspraak heeft op de uitkering. -/
@[artikel "7:936" 2, artikel "7:936" 4, artikel "7:936" 5]
def Tussenpersoonszaak.aanspraak (z : Tussenpersoonszaak) : Nat :=
  if z.uitgezonderd then 0 else z.rekening.teVorderen + if z.ookAndere then ((z.anderePolissen.filter fun p => p.zelfdeNemer && p.zelfdeTussenpersoon).map (·.rekening.teVorderen)).sum else 0

/-- Art. 7:936 lid 2: wat de verzekeraar van de uitkering aan de tussenpersoon afdraagt. Alleen "desverlangd", en "ongeacht rechten van derden". -/
@[artikel "7:936" 2]
def Tussenpersoonszaak.afdracht (z : Tussenpersoonszaak) (verlangd : Bool) (uitkering : Nat) : Nat := if verlangd then min uitkering z.aanspraak else 0

/-- Art. 7:936 lid 6: wat de tussenpersoon kan verrekenen als hij de uitkering namens de gerechtigde ontvangt: zijn vergoeding, tot het bedrag van zijn aanspraken volgens de leden 2, 4 en 5. -/
@[artikel "7:936" 6]
def Tussenpersoonszaak.magInhouden (z : Tussenpersoonszaak) (namensGerechtigde : Bool) (ontvangen : Nat) : Nat := if namensGerechtigde then min ontvangen z.aanspraak else 0

/-- **Van de uitkering gaat eerst de voorgeschoten premie naar de tussenpersoon, ook die voor andere polissen van dezelfde klant.** Die andere polissen tellen niet mee als een ander de uitkering krijgt, als er pand of een voorrecht op rust, of bij een aansprakelijkheidsverzekering. Bij een verplichte aansprakelijkheidsverzekering, zoals lid 4 die noemt, krijgt hij niets, en bij een toonderpolis alleen als de verzekeringnemer zelf gerechtigd is. -/
theorem art7_936_lid2_4_5_aanspraak : let r (n : Nat) : Premierekening := { posten := [{ bedrag := n }] }; let z : Tussenpersoonszaak := { rekening := r 100, anderePolissen := [{ rekening := r 20 }, { rekening := r 3000, zelfdeNemer := false }, { rekening := r 3000, zelfdeTussenpersoon := false }] }
    z.aanspraak = 120 ∧ { z with nemerGerechtigd := false }.aanspraak = 100 ∧ { z with pandrecht := true }.aanspraak = 100 ∧ { z with voorrecht := true }.aanspraak = 100 ∧
    { z with verzekering := { soort := .aansprakelijkheid false } }.aanspraak = 100 ∧ { z with verzekering := { soort := .aansprakelijkheid true } }.aanspraak = 0 ∧
    { z with verzekering := { toonderOfOrder := true } }.aanspraak = 120 ∧ { z with verzekering := { toonderOfOrder := true }, nemerGerechtigd := false }.aanspraak = 0 ∧
    z.afdracht true 1000 = 120 ∧ z.afdracht true 50 = 50 ∧ z.afdracht false 1000 = 0 ∧ z.magInhouden true 1000 = 120 ∧ z.magInhouden true 50 = 50 ∧ z.magInhouden false 1000 = 0 := by decide

/-- **Het recht op afdracht dat art. 3:287 lid 2 laat voorgaan, is dit recht**: bij een aansprakelijkheidsverzekering kan de tussenpersoon het aan het slachtoffer tegenwerpen precies als hij het volgens 7:936 heeft. Dus niet als de verzekering verplicht is, en niet bij een polis aan toonder of order waarvan een ander dan de verzekeringnemer de uitkering krijgt. -/
theorem art7_936_en_3_287 (verplicht toonder nemerGerechtigd : Bool) (n : Nat) : let z : Tussenpersoonszaak := { verzekering := { soort := .aansprakelijkheid verplicht, toonderOfOrder := toonder }, rekening := { posten := [{ bedrag := n + 1 }] }, nemerGerechtigd := nemerGerechtigd }
    (Polisrecht.afdrachtTussenpersoon verplicht (toonder && !nemerGerechtigd)).tegenwerpbaar = decide (0 < z.aanspraak) := by
  cases verplicht <;> cases toonder <;> cases nemerGerechtigd <;> simp [Polisrecht.tegenwerpbaar, Tussenpersoonszaak.aanspraak, Tussenpersoonszaak.uitgezonderd, Tussenpersoonszaak.ookAndere, Premierekening.teVorderen, Verzekering.onderTitel]

/-- **Brandt het huis af, dan komt de bank pas na de tussenpersoon**, maar alleen voor de premie van deze polis: het pandrecht van 3:229 houdt de premie van andere polissen tegen (lid 5 onder a). -/
theorem art7_936_en_3_229 : let r (n : Nat) : Premierekening := { posten := [{ bedrag := n }] }; let z : Tussenpersoonszaak := { rekening := r 100, anderePolissen := [{ rekening := r 20 }], pandrecht := true }
    z.afdracht true 1000 = 100 ∧ art3_229_uitkering (1000 - z.afdracht true 1000) 5000 0 = (900, 0) := by decide

/-- Het verzoek aan de tussenpersoon om op te geven wat hij te vorderen heeft, en wat daarop volgde (art. 7:936 lid 3). -/
@[artikel "7:936" 3]
structure Afdrachtverzoek where
  verzoek : Verzekeraarsmededeling
  /-- De dag waarop de tussenpersoon een bedrag opgaf, en het bedrag. -/
  opgave : Option (Dag × Nat) := none
  /-- Wat de verzekeraar daarvan aan hem afdroeg. -/
  afgedragen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:936 lid 3: hoeveel staat het de verzekeraar vrij op dag `op` aan een ander dan de tussenpersoon uit te keren? Binnen tien dagen kan de tussenpersoon een bedrag opgeven (lezing 3); dat moet eerst naar hem. Een opgave die op dag `op` nog niet is gedaan, telt niet. Geldt lid 3 niet (lid 4), of stond de tussenpersoon niet zelf voor de premie in, dan alles. -/
@[artikel "7:936" 3, artikel "7:936" 4, artikel "7:933" 1]
def Tussenpersoonszaak.vrijVoorAnder (z : Tussenpersoonszaak) (o : Option Afdrachtverzoek) (uitkering : Nat) (op : Dag) : Nat :=
  if z.uitgezonderd || !z.rekening.eigenSchuld then uitkering
  else match o.bind fun o => o.verzoek.werktOp.map fun d => (o, verschuif (d + 10)) with
    | none => 0
    | some (o, uiterlijk) => match o.opgave.filter (fun g => decide (g.1 ≤ uiterlijk) && decide (g.1 ≤ op)) with
      | some (_, bedrag) => if min uitkering bedrag ≤ o.afgedragen then uitkering - o.afgedragen else 0
      | none => if uiterlijk < op then uitkering else 0

/-- **De verzekeraar vraagt eerst de tussenpersoon, en wacht tien dagen.** Gevraagd op maandag 1 juni 2026: de tussenpersoon heeft tot en met 11 juni. Zwijgt hij, dan mag de hele uitkering vanaf 12 juni naar de klant. Geeft hij € 1 op, dan moet die eerst zijn afgedragen. Zonder verzoek mag er niets naar de klant. -/
theorem art7_936_lid3_opgave : let j (n : Nat) := Datum.nr ⟨2026, 6, n⟩; let z : Tussenpersoonszaak := { rekening := { posten := [{ bedrag := 100 }] } }; let o : Afdrachtverzoek := { verzoek := .brief (j 1) }; let vrij (o : Afdrachtverzoek) (n : Nat) := z.vrijVoorAnder (some o) 1000 (j n)
    vrij o 11 = 0 ∧ vrij o 12 = 1000 ∧ vrij { o with opgave := some (j 11, 100) } 12 = 0 ∧ vrij { o with opgave := some (j 12, 100) } 12 = 1000 ∧ vrij { o with opgave := some (j 5, 100), afgedragen := 100 } 5 = 900 ∧ vrij { o with opgave := some (j 5, 100), afgedragen := 99 } 30 = 0 ∧
    vrij { o with opgave := some (j 5, 1500), afgedragen := 1000 } 5 = 0 ∧ z.vrijVoorAnder none 1000 (j 30) = 0 ∧ vrij { verzoek := .brief (j 3) } 15 = 0 ∧ vrij { verzoek := .brief (j 3) } 16 = 1000 ∧
    { z with verzekering := { soort := .aansprakelijkheid true } }.vrijVoorAnder none 1000 (j 1) = 1000 ∧ { z with rekening := { z.rekening with eigenSchuld := false } }.vrijVoorAnder none 1000 (j 1) = 1000 := by decide +kernel

/-- **Een opgave van later kan nu nog niet tellen.** Geeft de tussenpersoon op 9 juni een bedrag op, dan is op 5 juni nog niets vrij, ook niet als hij al iets kreeg; op 9 juni wel. -/
theorem art7_936_lid3_latereOpgave : let j (n : Nat) := Datum.nr ⟨2026, 6, n⟩; let z : Tussenpersoonszaak := { rekening := { posten := [{ bedrag := 100 }] } }; let o : Afdrachtverzoek := { verzoek := .brief (j 1), opgave := some (j 9, 100), afgedragen := 100 }
    [5, 8, 9].map (fun n => z.vrijVoorAnder (some o) 1000 (j n)) = [0, 0, 900] := by decide +kernel

/-- **Bij herverzekering heeft de tussenpersoon deze rechten niet**: de herverzekeraar hoeft hem niets af te dragen en kan meteen alles aan de ander uitkeren. -/
theorem art7_936_en_927 (z : Tussenpersoonszaak) (o : Option Afdrachtverzoek) (u : Nat) (d : Dag) (h : z.verzekering.herverzekering = true) : z.aanspraak = 0 ∧ z.vrijVoorAnder o u d = u := by
  have hu : z.uitgezonderd = true := by simp [Tussenpersoonszaak.uitgezonderd, Verzekering.onderTitel, h]
  simp [Tussenpersoonszaak.aanspraak, Tussenpersoonszaak.vrijVoorAnder, hu]

/-- Art. 7:937: voor hoeveel is de verzekeraar die aan de tussenpersoon betaalde, tegenover de gerechtigde gekweten? Voor wat de gerechtigde daarvan kreeg, en in ieder geval voor zover hij door de betaling is gebaat. -/
@[artikel "7:937"]
def art7_937_gekweten (verschuldigd voldaanAanGerechtigde gebaat : Nat) : Nat := min verschuldigd (max voldaanAanGerechtigde gebaat)

/-- **Gaat de tussenpersoon er met de uitkering vandoor, dan moet de verzekeraar nog een keer betalen.** Was de gerechtigde er wel mee gebaat, bijvoorbeeld omdat zijn premieschuld ermee is betaald, dan in zoverre niet. Voor de verzekeraar is dit nooit slechter dan de gewone regel voor betaling aan een onbevoegde (6:32), hoeveel de gerechtigde ook kreeg, en gelijk als die niets kreeg. -/
theorem art7_937_en_6_32 (u v g : Nat) : art7_937_gekweten u 0 0 = 0 ∧ art7_937_gekweten 1000 700 100 = 700 ∧ art7_937_gekweten 1000 0 100 = 100 ∧ art7_937_gekweten 1000 1500 0 = 1000 ∧
    art6_32_bevrijd false u g ≤ art7_937_gekweten u v g ∧ art7_937_gekweten u 0 g = art6_32_bevrijd false u g := by
  refine ⟨?_, by decide, by decide, by decide, ?_, ?_⟩ <;> simp only [art7_937_gekweten, art6_32_bevrijd, Bool.false_eq_true, ite_false] <;> omega

/-! ## Geen risico, geen premie (art. 7:938 en 7:939) -/

/-- Een verzekeringsjaar, of een deel daarvan, met de premie (art. 7:938 lid 1). -/
@[artikel "7:938" 1]
structure Verzekeringsjaar where
  begin_ : Dag
  einde : Dag
  premie : Nat
  deriving DecidableEq, Repr

/-- "een vol verzekeringsjaar": het eindigt niet voor de laatste dag van een jaar dat met `begin_` begint. -/
@[artikel "7:938" 1]
def Verzekeringsjaar.vol (j : Verzekeringsjaar) : Bool := decide (termijnEinde (j.begin_ - 1) 1 ≤ j.einde)

/-- **Een jaar dat op 29 februari begint, is pas vol op 28 februari**, en een jaar dat op 1 maart 2023 begint op 29 februari 2024. -/
theorem verzekeringsjaar_schrikkel : let vol (b e : Datum) := Verzekeringsjaar.vol ⟨b.nr, e.nr, 0⟩
    vol ⟨2024, 2, 29⟩ ⟨2025, 2, 27⟩ = false ∧ vol ⟨2024, 2, 29⟩ ⟨2025, 2, 28⟩ = true ∧ vol ⟨2023, 3, 1⟩ ⟨2024, 2, 28⟩ = false ∧ vol ⟨2023, 3, 1⟩ ⟨2024, 2, 29⟩ = true ∧ vol ⟨2025, 1, 1⟩ ⟨2025, 12, 30⟩ = false ∧ vol ⟨2025, 1, 1⟩ ⟨2025, 12, 31⟩ = true := by decide +kernel

/-- De verzekerde zaken of hoeveelheid, verdeeld naar het risico dat is gelopen (art. 7:938 lid 3). Is alles gelijk, dan is er één deel. -/
@[artikel "7:938" 3]
structure Verzekeringsdeel where
  risico : Verzekeringsrisico := {}
  jaren : List Verzekeringsjaar := []
  deriving DecidableEq, Repr

/-- Art. 7:938 lid 1: over dit jaar is geen premie verschuldigd omdat het vol is en er geen risico is gelopen. -/
@[artikel "7:938" 1]
def Verzekeringsdeel.leegJaar (d : Verzekeringsdeel) (j : Verzekeringsjaar) : Bool := j.vol && !d.risico.gelopenIn j.begin_ j.einde

/-- Art. 7:938 lid 1: de premie voor één deel. `opzet`: de verzekeringnemer of de derde van art. 7:928 lid 2 of 3 wilde de verzekeraar misleiden; dan blijft alle premie verschuldigd (lezing 4). Anders niets als er in het geheel geen risico was, en niets over een vol jaar zonder risico. -/
@[artikel "7:938" 1]
def Verzekeringsdeel.premie (d : Verzekeringsdeel) (opzet : Bool) : Nat :=
  ((d.jaren.filter fun j => opzet || (d.risico.gelopenVan.isSome && !d.leegJaar j)).map (·.premie)).sum

/-- Art. 7:938 lid 1 en 3: (de verschuldigde premie, de vergoeding van kosten). De vrijstelling geldt per deel "voor zover geen risico is gelopen". Vervalt er premie, dan heeft de verzekeraar recht op een billijke vergoeding van zijn kosten. -/
@[artikel "7:938" 1, artikel "7:938" 3]
def art7_938_verschuldigd (delen : List Verzekeringsdeel) (opzet : Bool) (billijkeKosten : Nat) : Nat × Nat :=
  let premie := (delen.map (·.premie opzet)).sum
  (premie, if premie < (delen.map (·.premie true)).sum then billijkeKosten else 0)

/-- **Voer de boot het hele jaar niet, dan kost dat jaar geen premie, maar een half jaar stilliggen wel.** Is er nooit risico gelopen, dan vervalt ook de premie over een gebroken jaar. Waren er twee boten verzekerd en voer er één, dan vervalt alleen de premie voor de andere. Wie de verzekeraar wilde misleiden, betaalt alles. -/
theorem art7_938_geenRisico : let d (j m g : Nat) := Datum.nr ⟨j, m, g⟩
    let jaren : List Verzekeringsjaar := [⟨d 2025 1 1, d 2025 12 31, 100⟩, ⟨d 2026 1 1, d 2026 12 31, 20⟩, ⟨d 2027 1 1, d 2027 6 30, 3⟩]; let deel (r : Verzekeringsrisico) : Verzekeringsdeel := { risico := r, jaren := jaren }
    let gevaren : Verzekeringsrisico := { gelopenVan := some (d 2025 5 1), gelopenTot := some (d 2025 9 1) }
    art7_938_verschuldigd [deel gevaren] false 7 = (103, 7) ∧ art7_938_verschuldigd [deel {}] false 7 = (0, 7) ∧ art7_938_verschuldigd [deel {}] true 7 = (123, 0) ∧ art7_938_verschuldigd [deel gevaren, deel {}] false 7 = (103, 7) ∧
    art7_938_verschuldigd [deel { gelopenVan := some (d 2025 1 1) }] false 7 = (123, 0) := by decide +kernel

/-- Art. 7:940 lid 5: steunt het beëindigen of wijzigen door de verzekeraar op verzwaring van het gezondheidsrisico die is gelegen in de persoon van degene die de verzekering betreft? Bij een persoonsverzekering kan dat niet. -/
@[artikel "7:940" 5, artikel "7:927"]
def art7_940_lid5_verboden (v : Verzekering) (wegensVerzwaringGezondheidsrisico inDePersoon : Bool) : Bool := v.onderTitel && v.persoonsverzekering && wegensVerzwaringGezondheidsrisico && inDePersoon

/-- Art. 7:938 lid 2 en 3: de eerste dag waarop de verzekering (voor dit deel) niet meer geldt, als een partij haar op dag `op` opzegt na het jaar `j`; `none`: deze opzegging heeft geen gevolg. Het jaar was vol en zonder risico, er is opgezegd binnen een maand na afloop, en tussen het begin van het nieuwe jaar en de opzegging is geen risico gelopen (lezing 5). De verzekeraar kan ook langs deze weg niet opzeggen om een reden die art. 7:940 lid 5 verbiedt. -/
@[artikel "7:938" 2, artikel "7:938" 3, artikel "7:940" 5, artikel "7:927"]
def Verzekeringsdeel.opzeggingNaLeegJaar (d : Verzekeringsdeel) (j : Verzekeringsjaar) (op : Dag) (v : Verzekering := {}) (doorVerzekeraar wegensGezondheid : Bool := false) (inDePersoon : Bool := true) : Option Dag :=
  if v.onderTitel && !(doorVerzekeraar && art7_940_lid5_verboden v wegensGezondheid inDePersoon) && d.leegJaar j && decide (j.einde < op) && decide (op ≤ verschuif (termijnEindeMaanden j.einde 1)) && !d.risico.gelopenIn (j.einde + 1) op then some (j.einde + 1) else none

/-- **Na een leeg jaar kan ieder nog een maand lang met terugwerking tot 1 januari van de verzekering af.** Het jaar 2025 was leeg: opzeggen kan tot en met maandag 2 februari 2026, want 31 januari is een zaterdag. Voer de boot in januari al, dan heeft de opzegging geen gevolg. -/
theorem art7_938_lid2_maand : let d (j m g : Nat) := Datum.nr ⟨j, m, g⟩; let jaar : Verzekeringsjaar := ⟨d 2025 1 1, d 2025 12 31, 100⟩; let deel (r : Verzekeringsrisico) : Verzekeringsdeel := { risico := r, jaren := [jaar] }
    (deel {}).opzeggingNaLeegJaar jaar (d 2026 2 2) = some (d 2026 1 1) ∧ (deel {}).opzeggingNaLeegJaar jaar (d 2026 2 3) = none ∧ (deel {}).opzeggingNaLeegJaar jaar (d 2025 12 31) = none ∧ (deel {}).opzeggingNaLeegJaar jaar (d 2026 1 1) = some (d 2026 1 1) ∧
    (deel { gelopenVan := some (d 2026 1 10) }).opzeggingNaLeegJaar jaar (d 2026 1 10) = none ∧ (deel { gelopenVan := some (d 2026 1 10) }).opzeggingNaLeegJaar jaar (d 2026 1 9) = some (d 2026 1 1) ∧ (deel { gelopenVan := some (d 2025 5 1), gelopenTot := some (d 2025 5 1) }).opzeggingNaLeegJaar jaar (d 2026 1 9) = none ∧
    (deel {}).opzeggingNaLeegJaar { jaar with begin_ := d 2025 1 2 } (d 2026 1 9) = none ∧ (deel { gelopenVan := some (d 2026 1 1), gelopenTot := some (d 2026 1 1) }).opzeggingNaLeegJaar jaar (d 2026 1 9) = none := by decide +kernel

/-- **Een leeg jaar geeft de verzekeraar geen uitweg als iemand ziek is geworden** (7:940 lid 5). De verzekeringnemer kan wel weg, en de verzekeraar om een andere reden ook. Bij herverzekering geeft dit lid niemand een recht. Was het jaar op 28 februari om, dan kan het tot en met 31 maart (lezing 12). -/
theorem art7_938_lid2_ziek : let d (j m g : Nat) := Datum.nr ⟨j, m, g⟩; let jaar : Verzekeringsjaar := ⟨d 2025 3 1, d 2026 2 28, 100⟩; let g : Verzekering := { levenOfGezondheid := true }; let z (v : Verzekering) (verzekeraar ziek persoon : Bool) := ({} : Verzekeringsdeel).opzeggingNaLeegJaar jaar (d 2026 3 31) v verzekeraar ziek persoon
    z g true true true = none ∧ z g false true true = some (d 2026 3 1) ∧ z g true false true = some (d 2026 3 1) ∧ z g true true false = some (d 2026 3 1) ∧ z {} true true true = some (d 2026 3 1) ∧ z { herverzekering := true } false false true = none ∧
    ({} : Verzekeringsdeel).opzeggingNaLeegJaar jaar (d 2026 4 1) = none := by decide +kernel

/-- Art. 7:939: wat van de lopende premie verschuldigd blijft na een tussentijdse opzegging. `vermindering`: wat billijk is. Niet bij opzegging "wegens opzet de verzekeraar te misleiden". -/
@[artikel "7:939"]
def art7_939_lopendePremie (tussentijds wegensOpzet : Bool) (premie vermindering : Nat) : Nat := if tussentijds && !wegensOpzet then premie - vermindering else premie

/-- **Zegt de verzekeraar op omdat hij nooit had verzekerd, dan gaat er premie af; zegt hij op wegens opzet, dan niet** (7:929 lid 2). Opzeggen tegen het einde van de periode verandert niets aan de premie. -/
theorem art7_939_en_929 (o : Bool) : let premie (g : Verzwijgingsgrond) := art7_939_lopendePremie true (g == .opzetNemer) 1200 500
    premie .zouNietSluiten = 700 ∧ premie .opzetNemer = 1200 ∧ art7_939_lopendePremie false o 1200 500 = 1200 := by cases o <;> decide

/-! ## Opzeggen (art. 7:940) -/

/-- Een opzegging door de verzekeringnemer (art. 7:940 lid 6). -/
@[artikel "7:940" 6]
structure Nemersopzegging where
  bezorging : Bezorging
  vorm : Verklaringsvorm := .schriftelijk
  /-- Wat de overeenkomst over de vorm eist. -/
  bedongenVorm : Vormeis := .geen
  /-- Langs elektronische weg. -/
  elektronisch : Bool := false
  /-- Zij voldoet aan de regels die bij algemene maatregel van bestuur over de verzending zijn gesteld. -/
  volgensRegels : Bool := true
  deriving DecidableEq, Repr

/-- Wie opzegt. -/
@[artikel "7:940" 1, artikel "7:940" 2, artikel "7:940" 3]
inductive Verzekeringsopzegger where
  | verzekeraar (m : Verzekeraarsmededeling)
  | nemer (o : Nemersopzegging)
  deriving DecidableEq, Repr

/-- Art. 7:940 lid 6 met 3:37 en 7:933: de dag waarop de opzegging werkt. De verzekeringnemer kan "steeds langs elektronische weg opzeggen", ook als iets anders is bedongen; de verzekeraar moet het schriftelijk doen. -/
@[artikel "7:940" 6, artikel "7:933" 1, artikel "3:37" 1, artikel "3:37" 3]
def Verzekeringsopzegger.werktOp : Verzekeringsopzegger → Option Dag
  | .verzekeraar m => m.werktOp
  | .nemer o => if (if o.elektronisch then o.volgensRegels else o.vorm.voldoetAan o.bedongenVorm) then o.bezorging.werktOp else none

@[artikel "7:940" 2]
def Verzekeringsopzegger.isVerzekeraar : Verzekeringsopzegger → Bool
  | .verzekeraar _ => true
  | .nemer _ => false

/-- **Een verzekeraar die alleen opzegging per brief wil, moet een mail toch accepteren.** Zelf moet hij wel schrijven. -/
theorem art7_940_lid6_mail (d : Dag) : let b : Bezorging := { bereikt := some d, zouBereikt := d }; let o : Nemersopzegging := { bezorging := b, bedongenVorm := .schriftelijk false }
    (Verzekeringsopzegger.nemer o).werktOp = some d ∧ (Verzekeringsopzegger.nemer { o with vorm := .mondeling }).werktOp = none ∧ (Verzekeringsopzegger.nemer { o with vorm := .mondeling, elektronisch := true }).werktOp = some d ∧
    (Verzekeringsopzegger.nemer { o with elektronisch := true, volgensRegels := false }).werktOp = none ∧ (Verzekeringsopzegger.verzekeraar { bezorging := b, vorm := .mondeling }).werktOp = none := by
  simp [Verzekeringsopzegger.werktOp, Verklaringsvorm.voldoetAan, Verklaringsvorm.voldoet, Bezorging.werktOp, Verzekeraarsmededeling.werktOp]

/-- Art. 7:940 lid 1, 2 en 3: is op dag `op` opgezegd met een termijn van twee maanden tegen `tegen`, de laatste dag van de verzekering (lezing 6)? -/
@[artikel "7:940" 1, artikel "7:940" 2, artikel "7:940" 3]
def art7_940_tweeMaanden (op tegen : Dag) : Bool := decide (maandenLater op 2 ≤ tegen)

/-- De afspraak over tussentijds opzeggen, en wat er speelt (art. 7:940 lid 3). -/
@[artikel "7:940" 3]
structure Tussentijds where
  /-- De verzekeraar heeft de bevoegdheid bedongen. -/
  bedongenDoorVerzekeraar : Bool := true
  /-- De verzekeringnemer heeft zelf een recht bedongen om tussentijds op te zeggen, met een termijn van zoveel dagen. -/
  termijnBedongenDoorNemer : Option Nat := none
  /-- Jegens de opzegger is gehandeld met het opzet tot misleiding. -/
  opzetJegensOpzegger : Bool := false
  /-- De verzekering dekt schade door risico's als bedoeld in art. 3:38 van de Wet op het financieel toezicht. -/
  dektRisico3_38 : Bool := false
  /-- Zo'n risico heeft zich verwezenlijkt. -/
  verwezenlijkt : Bool := false
  /-- Er is een dreiging dat zo'n risico ophanden is. -/
  dreigt : Bool := false
  /-- De verzekeraar zegt op een in de overeenkomst vermelde grond op. -/
  grondVermeld : Bool := true
  /-- Die grond is van dien aard dat gebondenheid niet meer van de verzekeraar kan worden gevergd. -/
  nietTeVergen : Bool := true
  deriving DecidableEq, Repr

vereist WetOpHetFinancieelToezicht art "3:38" voor Tussentijds omdat "art. 7:940 lid 3: welke risico's een termijn van zeven dagen geven"

/-- Art. 7:940 lid 3, tweede en derde zin: de termijn bij tussentijds opzeggen: twee maanden; zeven dagen als een risico van art. 3:38 Wft zich verwezenlijkt of dreigt; geen bij opzet jegens de opzegger. -/
@[artikel "7:940" 3]
def Tussentijds.termijnInAcht (t : Tussentijds) (op tegen : Dag) : Bool :=
  if t.opzetJegensOpzegger then decide (op ≤ tegen)
  else art7_940_tweeMaanden op tegen || (t.dektRisico3_38 && (t.verwezenlijkt || t.dreigt) && decide (op + 7 ≤ tegen))

/-- Langs welke weg wordt opgezegd (art. 7:940 lid 1 tot en met 3). -/
@[artikel "7:940" 1, artikel "7:940" 2, artikel "7:940" 3]
inductive Verzekeringsopzegweg where
  /-- Lid 1: tegen `einde`, de laatste dag van een verzekeringsperiode, om verlenging te verhinderen. -/
  | eindePeriode (einde : Dag)
  /-- Lid 2: tegen het einde van het `n`-de vijfde jaar van een periode van `begin_` tot en met `einde`, aangegaan of verlengd. -/
  | vijfdeJaar (begin_ einde : Dag) (n : Nat)
  /-- Lid 3. -/
  | tussentijds (t : Tussentijds)
  deriving DecidableEq, Repr

/-- Een opzegging van een verzekering. -/
@[artikel "7:940" 1, artikel "7:940" 2, artikel "7:940" 3, artikel "7:940" 5]
structure Verzekeringsopzegging where
  verzekering : Verzekering := {}
  door : Verzekeringsopzegger
  /-- De laatste dag van de verzekering volgens de opzegging. -/
  tegen : Dag
  weg : Verzekeringsopzegweg
  /-- Lid 5: de reden is verzwaring van het gezondheidsrisico. -/
  wegensGezondheid : Bool := false
  /-- Lid 5: die verzwaring is gelegen in de persoon van degene die de verzekering betreft. -/
  inDePersoon : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:940 lid 1, 2, 3 en 5: eindigt de verzekering door deze opzegging op dag `tegen`? Lid 2 geeft de verzekeraar geen recht bij een persoonsverzekering. De verzekeraar kan tussentijds opzeggen als hij dat heeft bedongen en een grond heeft; de verzekeringnemer als de verzekeraar het bedong of hij zelf, en zonder grond (lezing 13). Herverzekering valt buiten dit artikel; daar beslist de overeenkomst. -/
@[artikel "7:940" 1, artikel "7:940" 2, artikel "7:940" 3, artikel "7:940" 5, artikel "7:927"]
def Verzekeringsopzegging.geldig (o : Verzekeringsopzegging) : Bool :=
  let verzekeraar := o.door.isVerzekeraar
  o.verzekering.onderTitel && !(verzekeraar && art7_940_lid5_verboden o.verzekering o.wegensGezondheid o.inDePersoon) && o.door.werktOp.any fun op => match o.weg with
    | .eindePeriode einde => o.tegen == einde && art7_940_tweeMaanden op o.tegen
    | .vijfdeJaar begin_ einde n => decide (termijnEinde (begin_ - 1) 5 < einde) && decide (1 ≤ n) && o.tegen == termijnEinde (begin_ - 1) (5 * n) && decide (o.tegen ≤ einde) && art7_940_tweeMaanden op o.tegen && !(verzekeraar && o.verzekering.persoonsverzekering)
    | .tussentijds t => (t.bedongenDoorVerzekeraar && t.termijnInAcht op o.tegen && (!verzekeraar || (t.grondVermeld && t.nietTeVergen))) || (!verzekeraar && t.termijnBedongenDoorNemer.any fun dagen => decide (op + dagen ≤ o.tegen))

/-- De verzekeringnemer, of de verzekeraar, zegt op met een brief die op dag `d` aankomt. -/
def voorbeeldopzegger (verzekeraar : Bool) (d : Dag) : Verzekeringsopzegger := if verzekeraar then .verzekeraar (.brief d) else .nemer { bezorging := { bereikt := some d, zouBereikt := d } }

/-- **Loopt de polis tot en met 31 december, dan moet de opzegging er uiterlijk op 31 oktober zijn, voor allebei.** Opzeggen tegen een andere dag kan zo niet, en een telefoontje van de verzekeraar is geen opzegging. -/
theorem art7_940_lid1_tweeMaanden : let e := Datum.nr ⟨2026, 12, 31⟩; let o (b : Bool) (d : Datum) : Verzekeringsopzegging := { door := voorbeeldopzegger b d.nr, tegen := e, weg := .eindePeriode e }
    [true, false].all (fun b => (o b ⟨2026, 10, 31⟩).geldig && !(o b ⟨2026, 11, 1⟩).geldig && !({ o b ⟨2026, 1, 1⟩ with tegen := e - 1 } : Verzekeringsopzegging).geldig) = true ∧
    ({ o true ⟨2026, 1, 1⟩ with door := .verzekeraar { Verzekeraarsmededeling.brief (Datum.nr ⟨2026, 1, 1⟩) with vorm := .mondeling } } : Verzekeringsopzegging).geldig = false := by decide +kernel

/-- **Een polis voor twaalf jaar kan na vijf en na tien jaar worden opgezegd; een polis voor precies vijf jaar valt er niet onder.** Bij een persoonsverzekering kan alleen de verzekeringnemer dat. Periode van 1 januari 2020 tot en met 31 december 2031. -/
theorem art7_940_lid2_vijfJaar : let d (j m g : Nat) := Datum.nr ⟨j, m, g⟩; let gezond : Verzekering := { levenOfGezondheid := true }
    let o (v : Verzekering) (b : Bool) (op tegen einde : Dag) (n : Nat) : Bool := ({ verzekering := v, door := voorbeeldopzegger b op, tegen := tegen, weg := .vijfdeJaar (d 2020 1 1) einde n } : Verzekeringsopzegging).geldig
    o {} false (d 2024 10 31) (d 2024 12 31) (d 2031 12 31) 1 = true ∧ o {} true (d 2024 10 31) (d 2024 12 31) (d 2031 12 31) 1 = true ∧ o {} false (d 2024 11 1) (d 2024 12 31) (d 2031 12 31) 1 = false ∧ o {} false (d 2029 10 31) (d 2029 12 31) (d 2031 12 31) 2 = true ∧
    o {} false (d 2025 10 31) (d 2025 12 31) (d 2031 12 31) 1 = false ∧ o gezond false (d 2024 10 31) (d 2024 12 31) (d 2031 12 31) 1 = true ∧ o gezond true (d 2024 10 31) (d 2024 12 31) (d 2031 12 31) 1 = false ∧
    o {} false (d 2024 10 31) (d 2024 12 31) (d 2024 12 31) 1 = false ∧ o {} false (d 2024 10 31) (d 2024 12 31) (d 2025 1 1) 1 = true ∧ o {} false (d 2019 10 31) (d 2019 12 31) (d 2031 12 31) 0 = false ∧
    o {} false (d 2034 10 31) (d 2034 12 31) (d 2031 12 31) 3 = false ∧ o {} false (d 2029 10 31) (d 2029 12 31) (d 2029 12 31) 2 = true := by decide +kernel

/-- **Begint een lange polis op 29 februari 2020, dan is het eerste vijfde jaar op 28 februari 2025 om.** Een polis die zelf op die dag eindigt, duurt niet langer dan vijf jaar. -/
theorem art7_940_lid2_schrikkel : let o (tegen einde : Datum) : Bool := ({ door := voorbeeldopzegger false (Datum.nr ⟨2024, 12, 1⟩), tegen := tegen.nr, weg := .vijfdeJaar (Datum.nr ⟨2020, 2, 29⟩) einde.nr 1 } : Verzekeringsopzegging).geldig
    o ⟨2025, 2, 28⟩ ⟨2031, 12, 31⟩ = true ∧ o ⟨2025, 2, 27⟩ ⟨2031, 12, 31⟩ = false ∧ o ⟨2025, 2, 28⟩ ⟨2025, 2, 28⟩ = false ∧ o ⟨2025, 2, 28⟩ ⟨2025, 3, 1⟩ = true := by decide +kernel

/-- **Bedong alleen de verzekeringnemer een recht om tussentijds op te zeggen, dan heeft hij het**, met de termijn die hij bedong. De verzekeraar krijgt dat recht daardoor niet. -/
theorem art7_940_lid3_eigenRecht : let o (b : Bool) (tegen : Dag) : Bool := ({ door := voorbeeldopzegger b 100, tegen := tegen, weg := .tussentijds { bedongenDoorVerzekeraar := false, termijnBedongenDoorNemer := some 30 } } : Verzekeringsopzegging).geldig
    o false 130 = true ∧ o false 129 = false ∧ o true 130 = false ∧ o true 1000 = false := by decide +kernel

/-- **Bij herverzekering geeft dit artikel niemand een recht om op te zeggen.** -/
theorem art7_940_en_927 (o : Verzekeringsopzegging) (h : o.verzekering.herverzekering = true) : o.geldig = false := by simp [Verzekeringsopzegging.geldig, Verzekering.onderTitel, h]

/-- **Kan de verzekeraar tussentijds weg, dan kan de klant het ook, en die hoeft geen reden te geven.** De verzekeraar moet een grond hebben die in de polis staat en zwaar genoeg is. De termijn is twee maanden, bij de risico's van art. 3:38 Wft zeven dagen, en wie is misleid kan meteen weg. -/
theorem art7_940_lid3_tussentijds : let mrt (n : Nat) := Datum.nr ⟨2026, 3, n⟩; let g (b : Bool) (t : Tussentijds) (tegen : Dag) : Bool := ({ door := voorbeeldopzegger b (mrt 10), tegen := tegen, weg := .tussentijds t } : Verzekeringsopzegging).geldig; let mei := Datum.nr ⟨2026, 5, 10⟩
    [true, false].all (fun b => g b {} mei && !g b {} (mei - 1) && !g b { bedongenDoorVerzekeraar := false } mei && g b { opzetJegensOpzegger := true } (mrt 10) && !g b { opzetJegensOpzegger := true } (mrt 9) &&
      g b { dektRisico3_38 := true, dreigt := true } (mrt 17) && g b { dektRisico3_38 := true, verwezenlijkt := true } (mrt 17) && !g b { dektRisico3_38 := true, dreigt := true } (mrt 16) && !g b { dektRisico3_38 := true } (mrt 17) && !g b { dreigt := true, verwezenlijkt := true } (mrt 17)) = true ∧
    g true { grondVermeld := false } mei = false ∧ g true { nietTeVergen := false } mei = false ∧ g false { grondVermeld := false, nietTeVergen := false } mei = true := by decide +kernel

/-- **Wie ziek wordt, kan om die reden niet uit zijn persoonsverzekering worden gezet, langs welke weg van dit artikel de verzekeraar het ook probeert.** Voor een opzegging door de verzekeringnemer maakt de reden niets uit. Zit de verzwaring niet in de persoon, is er een andere reden of is het geen persoonsverzekering, dan geldt dit verbod niet. -/
theorem art7_940_lid5_ziek (o : Verzekeringsopzegging) (m : Verzekeraarsmededeling) (n : Nemersopzegging) (b : Bool) (hp : o.verzekering.persoonsverzekering = true) :
    ({ o with door := .verzekeraar m, wegensGezondheid := true, inDePersoon := true } : Verzekeringsopzegging).geldig = false ∧
    ({ o with door := .nemer n, wegensGezondheid := b } : Verzekeringsopzegging).geldig = ({ o with door := .nemer n } : Verzekeringsopzegging).geldig ∧
    (let e := Datum.nr ⟨2026, 12, 31⟩; let z : Verzekeringsopzegging := { verzekering := { levenOfGezondheid := true }, door := voorbeeldopzegger true (Datum.nr ⟨2026, 9, 1⟩), tegen := e, weg := .eindePeriode e, wegensGezondheid := true }
      z.geldig = false ∧ { z with wegensGezondheid := false }.geldig = true ∧ { z with inDePersoon := false }.geldig = true ∧ { z with verzekering := {} }.geldig = true) := by
  refine ⟨?_, ?_, by decide +kernel⟩
  · cases h : o.verzekering.onderTitel <;> simp [Verzekeringsopzegging.geldig, Verzekeringsopzegger.isVerzekeraar, art7_940_lid5_verboden, hp, h]
  · simp [Verzekeringsopzegging.geldig, Verzekeringsopzegger.isVerzekeraar]

/-- **Een opdracht kan de klant altijd beëindigen (7:408), een verzekering niet.** Daarvoor heeft hij een weg van dit artikel nodig: halverwege het jaar lukt het niet als geen van beiden een recht om tussentijds op te zeggen heeft bedongen. -/
theorem art7_940_en_408 (o : Opzegging) (h : o.doorOpdrachtgever = true) : o.toegestaan = true ∧
    ({ door := voorbeeldopzegger false (Datum.nr ⟨2026, 3, 1⟩), tegen := Datum.nr ⟨2026, 6, 30⟩, weg := .tussentijds { bedongenDoorVerzekeraar := false } } : Verzekeringsopzegging).geldig = false ∧
    ({ door := voorbeeldopzegger false (Datum.nr ⟨2026, 3, 1⟩), tegen := Datum.nr ⟨2026, 6, 30⟩, weg := .eindePeriode (Datum.nr ⟨2026, 12, 31⟩) } : Verzekeringsopzegging).geldig = false := by
  refine ⟨by simp [Opzegging.toegestaan, h], ?_⟩
  decide +kernel

/-- Een wijziging van de voorwaarden door de verzekeraar (art. 7:940 lid 4 en 5). -/
@[artikel "7:940" 4, artikel "7:940" 5]
structure Voorwaardenwijziging where
  verzekering : Verzekering := {}
  /-- Lid 5: de reden is verzwaring van het gezondheidsrisico. -/
  wegensGezondheid : Bool := false
  /-- Lid 5: die verzwaring is gelegen in de persoon van degene die de verzekering betreft. -/
  inDePersoon : Bool := true
  /-- Ten nadele van de verzekeringnemer. -/
  nadeligNemer : Bool := true
  /-- Ten nadele van de tot uitkering gerechtigde. -/
  nadeligGerechtigde : Bool := false
  /-- De dag waarop de wijziging ingaat. -/
  ingang : Dag
  /-- Hoe zij aan de verzekeringnemer is meegedeeld. -/
  mededeling : Verzekeraarsmededeling
  deriving DecidableEq, Repr

/-- Art. 7:940 lid 5: de dag waarop de wijziging ingaat; `none`: de verzekeraar kan zo niet wijzigen. Of hij volgens de overeenkomst mag wijzigen, is hier niet getoetst. -/
@[artikel "7:940" 5]
def Voorwaardenwijziging.gaatIn (w : Voorwaardenwijziging) : Option Dag := if art7_940_lid5_verboden w.verzekering w.wegensGezondheid w.inDePersoon then none else some w.ingang

/-- **Wordt de verzekerde ziek, dan kan de verzekeraar om die reden ook de premie of de dekking niet aanpassen.** Om een andere reden, of als de verzwaring niet in de persoon zit, houdt dit lid hem niet tegen, en bij een inboedelverzekering of herverzekering geldt het niet. -/
theorem art7_940_lid5_wijzigen (d : Dag) : let g : Verzekering := { levenOfGezondheid := true }; let w (v : Verzekering) (ziek persoon : Bool) := ({ verzekering := v, wegensGezondheid := ziek, inDePersoon := persoon, ingang := d, mededeling := .brief d } : Voorwaardenwijziging).gaatIn
    w g true true = none ∧ w g false true = some d ∧ w g true false = some d ∧ w {} true true = some d ∧ w { g with herverzekering := true } true true = some d := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 7:940 lid 4: de eerste dag waarop de verzekering niet meer geldt als de verzekeringnemer op dag `op` om de wijziging opzegt; `none`: dat kan niet (meer). Het kan tot en met de dag van ingang, en in ieder geval tot een maand nadat de wijziging hem is meegedeeld (lezing 7). Ook na een wijziging die lid 5 verbiedt (lezing 15). Niet bij herverzekering. -/
@[artikel "7:940" 4, artikel "7:927"]
def Voorwaardenwijziging.opzeggingWerkt (w : Voorwaardenwijziging) (op : Dag) : Option Dag :=
  if w.verzekering.onderTitel && (w.nadeligNemer || w.nadeligGerechtigde) && (decide (op ≤ w.ingang) || w.mededeling.werktOp.all fun m => decide (op ≤ verschuif (termijnEindeMaanden m 1))) then some (max w.ingang op) else none

vereist Zorgverzekeringswet art "7" lid 3 voor Voorwaardenwijziging.opzeggingWerkt omdat "geen opzegging als de verzekerde prestaties rechtstreeks door een wijziging van de wettelijke regels verslechteren"

/-- **Verslechtert de verzekeraar de voorwaarden per 1 januari en meldt hij dat op 15 december, dan kan de klant nog tot en met 15 januari weg.** Meldde hij het al in september, dan tot en met 1 januari. Wijzigt er iets in zijn voordeel, dan geeft dit lid geen recht. Zolang er niets is meegedeeld, loopt de maand niet. -/
theorem art7_940_lid4_wijziging : let jan (n : Nat) := Datum.nr ⟨2027, 1, n⟩; let w (m : Dag) : Voorwaardenwijziging := { ingang := jan 1, mededeling := .brief m }; let dec := Datum.nr ⟨2026, 12, 15⟩; let sep := Datum.nr ⟨2026, 9, 15⟩
    (w dec).opzeggingWerkt (dec + 1) = some (jan 1) ∧ (w dec).opzeggingWerkt (jan 15) = some (jan 15) ∧ (w dec).opzeggingWerkt (jan 16) = none ∧ (w sep).opzeggingWerkt (jan 1) = some (jan 1) ∧ (w sep).opzeggingWerkt (jan 2) = none ∧
    { w dec with nadeligNemer := false }.opzeggingWerkt (jan 1) = none ∧ { w dec with nadeligNemer := false, nadeligGerechtigde := true }.opzeggingWerkt (jan 1) = some (jan 1) ∧
    { w dec with mededeling := { Verzekeraarsmededeling.brief dec with vorm := .mondeling } }.opzeggingWerkt (jan 31) = some (jan 31) ∧ { w dec with verzekering := { herverzekering := true } }.opzeggingWerkt (jan 1) = none := by decide +kernel

/-- **Wijzigt de verzekeraar de polis omdat de verzekerde ziek is, dan gaat de wijziging niet in, en mag de verzekeringnemer toch weg** (lezing 15). -/
theorem art7_940_lid4_en_5 : let w : Voorwaardenwijziging := { verzekering := { levenOfGezondheid := true }, wegensGezondheid := true, ingang := 100, mededeling := .brief 50 }
    w.gaatIn = none ∧ w.opzeggingWerkt 60 = some 100 := by decide +kernel

/-- **Kwam de mededeling op 28 februari 2026, dan kan opzeggen tot en met 31 maart** (lezing 12). -/
theorem art7_940_lid4_maandeinde : let w : Voorwaardenwijziging := { ingang := Datum.nr ⟨2026, 3, 1⟩, mededeling := .brief (Datum.nr ⟨2026, 2, 28⟩) }; let e := Datum.nr ⟨2026, 3, 31⟩
    w.opzeggingWerkt e = some e ∧ w.opzeggingWerkt (e + 1) = none := by decide +kernel

/-! ## Schade melden (art. 7:941) -/

/-- Een inlichting of bescheid voor de verzekeraar (art. 7:941 lid 2). -/
@[artikel "7:941" 2]
structure Verzekeringsinlichting where
  /-- "van belang … om zijn uitkeringsplicht te beoordelen" -/
  vanBelang : Bool := true
  /-- De laatste dag van de redelijke termijn. -/
  uiterlijk : Dag
  verschaftOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Wat de verzekeringnemer of de tot uitkering gerechtigde na de verwezenlijking van het risico deed (art. 7:941 lid 1 en 2). -/
@[artikel "7:941" 1, artikel "7:941" 2, artikel "7:941" 5]
structure Meldingsplichtige where
  /-- De dag waarop hij van de verwezenlijking wist. -/
  opDeHoogte : Option Dag := none
  /-- De dag waarop hij ervan behoorde te weten. -/
  behoordeTeWeten : Option Dag := none
  /-- Hoeveel dagen daarna melden redelijkerwijs mogelijk was. -/
  nodigeDagen : Nat := 0
  gemeldOp : Option Dag := none
  inlichtingen : List Verzekeringsinlichting := []
  /-- Lid 5: voor zover hij een plicht niet nakwam, was dat met het opzet de verzekeraar te misleiden. -/
  metOpzet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:941 lid 1: heeft hij op dag `d` zijn meldplicht niet geschonden? Zij begint zodra hij van de verwezenlijking weet of behoort te weten, en hij meldt zo spoedig als redelijkerwijs mogelijk is. -/
@[artikel "7:941" 1]
def Meldingsplichtige.meldtOpTijd (p : Meldingsplichtige) (r : Verzekeringsrisico) (d : Dag) : Bool :=
  r.verwezenlijktOp.isNone || (eerste p.opDeHoogte p.behoordeTeWeten).all fun w => p.gemeldOp.any (· ≤ w + p.nodigeDagen) || decide (d ≤ w + p.nodigeDagen)

vereist Zorgverzekeringswet art "15" lid 1 voor Meldingsplichtige.meldtOpTijd omdat "bij een zorgverzekering geldt 7:941 lid 1 niet"

/-- Art. 7:941 lid 2: heeft hij op dag `d` alle inlichtingen en bescheiden die van belang zijn, op tijd verschaft, of loopt de redelijke termijn nog? -/
@[artikel "7:941" 2]
def Meldingsplichtige.lichtIn (p : Meldingsplichtige) (d : Dag) : Bool := p.inlichtingen.all fun i => !i.vanBelang || i.verschaftOp.any (· ≤ i.uiterlijk) || decide (d ≤ i.uiterlijk)

/-- Art. 7:941 lid 1 en 2 samen. -/
@[artikel "7:941" 1, artikel "7:941" 2]
def Meldingsplichtige.komtNa (p : Meldingsplichtige) (r : Verzekeringsrisico) (d : Dag) : Bool := p.meldtOpTijd r d && p.lichtIn d

/-- **Ook wie de schade had moeten zien, moet melden.** De termijn is zo lang als redelijkerwijs nodig. Een vraag van de verzekeraar die er niet toe doet, hoeft niet te worden beantwoord. -/
theorem art7_941_lid1_2_plichten : let r : Verzekeringsrisico := { verwezenlijktOp := some 10 }; let p : Meldingsplichtige := { opDeHoogte := some 12, nodigeDagen := 3 }; let i : Verzekeringsinlichting := { uiterlijk := 20 }
    { p with gemeldOp := some 15 }.komtNa r 30 = true ∧ { p with gemeldOp := some 16 }.komtNa r 30 = false ∧ p.komtNa r 15 = true ∧ p.komtNa r 16 = false ∧ { p with behoordeTeWeten := some 11, gemeldOp := some 15 }.komtNa r 30 = false ∧ p.komtNa {} 30 = true ∧
    ({} : Meldingsplichtige).komtNa r 30 = true ∧ ({ inlichtingen := [i] } : Meldingsplichtige).komtNa r 20 = true ∧ ({ inlichtingen := [i] } : Meldingsplichtige).komtNa r 21 = false ∧ ({ inlichtingen := [{ i with verschaftOp := some 20 }] } : Meldingsplichtige).komtNa r 30 = true ∧
    ({ inlichtingen := [{ i with verschaftOp := some 21 }] } : Meldingsplichtige).komtNa r 30 = false ∧ ({ inlichtingen := [{ i with vanBelang := false }] } : Meldingsplichtige).komtNa r 30 = true := by decide

/-- Wat er na de verwezenlijking van het risico misging en wat dat de verzekeraar kostte (art. 7:941 lid 3 tot en met 5). -/
@[artikel "7:941" 3, artikel "7:941" 4, artikel "7:941" 5]
structure Meldingsgeval where
  risico : Verzekeringsrisico
  nemer : Meldingsplichtige := {}
  /-- De tot uitkering gerechtigde; `none`: dat is de verzekeringnemer zelf. -/
  gerechtigde : Option Meldingsplichtige := none
  /-- Lid 3: de schade die de verzekeraar lijdt doordat de gerechtigde een plicht niet nakwam. -/
  schade : Nat := 0
  /-- Lid 4: bedongen is dat het recht op uitkering door niet-nakoming vervalt. -/
  vervalbeding : Bool := false
  /-- Lid 4: de verzekeraar is door de niet-nakoming in een redelijk belang geschaad. -/
  redelijkBelangGeschaad : Bool := false
  /-- Lid 5: het deel van de uitkering waarvan de misleiding het verval niet rechtvaardigt. -/
  vervalNietGerechtvaardigd : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:941 lid 1 en 2: is deze plicht op dag `d` nagekomen, als ook de melding van de ander telt (lezing 14)? -/
@[artikel "7:941" 1, artikel "7:941" 2]
def Meldingsgeval.nagekomen (g : Meldingsgeval) (p : Meldingsplichtige) (d : Dag) : Bool :=
  ({ p with gemeldOp := eerste g.nemer.gemeldOp (g.gerechtigde.bind (·.gemeldOp)) } : Meldingsplichtige).komtNa g.risico d

/-- Art. 7:941 lid 3 tot en met 5: wat er op dag `d` van een uitkering `u` overblijft. Lid 3: kwam de gerechtigde een plicht niet na, dan gaat de schade van de verzekeraar eraf. Lid 4: een vervalbeding werkt alleen als de verzekeraar in een redelijk belang is geschaad. Lid 5: bij opzet tot misleiden vervalt het recht, behalve voor zover de misleiding dat niet rechtvaardigt. -/
@[artikel "7:941" 3, artikel "7:941" 4, artikel "7:941" 5]
def Meldingsgeval.uitkering (g : Meldingsgeval) (d : Dag) (u : Nat) : Nat :=
  let gerechtigde := g.gerechtigde.getD g.nemer
  let tekort := [g.nemer, gerechtigde].filter fun p => !g.nagekomen p d
  let naSchade := if g.nagekomen gerechtigde d then u else u - g.schade
  let naBeding := if g.vervalbeding && g.redelijkBelangGeschaad && !tekort.isEmpty then 0 else u
  let naOpzet := if tekort.any (·.metOpzet) then min u g.vervalNietGerechtvaardigd else u
  min naSchade (min naBeding naOpzet)

/-- **Te laat melden kost alleen wat de verzekeraar er zelf door verliest.** Ook een beding dat het recht dan helemaal vervalt, helpt hem niet als hij geen redelijk belang verloor. Hield alleen de verzekeringnemer inlichtingen achter en is een ander gerechtigd, dan gaat er zonder beding niets af. Wie de verzekeraar zo wil misleiden, verliest in beginsel alles, ook voor de ander. -/
theorem art7_941_lid3_4_5_gevolgen : let laat : Meldingsplichtige := { opDeHoogte := some 12, gemeldOp := some 50 }; let goed : Meldingsplichtige := { laat with gemeldOp := some 12 }; let zwijgt : Meldingsplichtige := { goed with inlichtingen := [{ uiterlijk := 20 }] }
    let g : Meldingsgeval := { risico := { verwezenlijktOp := some 10 }, nemer := laat, schade := 200 }; let z : Meldingsgeval := { g with nemer := zwijgt, gerechtigde := some goed }; let u (g : Meldingsgeval) := g.uitkering 60 1000
    u g = 800 ∧ u { g with nemer := goed } = 1000 ∧ u z = 1000 ∧ u { g with nemer := goed, gerechtigde := some zwijgt } = 800 ∧
    u { g with vervalbeding := true } = 800 ∧ u { g with redelijkBelangGeschaad := true } = 800 ∧ u { g with vervalbeding := true, redelijkBelangGeschaad := true } = 0 ∧ u { z with vervalbeding := true, redelijkBelangGeschaad := true } = 0 ∧ u { g with nemer := goed, vervalbeding := true, redelijkBelangGeschaad := true } = 1000 ∧
    u { g with nemer := { laat with metOpzet := true } } = 0 ∧ u { z with nemer := { zwijgt with metOpzet := true } } = 0 ∧ u { g with nemer := { laat with metOpzet := true }, vervalNietGerechtvaardigd := 300 } = 300 ∧ u { g with nemer := { goed with metOpzet := true } } = 1000 ∧
    u { g with nemer := { laat with metOpzet := true }, vervalNietGerechtvaardigd := 5000 } = 800 := by decide

/-- **Eén tijdige melding is genoeg, van wie van de twee ook** (lezing 14). Meldden zij allebei te laat, dan gaat de schade eraf; de eerste melding telt. Wist de ander het eerder, dan kan dezelfde melding voor hem te laat zijn. -/
theorem art7_941_lid1_eenMelding : let m (wist gemeld : Option Dag) : Meldingsplichtige := { opDeHoogte := wist, gemeldOp := gemeld }; let u (nemer gerechtigde : Meldingsplichtige) := ({ risico := { verwezenlijktOp := some 10 }, nemer := nemer, gerechtigde := some gerechtigde, schade := 200 } : Meldingsgeval).uitkering 60 1000
    u (m (some 12) (some 12)) (m (some 12) none) = 1000 ∧ u (m (some 12) none) (m (some 12) (some 12)) = 1000 ∧ u (m (some 12) (some 12)) (m (some 12) (some 50)) = 1000 ∧ u (m (some 12) (some 50)) (m (some 12) (some 13)) = 800 ∧ u (m (some 12) (some 12)) (m (some 11) none) = 800 := by decide

/-- **Verzwijgen bij het sluiten en te laat melden tellen allebei.** Na de vermindering wegens een te lage premie (7:930) gaat ook de schade door de late melding eraf. -/
theorem art7_941_na_930 : let g : Meldingsgeval := { risico := { verwezenlijktOp := some 10 }, nemer := { opDeHoogte := some 12 }, schade := 200 }
    g.uitkering 60 ((voorbeeldaanvraag {}).uitkering { premie := 100, premieDan := 150 } (fun _ => true) .nemer 900000) = 599800 := by decide +kernel

/-! ## Verjaring (art. 7:942) -/

/-- Met wie de verzekeraar onderhandelt (art. 7:942 lid 3). -/
@[artikel "7:942" 3]
inductive Onderhandelingspartner where
  | gerechtigde
  | benadeelde
  deriving DecidableEq, Repr

/-- Wat de verjaring van de vordering op de verzekeraar kan stuiten (art. 7:942 lid 2 en 3). -/
@[artikel "7:942" 2, artikel "7:942" 3]
inductive Uitkeringsstuiting where
  /-- Lid 2: een mededeling. `aanspraak`: daarbij wordt op uitkering aanspraak gemaakt. -/
  | mededeling (schriftelijk aanspraak : Bool)
  /-- Lid 3: een onderhandeling, in welke vorm ook. -/
  | onderhandeling (met : Onderhandelingspartner)
  /-- Een handeling van Boek 3, zoals een eis (3:316) of een erkenning (3:318). -/
  | boek3 (h : Stuitingshandeling)
  deriving DecidableEq, Repr

/-- Wat de verzekeraar daarna laat weten (art. 7:942 lid 2 en 3). -/
@[artikel "7:942" 2, artikel "7:942" 3]
inductive Verzekeraarsreactie where
  | erkent (op : Dag)
  /-- Lid 2: hij wijst de aanspraak af. -/
  | wijstAf (m : Verzekeraarsmededeling) (ondubbelzinnig : Bool := true)
  /-- Lid 3: hij breekt de onderhandelingen af. `aanGerechtigde`: zijn mededeling aan de gerechtigde, als hij met een ander onderhandelt. -/
  | breektAf (aanPartner : Verzekeraarsmededeling) (aanGerechtigde : Option Verzekeraarsmededeling := none) (ondubbelzinnig : Bool := true)
  deriving DecidableEq, Repr

/-- Art. 7:942 lid 2 en 3: de dag waarna door deze reactie een nieuwe termijn begint; `none`: geen. Na een onderhandeling moet de verzekeraar zeggen dat hij afbreekt, en als hij met de benadeelde onderhandelt ook aan de gerechtigde: dan telt de laatste van de twee. -/
@[artikel "7:942" 2, artikel "7:942" 3, artikel "7:933" 1]
def Verzekeraarsreactie.dag : Verzekeraarsreactie → Uitkeringsstuiting → Option Dag
  | .erkent op, _ => some op
  | .wijstAf m ondubbelzinnig, .mededeling .. => if ondubbelzinnig then m.werktOp else none
  | .breektAf p g ondubbelzinnig, .onderhandeling met => if ondubbelzinnig then p.werktOp.bind fun d => match met with
      | .gerechtigde => some d
      | .benadeelde => (g.bind (·.werktOp)).map (max d)
    else none
  | _, _ => none

/-- Art. 7:942 lid 2 en 3: het gevolg van een stuiting op dag `op`. De nieuwe termijn begint na de eerste reactie die telt; tot dan loopt er geen (lezing 9). Lid 2 geldt voor een schriftelijke aanspraak, maar niet bij aansprakelijkheidsverzekering; daar stuit iedere onderhandeling (lezing 10). -/
@[artikel "7:942" 2, artikel "7:942" 3]
def Uitkeringsstuiting.gevolg (s : Uitkeringsstuiting) (v : Verzekering) (reacties : List Verzekeraarsreactie) (op : Dag) : Stuitingsgevolg :=
  let naReactie := match reacties.foldr (fun r e => eerste ((r.dag s).filter (op ≤ ·)) e) none with
    | some d => Stuitingsgevolg.nieuweTermijn d
    | none => .geenTermijn
  match s with
  | .mededeling schriftelijk aanspraak => if schriftelijk && aanspraak && !v.soort.isAansprakelijkheid then naReactie else .geen
  | .onderhandeling _ => if v.soort.isAansprakelijkheid then naReactie else .geen
  | .boek3 (.aanmaning ..) | .boek3 (.voorbehoud ..) => .geen
  | .boek3 h => h.gevolg true op

/-- Dezelfde handeling volgens Boek 3, voor herverzekering (art. 7:927). Een onderhandeling stuit daar niet; zij kan de termijn wel verlengen (3:321). -/
@[artikel "3:317" 1]
def Uitkeringsstuiting.volgensBoek3 : Uitkeringsstuiting → Option Stuitingshandeling
  | .mededeling schriftelijk aanspraak => some (.aanmaning (schriftelijk && aanspraak) none)
  | .onderhandeling _ => none
  | .boek3 h => some h

/-- De vordering op de verzekeraar tot het doen van een uitkering, en wat ermee gebeurde (art. 7:942). -/
@[artikel "7:942" 1]
structure Uitkeringsvordering where
  verzekering : Verzekering := {}
  opeisbaar : Dag
  /-- De dag waarop de gerechtigde met de opeisbaarheid bekend werd. -/
  bekend : Option Dag := none
  stuitingen : List (Dag × Uitkeringsstuiting) := []
  reacties : List Verzekeraarsreactie := []
  verlengingen : List Verlenging := []
  deriving Repr

/-- Art. 7:942: de laatste dag waarop de vordering niet is verjaard; `none`: er loopt (nog) geen termijn. Drie jaar na de dag waarop de gerechtigde met de opeisbaarheid bekend werd, met stuiting. Bekend zijn met de opeisbaarheid kan pas als de vordering opeisbaar is: wist hij het al eerder, dan telt de dag van de opeisbaarheid. Bij herverzekering gelden de gewone regels van 3:307 en 3:317. Voor levensverzekering is er een eigen termijn (7:985). -/
@[artikel "7:942" 1, artikel "7:942" 2, artikel "7:942" 3, artikel "7:927", artikel "3:307" 1]
def Uitkeringsvordering.laatsteDag (u : Uitkeringsvordering) : Option Dag :=
  if u.verzekering.onderTitel then
    u.bekend.bind fun b => verjaringMet (termijnEinde (max u.opeisbaar b) 3) 3 ((u.stuitingen.map fun s => { op := s.1, gevolg := s.2.gevolg u.verzekering u.reacties s.1 : Stuiting }).foldr Stuiting.voegIn []) u.verlengingen
  else
    let v := Vordering.nakomingOvereenkomst u.opeisbaar
    v.laatsteDag.bind fun e => verjaringMet e v.duur (stuitingenVan true (u.stuitingen.filterMap fun s => s.2.volgensBoek3.map fun h => (s.1, h))) u.verlengingen

/-- **Een verzekeringsuitkering verjaart na drie jaar, twee jaar eerder dan een gewone vordering uit overeenkomst** (3:307), maar pas vanaf het moment dat de gerechtigde weet dat hij haar kan opeisen. Bij herverzekering is het vijf jaar vanaf de opeisbaarheid. -/
theorem art7_942_lid1_drieJaar : let d := Datum.nr ⟨2026, 3, 10⟩; let u : Uitkeringsvordering := { opeisbaar := d, bekend := some d }
    u.laatsteDag = some (Datum.nr ⟨2029, 3, 10⟩) ∧ isVerjaard u.laatsteDag (Datum.nr ⟨2029, 3, 10⟩) = false ∧ isVerjaard u.laatsteDag (Datum.nr ⟨2029, 3, 11⟩) = true ∧ { u with bekend := some (Datum.nr ⟨2027, 2, 28⟩) }.laatsteDag = some (Datum.nr ⟨2030, 2, 28⟩) ∧
    { u with opeisbaar := Datum.nr ⟨2025, 2, 1⟩, bekend := some (Datum.nr ⟨2025, 2, 28⟩) }.laatsteDag = some (Datum.nr ⟨2028, 2, 29⟩) ∧ { u with bekend := none }.laatsteDag = none ∧ { u with verzekering := { herverzekering := true }, bekend := none }.laatsteDag = some (Datum.nr ⟨2031, 3, 10⟩) ∧
    (Vordering.nakomingOvereenkomst d).laatsteDag = some (Datum.nr ⟨2031, 3, 10⟩) := by decide +kernel

/-- **Wie vooraf weet wanneer de uitkering opeisbaar wordt, verliest daardoor geen tijd**: de drie jaar beginnen niet voor de opeisbaarheid. -/
theorem art7_942_lid1_nietVoorOpeisbaar (o b : Dag) (h : b ≤ o) : ({ opeisbaar := o, bekend := some b } : Uitkeringsvordering).laatsteDag = ({ opeisbaar := o, bekend := some o } : Uitkeringsvordering).laatsteDag ∧
    ({ opeisbaar := Datum.nr ⟨2026, 3, 10⟩, bekend := some (Datum.nr ⟨2026, 1, 1⟩) } : Uitkeringsvordering).laatsteDag = some (Datum.nr ⟨2029, 3, 10⟩) := by
  refine ⟨?_, by decide +kernel⟩
  simp [Uitkeringsvordering.laatsteDag, Nat.max_eq_left h]

/-- **Na een claimbrief staat de klok stil tot de verzekeraar duidelijk nee zegt of erkent.** Daarna zijn er weer drie jaar. Een vage of mondelinge afwijzing telt niet, een claim per telefoon ook niet, en een afwijzing van vóór de brief evenmin. Een erkenning werkt ook zonder brief (3:318), een eis houdt de verjaring tegen (3:316). -/
theorem art7_942_lid2_claimbrief : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let brief := Uitkeringsstuiting.mededeling true true; let af (j : Nat) := Verzekeraarsreactie.wijstAf (.brief (d j))
    let u (s : List (Dag × Uitkeringsstuiting)) (r : List Verzekeraarsreactie) := ({ opeisbaar := d 2026, bekend := some (d 2026), stuitingen := s, reacties := r } : Uitkeringsvordering).laatsteDag
    u [(d 2028, brief)] [] = none ∧ u [(d 2028, brief)] [af 2030] = some (d 2033) ∧ u [(d 2028, brief)] [af 2032, af 2030] = some (d 2033) ∧ u [(d 2028, brief)] [.erkent (d 2031)] = some (d 2034) ∧ u [(d 2028, brief)] [af 2027] = none ∧ u [(d 2028, brief)] [af 2028] = some (d 2031) ∧
    u [(d 2028, brief)] [.wijstAf (.brief (d 2030)) false] = none ∧ u [(d 2028, brief)] [.wijstAf { Verzekeraarsmededeling.brief (d 2030) with vorm := .mondeling }] = none ∧ u [(d 2028, brief)] [.breektAf (.brief (d 2030))] = none ∧
    u [(d 2028, .mededeling false true)] [] = some (d 2029) ∧ u [(d 2028, .mededeling true false)] [] = some (d 2029) ∧ u [(d 2029 + 1, brief)] [] = some (d 2029) ∧ u [(d 2029, brief)] [] = none ∧ u [(d 2028, .onderhandeling .gerechtigde)] [] = some (d 2029) ∧
    u [(d 2032, brief), (d 2028, brief)] [af 2030, af 2034] = some (d 2037) ∧ u [(d 2028, .boek3 .erkenning)] [] = some (d 2031) ∧ u [(d 2028, .boek3 (.eis .looptNog))] [] = none ∧
    u [(d 2028, .boek3 (.aanmaning true none))] [] = some (d 2029) ∧ u [(d 2028, .boek3 (.voorbehoud true true))] [] = some (d 2029) := by decide +kernel

/-- **Bij een aansprakelijkheidsverzekering stuit elk gesprek over de schade, ook met het slachtoffer.** De nieuwe drie jaar lopen pas als de verzekeraar schriftelijk en duidelijk afbreekt, en als hij met het slachtoffer sprak ook zijn eigen verzekerde dat heeft geschreven. Een losse claimbrief stuit hier niet (lezing 10). -/
theorem art7_942_lid3_onderhandeling : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let b (j : Nat) := Verzekeraarsmededeling.brief (d j)
    let u (s : Uitkeringsstuiting) (r : List Verzekeraarsreactie) := ({ verzekering := { soort := .aansprakelijkheid false }, opeisbaar := d 2026, bekend := some (d 2026), stuitingen := [(d 2028, s)], reacties := r } : Uitkeringsvordering).laatsteDag
    u (.onderhandeling .gerechtigde) [] = none ∧ u (.onderhandeling .gerechtigde) [.breektAf (b 2030)] = some (d 2033) ∧ u (.onderhandeling .benadeelde) [.breektAf (b 2030)] = none ∧ u (.onderhandeling .benadeelde) [.breektAf (b 2030) (some (b 2031))] = some (d 2034) ∧
    u (.onderhandeling .benadeelde) [.breektAf (b 2031) (some (b 2030))] = some (d 2034) ∧ u (.onderhandeling .benadeelde) [.breektAf (b 2030) (some (b 2031)) false] = none ∧ u (.onderhandeling .benadeelde) [.erkent (d 2030)] = some (d 2033) ∧ u (.onderhandeling .gerechtigde) [.wijstAf (b 2030)] = none ∧
    u (.mededeling true true) [] = some (d 2029) := by decide +kernel

/-- **Bij herverzekering werkt een claimbrief zoals bij elke andere schuld**: er begint meteen een nieuwe termijn, van vijf jaar, en een afwijzing is daarvoor niet nodig. -/
theorem art7_942_en_927 : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let u (s : Uitkeringsstuiting) := ({ verzekering := { herverzekering := true }, opeisbaar := d 2026, stuitingen := [(d 2028, s)] } : Uitkeringsvordering).laatsteDag
    u (.mededeling true true) = some (d 2033) ∧ u (.mededeling false true) = some (d 2031) ∧ u (.mededeling true false) = some (d 2031) ∧ u (.onderhandeling .gerechtigde) = some (d 2031) ∧ u (.boek3 .erkenning) = some (d 2033) := by decide +kernel

/-- **De zekerheid voor een nieuwe toonderpolis duurt zolang de vordering niet is verjaard** (7:932 lid 3): bij een vordering die op 10 maart 2026 bekend werd tot en met 10 maart 2029, en na een onbeantwoorde claimbrief langer. -/
theorem art7_942_en_932 : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let t : Verzekering := { toonderOfOrder := true }; let u : Uitkeringsvordering := { verzekering := t, opeisbaar := d 2026, bekend := some (d 2026) }
    art7_932_lid3_zekerheid t false true u.laatsteDag (d 2029) = true ∧ art7_932_lid3_zekerheid t false true u.laatsteDag (d 2029 + 1) = false ∧ art7_932_lid3_zekerheid t false true { u with stuitingen := [(d 2028, .mededeling true true)] }.laatsteDag (d 2029 + 1) = true := by decide +kernel

/-! ## Afwijken bij overeenkomst (art. 7:943) -/

/-- Een bepaling van titel 7.17. `lid` is 0 bij een artikel zonder leden; `zin` is 0 als het om het hele lid gaat; dan telt elke beschermde zin van dat lid mee. -/
@[artikel "7:943" 1, artikel "7:943" 2, artikel "7:943" 3]
structure Verzekeringsbepaling where
  artikel : Nat
  lid : Nat := 0
  zin : Nat := 0
  deriving DecidableEq, Repr

/-- Voor wie een beding nadelig kan zijn. Art. 7:943 noemt alleen de verzekeringnemer en de tot uitkering gerechtigde; de anderen staan in 7:963 en 7:986. -/
@[artikel "7:943" 2, artikel "7:943" 3]
inductive Verzekeringsbetrokkene where
  | verzekeraar
  | verzekeringnemer
  | gerechtigde
  | verzekerde
  | derde
  | benadeelde
  | begunstigde
  | pandhouder
  | beslaglegger
  deriving DecidableEq, Repr

/-- Hoe dwingend een bepaling van deze titel is. -/
@[artikel "7:943" 1, artikel "7:943" 2, artikel "7:943" 3]
inductive Verzekeringsdwang where
  /-- Er mag van worden afgeweken. -/
  | regelend
  /-- Er "kan niet worden afgeweken". -/
  | volledig
  /-- Er kan niet "ten nadele van" een van dezen worden afgeweken. `alleenConsument`: alleen als de verzekeringnemer een natuurlijk persoon is die de verzekering anders dan in de uitoefening van een beroep of bedrijf sluit. -/
  | tenGunsteVan (wie : List Verzekeringsbetrokkene) (alleenConsument : Bool)
  deriving DecidableEq, Repr

/-- Het gevolg van een afwijkend beding (lezing 11). `nemer`: de verzekeringnemer bij het sluiten; `nadeelVoor`: voor wie het beding nadelig is. -/
@[artikel "7:943" 1, artikel "7:943" 2, artikel "7:943" 3, artikel "3:40" 2]
def Verzekeringsdwang.gevolg (d : Verzekeringsdwang) (nemer : Partij) (nadeelVoor : List Verzekeringsbetrokkene) : Geldigheid := match d with
  | .regelend => .geldig
  | .volledig => ({} : Wetsstrijd).gevolg .meerzijdig
  | .tenGunsteVan wie alleenConsument => halfdwingend (nadeelVoor.any wie.contains) (alleenConsument && !nemer.consument)

/-- Art. 7:943: hoe dwingend is deze bepaling van afdeling 1? -/
@[artikel "7:943" 1, artikel "7:943" 2, artikel "7:943" 3]
def art7_943_dwang (b : Verzekeringsbepaling) : Verzekeringsdwang :=
  let beschermd := [Verzekeringsbetrokkene.verzekeringnemer, .gerechtigde]
  match b.artikel, b.lid, b.zin with
  | 931, _, _ | 932, _, _ | 935, 2, _ | 936, _, _ | 939, _, _ => .volledig
  | 933, 1, 0 | 933, 1, 1 | 937, _, _ | 940, 1, _ | 940, 3, _ | 940, 5, _ | 940, 6, _ | 941, 1, _ | 941, 2, _ | 941, 4, _ | 941, 5, _ | 942, _, _ => .tenGunsteVan beschermd false
  | 928, _, _ | 929, _, _ | 930, _, _ | 934, _, _ | 940, 2, _ | 940, 4, _ => .tenGunsteVan beschermd true
  | _, _, _ => .regelend

/-- Art. 7:943 met 7:927: het gevolg van een beding dat afwijkt van bepaling `b`. Bij herverzekering geldt de titel niet, en is alles af te spreken. -/
@[artikel "7:943" 1, artikel "7:943" 2, artikel "7:943" 3, artikel "7:927"]
def art7_943_beding (v : Verzekering) (b : Verzekeringsbepaling) (nadeelVoor : List Verzekeringsbetrokkene) : Geldigheid := if v.onderTitel then (art7_943_dwang b).gevolg v.nemer nadeelVoor else .geldig

/-- De bepalingen van afdeling 1, per lid, en bij 7:933 lid 1 per zin. -/
@[artikel "7:943" 1, artikel "7:943" 2, artikel "7:943" 3]
def verzekeringsafdeling1 : List Verzekeringsbepaling :=
  let leden (a n : Nat) := (List.range n).map fun i => ({ artikel := a, lid := i + 1 } : Verzekeringsbepaling)
  leden 925 2 ++ leden 926 2 ++ [{ artikel := 927 }] ++ leden 928 6 ++ leden 929 3 ++ leden 930 5 ++ [{ artikel := 931 }] ++ leden 932 3 ++ [{ artikel := 933, lid := 1, zin := 1 }, { artikel := 933, lid := 1, zin := 2 }, { artikel := 933, lid := 2 }, { artikel := 933, lid := 3 }, { artikel := 934 }] ++
    leden 935 2 ++ leden 936 6 ++ [{ artikel := 937 }] ++ leden 938 3 ++ [{ artikel := 939 }] ++ leden 940 7 ++ leden 941 5 ++ leden 942 3

/-- **De tabel van 7:943.** Volledig dwingend zijn 7:931, 7:932, 7:935 lid 2, 7:936 en 7:939. Voor iedere verzekeringnemer en gerechtigde gelden 7:933 lid 1, eerste zin, 7:937, 7:940 lid 1, 3, 5 en 6, 7:941 lid 1, 2, 4 en 5 en 7:942. Alleen bij een particuliere verzekeringnemer gelden 7:928 tot en met 7:930, 7:934 en 7:940 lid 2 en 4. De rest is regelend, ook 7:935 lid 1, 7:938 en 7:941 lid 3. -/
theorem art7_943_tabel : let beschermd := [Verzekeringsbetrokkene.verzekeringnemer, .gerechtigde]; let lijst (d : Verzekeringsdwang) := (verzekeringsafdeling1.filter fun b => art7_943_dwang b == d).map fun b => (b.artikel, b.lid, b.zin)
    lijst .volledig = [(931, 0, 0), (932, 1, 0), (932, 2, 0), (932, 3, 0), (935, 2, 0), (936, 1, 0), (936, 2, 0), (936, 3, 0), (936, 4, 0), (936, 5, 0), (936, 6, 0), (939, 0, 0)] ∧
    lijst (.tenGunsteVan beschermd false) = [(933, 1, 1), (937, 0, 0), (940, 1, 0), (940, 3, 0), (940, 5, 0), (940, 6, 0), (941, 1, 0), (941, 2, 0), (941, 4, 0), (941, 5, 0), (942, 1, 0), (942, 2, 0), (942, 3, 0)] ∧
    lijst (.tenGunsteVan beschermd true) = [(928, 1, 0), (928, 2, 0), (928, 3, 0), (928, 4, 0), (928, 5, 0), (928, 6, 0), (929, 1, 0), (929, 2, 0), (929, 3, 0), (930, 1, 0), (930, 2, 0), (930, 3, 0), (930, 4, 0), (930, 5, 0), (934, 0, 0), (940, 2, 0), (940, 4, 0)] ∧
    lijst .regelend = [(925, 1, 0), (925, 2, 0), (926, 1, 0), (926, 2, 0), (927, 0, 0), (933, 1, 2), (933, 2, 0), (933, 3, 0), (935, 1, 0), (938, 1, 0), (938, 2, 0), (938, 3, 0), (940, 7, 0), (941, 3, 0)] := by decide +kernel

/-- **Een beding dat heel 7:933 lid 1 opzijzet, raakt ook de beschermde eerste zin** en is dus vernietigbaar. Alleen over de tweede zin, de laatst bekende woonplaats, kan iets anders worden afgesproken. -/
theorem art7_943_heelLid : ([0, 1, 2].map fun zin => art7_943_beding {} { artikel := 933, lid := 1, zin := zin } [.verzekeringnemer]) = [.vernietigbaar, .vernietigbaar, .geldig] := by decide

/-- **Een bakker kan worden gehouden aan een polis zonder aanmaning vooraf, een particulier niet, maar de verjaring van drie jaar kan de verzekeraar bij geen van beiden inkorten.** Een vereniging is geen natuurlijk persoon en wordt behandeld als de bakker. Een beding dat alleen de verzekeraar benadeelt, is geldig, behalve waar van de bepaling helemaal niet mag worden afgeweken. Ook nadeel voor alleen de gerechtigde telt, en het beding wordt niet geldig doordat het ook de verzekeraar nadeel geeft. -/
theorem art7_943_bakker : let particulier : Verzekering := {}; let bakker : Verzekering := { nemer := ⟨true, true⟩ }; let vereniging : Verzekering := { nemer := ⟨false, false⟩ }; let nadeel := [Verzekeringsbetrokkene.verzekeringnemer]
    [particulier, bakker, vereniging].map (art7_943_beding · { artikel := 934 } nadeel) = [.vernietigbaar, .geldig, .geldig] ∧ [particulier, bakker, vereniging].map (art7_943_beding · { artikel := 942, lid := 1 } nadeel) = [.vernietigbaar, .vernietigbaar, .vernietigbaar] ∧
    [particulier, bakker, vereniging].map (art7_943_beding · { artikel := 931 } []) = [.nietig, .nietig, .nietig] ∧ art7_943_beding particulier { artikel := 934 } [.gerechtigde] = .vernietigbaar ∧ art7_943_beding particulier { artikel := 934 } [.verzekeraar] = .geldig ∧ art7_943_beding particulier { artikel := 934 } [.verzekeraar, .gerechtigde] = .vernietigbaar ∧
    art7_943_beding particulier { artikel := 938, lid := 1 } nadeel = .geldig ∧ art7_943_beding { herverzekering := true } { artikel := 931 } nadeel = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
