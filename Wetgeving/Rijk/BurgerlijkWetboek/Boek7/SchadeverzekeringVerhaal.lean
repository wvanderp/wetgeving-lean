import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangVorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.SchadeVanNaasten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verhaalsrechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Schadeverzekering

/-!
# Burgerlijk Wetboek Boek 7, titel 17, afdeling 2: de benadeelde, meer verzekeraars, subrogatie en dwingend recht (art. 7:954 en 7:961–7:963)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De rest van de afdeling staat in `Schadeverzekering.lean`.

**Lezingen.**
1. *Al schadeloos gesteld (7:954 lid 7).* Het artikel geldt dan nog voor de schade die openstaat. Die kan de benadeelde laten betalen uit alles wat de verzekerde voor hem te vorderen heeft. Andere lezing: wat hij al kreeg, gaat van dat bedrag af. Betaalde deze verzekeraar zelf al een deel, dan gaat dat in elk geval van beide af.
   Hetzelfde geldt voor een eigen recht jegens deze verzekeraar: het telt mee in wat de polis dekt, zodat de volgorde van betalen niet uitmaakt. Andere lezing: het eigen recht gaat alleen van de schade af.
2. *Vier weken (7:954 lid 3).* Zij beginnen op de dag na die waarop het schriftelijke verzoek (7:933) de benadeelde bereikt, en verschuiven naar een werkdag. Meldt hij op tijd dat hij wil uitoefenen, dan is het verzoek niet tevergeefs geweest.
3. *Afstand (7:954 lid 3).* Wie afstand deed, kan niet meer tegenhouden dat de verzekeraar aan de verzekerde betaalt, ook niet als hij de bevoegdheid eerder had uitgeoefend.
4. *Te veel betaald (7:954 lid 5).* Wat van de som overblijft, verdelen de anderen naar verhouding van wat hun toekwam.
5. *Onverplicht vergoede schade (7:961 lid 2).* Het lid noemt alleen lid 1. Is door die gelijkstelling sprake van meer verzekeringen, dan telt het onverplicht vergoede bedrag ook mee bij het verhaal van lid 3. Andere lezing: wie onverplicht betaalt, kan "afzonderlijk" voor niets worden
   aangesproken en haalt alles terug bij de anderen.
   Afronding bij lid 3: ieders deel wordt op hele centen bepaald door het oplopende totaal naar beneden af te ronden, zodat de delen samen precies het bedrag zijn. Van 100 over drie gelijke verzekeraars is dat 33, 33 en 34.
6. *De verzekerde vooraan (7:962 lid 2).* Is op de derde niet genoeg te halen, of is hij maar voor een deel aansprakelijk, dan krijgt de verzekerde eerst de schade die de verzekeraar niet vergoedt. Andere lezing: dat geldt alleen als de derde te weinig heeft, en niet als zijn
   schuld zelf kleiner is dan de schade.
7. *Ook door overdracht niet (7:962 lid 3).* "De verzekeraar krijgt geen vordering op" de genoemde personen: ook niet als de verzekerde haar overdraagt. Andere lezing: alleen niet door subrogatie.
8. *Afbreuk aan de uitkering (7:962 lid 3, tweede zin).* Is de persoon aansprakelijk wegens zo'n omstandigheid, dan geldt de uitzondering voor die hele aansprakelijkheid. Andere lezing: alleen voor het bedrag waarmee de uitkering lager zou zijn geweest.
9. *Afwijken (7:963).* Een beding in strijd met lid 1 is nietig; een beding in strijd met lid 2 tot en met 6 vernietigbaar, omdat die leden één kant beschermen (3:40 lid 2), zoals bij 7:943.
10. *Lid 5 naast lid 6 (7:963).* Lid 5 beschermt voor iedereen dat de kosten van 7:957 worden vergoed; lid 6 beschermt alleen de particulier tegen een beding dat die vergoeding met de schade onder de som houdt. Andere lezing: lid 5 laat ook bij een bedrijf geen enkele grens toe.
11. *Het hele lid of artikel (7:963).* Een beding dat een heel lid of artikel opzijzet, en dus ook de beschermde zin of het beschermde lid, wordt naar dat beschermde deel beoordeeld. De uitkomst gaat alleen over dat deel: de rest van het beding blijft in stand als zij er niet onverbrekelijk mee
   samenhangt (3:41, `art3_41_perDeel`). Een beding dat de verzekeraar geen verhaal neemt, zet de bescherming van 7:962 lid 2 en lid 3, eerste zin, niet opzij; het wijkt af van lid 1 en is geldig. Andere lezing: wie heel 7:962 uitsluit, sluit ook die leden uit, en het beding is in zoverre nietig.

**Invoer.** Open normen zoals "te goeder trouw", "redelijke gronden" en "tijdig". Een eigen recht van de benadeelde jegens de verzekeraar "door de wet" (7:954 lid 7) is een bedrag dat wordt ingevuld; de Wet aansprakelijkheidsverzekering motorrijtuigen staat niet in Lean.
Bedragen in centen, naar beneden afgerond.
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (verschuif)

/-! ## De benadeelde en de aansprakelijkheidsverzekeraar (art. 7:954) -/

/-- Een post van de "schade … door dood of letsel" (art. 7:954 lid 1). -/
@[artikel "7:954" 1, artikel "6:107" 1, artikel "6:108" 1]
inductive Persoonsschade where
  /-- Van de gekwetste zelf. -/
  | vanGekwetste
  /-- Van een ander bij letsel (art. 6:107). -/
  | bijLetsel (post : Letselpost)
  /-- Van een ander bij overlijden (art. 6:108). -/
  | bijOverlijden (post : Overlijdenspost)
  deriving DecidableEq, Repr

/-- Moet de verzekerde deze post vergoeden? -/
@[artikel "7:954" 1, artikel "6:107" 1, artikel "6:108" 1]
def Persoonsschade.verschuldigd (aansprakelijk : Bool) : Persoonsschade → Bool
  | .vanGekwetste => aansprakelijk
  | .bijLetsel p => p.vergoed aansprakelijk
  | .bijOverlijden p => p.vergoed aansprakelijk

/-- De schade door dood of letsel waarvoor de verzekerde tegenover één benadeelde aansprakelijk is. -/
@[artikel "7:954" 1]
def persoonsschade (aansprakelijk : Bool) (posten : List (Persoonsschade × Nat)) : Nat := ((posten.filter (·.1.verschuldigd aansprakelijk)).map (·.2)).sum

/-- Een benadeelde met schade door dood of letsel, tegenover de verzekeraar van de aansprakelijke (art. 7:954). -/
@[artikel "7:954" 1, artikel "7:954" 2, artikel "7:954" 7]
structure Letselzaak where
  verzekering : Verzekering := { soort := .aansprakelijkheid false }
  /-- Wie volgens art. 7:941 moet melden: de verzekeringnemer en de tot uitkering gerechtigde. -/
  melders : List Meldingsplichtige := []
  /-- Lid 2: de verzekerde was een rechtspersoon en heeft opgehouden te bestaan. -/
  rechtspersoonVerdwenen : Bool := false
  /-- Lid 2: zijn verplichting tot vergoeding is op een ander overgegaan, bijvoorbeeld door een fusie. -/
  verplichtingOvergegaan : Bool := false
  /-- De schade door dood of letsel van deze benadeelde waarvoor de verzekerde aansprakelijk is. -/
  schade : Nat
  /-- Wat de verzekerde voor die schade in totaal van de verzekeraar heeft te vorderen, nog zonder aftrek van wat al is betaald, bij een te lage som na de verdeling van lid 5. Is er geen uitkering verschuldigd, dan 0. -/
  polis : Nat
  /-- Lid 7: voor dit bedrag is hij al schadeloos gesteld door een ander dan deze verzekeraar, zoals de verzekerde zelf. Het gaat van de schade af en niet van `polis` (lezing 1). -/
  schadeloosGesteld : Nat := 0
  /-- Lid 7: dit bedrag kreeg hij al van deze verzekeraar. Het gaat van de schade en van `polis` af. -/
  alBetaald : Nat := 0
  /-- Lid 7: voor dit bedrag geeft de wet hem een eigen recht op schadevergoeding jegens de verzekeraar, voor zover dat nog niet is betaald; wat daarop is betaald, staat in `alBetaald`. Het gaat van de schade en van `polis` af (lezing 1). -/
  eigenRecht : Nat := 0
  deriving DecidableEq, Repr

namespace Letselzaak

/-- Art. 7:954 lid 1 en 7: het bedrag waarvoor dit artikel geldt (lezing 1). Bij herverzekering geldt het niet (7:927). -/
@[artikel "7:954" 1, artikel "7:954" 7, artikel "7:927"]
def bedrag (z : Letselzaak) : Nat := if z.verzekering.onderTitel && z.verzekering.soort.isAansprakelijkheid then min (z.polis - z.alBetaald - z.eigenRecht) (z.schade - z.schadeloosGesteld - z.alBetaald - z.eigenRecht) else 0

/-- Art. 7:954 lid 2: kan het zonder melding? -/
@[artikel "7:954" 2]
def zonderMelding (z : Letselzaak) : Bool := z.rechtspersoonVerdwenen && !z.verplichtingOvergegaan

/-- Art. 7:954 lid 1 en 2: wat de benadeelde op dag `d` kan verlangen dat de verzekeraar aan hem betaalt. De verzekeringnemer of gerechtigde moet de verwezenlijking hebben gemeld (7:941); een brief van de benadeelde zelf is geen melding "ingevolge artikel 941". -/
@[artikel "7:954" 1, artikel "7:954" 2, artikel "7:954" 7, artikel "7:941" 1]
def teVerlangen (z : Letselzaak) (d : Dag) : Nat := if z.melders.any (·.gemeldOp.any (· ≤ d)) || z.zonderMelding then z.bedrag else 0

/-- Art. 7:954 lid 6: staat dit lid in de weg aan een rechtsvordering tegen de verzekeraar? Ja als de benadeelde er niet voor zorgt dat de verzekerde tijdig in het geding wordt geroepen, behalve in het geval van lid 2. -/
@[artikel "7:954" 6, artikel "7:954" 7]
def nietBevoegdTotEis (z : Letselzaak) (verzekerdeTijdigGeroepen : Bool) : Bool := decide (0 < z.bedrag) && !z.zonderMelding && !verzekerdeTijdigGeroepen

end Letselzaak

/-- Art. 7:954 lid 4, eerste deel: over hoeveel van zijn vordering op de verzekeraar kan de verzekerde beschikken? Niet over het deel voor dood of letsel van de benadeelden ten nadele van wie dat zou zijn (`nadeligVoor`). -/
@[artikel "7:954" 4, artikel "7:954" 7]
def art7_954_lid4_beschikbaar (nadeligVoor : List Letselzaak) (vordering : Nat) : Nat := vordering - (nadeligVoor.map (·.bedrag)).sum

/-- Art. 7:954 lid 4, slot: op hoeveel van die vordering kan beslag worden gelegd? Het deel voor dood of letsel van elke benadeelde is alleen voor hemzelf vatbaar voor beslag. `beslaglegger`: zijn plaats in de lijst `benadeelden`; `none`: een gewone schuldeiser. -/
@[artikel "7:954" 4, artikel "7:954" 7]
def art7_954_lid4_vatbaarVoorBeslag (benadeelden : List Letselzaak) (beslaglegger : Option Nat) (vordering : Nat) : Nat := vordering - ((benadeelden.zipIdx.filter fun (_, i) => beslaglegger != some i).map (·.1.bedrag)).sum

/-- Wat de verzekeraar aan de benadeelde vroeg en wat die deed (art. 7:954 lid 3). -/
@[artikel "7:954" 3]
structure Uitoefeningsvraag where
  /-- Het verzoek om binnen vier weken mede te delen of hij zijn bevoegdheid wil uitoefenen. -/
  verzoek : Option Verzekeraarsmededeling := none
  /-- De dag waarop hij antwoordde dat hij dat wil. -/
  wilUitoefenen : Option Dag := none
  uitgeoefendOp : Option Dag := none
  afstandOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:954 lid 3: is het verzoek op dag `d` tevergeefs geweest (lezing 2)? -/
@[artikel "7:954" 3, artikel "7:933" 1]
def Uitoefeningsvraag.tevergeefs (u : Uitoefeningsvraag) (d : Dag) : Bool := (u.verzoek.bind (·.werktOp)).any fun v => decide (verschuif (v + 4 * 7) < d) && !u.wilUitoefenen.any (· ≤ verschuif (v + 4 * 7))

/-- Art. 7:954 lid 3: bevrijdt de verzekeraar zich door op dag `d` het deel voor dood of letsel aan de verzekerde te betalen? Geldt het artikel niet, dan wel. -/
@[artikel "7:954" 3, artikel "7:954" 7]
def Letselzaak.bevrijdend (z : Letselzaak) (u : Uitoefeningsvraag) (d : Dag) : Bool := z.bedrag == 0 || u.afstandOp.any (· ≤ d) || (!u.uitgeoefendOp.any (· ≤ d) && u.tevergeefs d)

/-- **Het slachtoffer krijgt rechtstreeks betaald wat de dader voor hem van zijn verzekeraar te vorderen heeft**, zodra de dader de schade heeft gemeld. Is er geen dekking, dan is er niets te verlangen. Alleen voor wat nog openstaat, en niet voor wat hij op grond van een eigen recht kan halen. -/
theorem art7_954_lid1_7_rechtstreeks : let z : Letselzaak := { melders := [{ gemeldOp := some 10 }], schade := 1000, polis := 800 }
    z.teVerlangen 10 = 800 ∧ z.teVerlangen 9 = 0 ∧ { z with melders := [] }.teVerlangen 10 = 0 ∧ { z with melders := [{}] }.teVerlangen 10 = 0 ∧ { z with melders := [{}, { gemeldOp := some 10 }] }.teVerlangen 10 = 800 ∧ { z with polis := 0 }.teVerlangen 10 = 0 ∧ { z with polis := 2000 }.teVerlangen 10 = 1000 ∧
    { z with schadeloosGesteld := 300 }.teVerlangen 10 = 700 ∧ { z with eigenRecht := 400 }.teVerlangen 10 = 400 ∧ { z with schadeloosGesteld := 300, eigenRecht := 400 }.teVerlangen 10 = 300 ∧ { z with verzekering := {} }.teVerlangen 10 = 0 := by decide

/-- **Bestaat het bedrijf dat aansprakelijk was niet meer, dan hoeft niemand het te melden en hoeft het ook niet in het geding te worden geroepen.** Nam een ander de verplichting over, dan gelden de gewone eisen. -/
theorem art7_954_lid2_6_verdwenen : let z : Letselzaak := { schade := 1000, polis := 800, rechtspersoonVerdwenen := true }
    z.teVerlangen 1 = 800 ∧ z.nietBevoegdTotEis false = false ∧ { z with verplichtingOvergegaan := true }.teVerlangen 1 = 0 ∧ { z with verplichtingOvergegaan := true }.nietBevoegdTotEis false = true ∧ { z with verplichtingOvergegaan := true }.nietBevoegdTotEis true = false ∧
    { z with rechtspersoonVerdwenen := false }.teVerlangen 1 = 0 ∧ { z with rechtspersoonVerdwenen := false, eigenRecht := 1000 }.nietBevoegdTotEis false = false ∧ { z with rechtspersoonVerdwenen := false, polis := 1 }.nietBevoegdTotEis false = true := by decide

/-- **Betaalt de verzekeraar aan zijn klant zonder het slachtoffer iets te vragen, dan kan hij nog een keer moeten betalen.** Na een schriftelijk verzoek op 2 maart 2026 is hij vrij vanaf 31 maart, als het slachtoffer niet uiterlijk 30 maart zei dat hij zelf betaald wil worden. Viel de
laatste dag op zaterdag 4 april, dan wordt het dinsdag 7 april, na Pasen. -/
theorem art7_954_lid3_vierWeken : let m (a b : Nat) := Datum.nr ⟨2026, a, b⟩; let z : Letselzaak := { schade := 1000, polis := 800 }; let u : Uitoefeningsvraag := { verzoek := some (.brief (m 3 2)) }
    z.bevrijdend {} (m 12 1) = false ∧ z.bevrijdend u (m 3 30) = false ∧ z.bevrijdend u (m 3 31) = true ∧ z.bevrijdend { u with wilUitoefenen := some (m 3 30) } (m 12 1) = false ∧ z.bevrijdend { u with wilUitoefenen := some (m 3 31) } (m 12 1) = true ∧
    z.bevrijdend { u with uitgeoefendOp := some (m 4 1) } (m 3 31) = true ∧ z.bevrijdend { u with uitgeoefendOp := some (m 4 1) } (m 4 1) = false ∧ z.bevrijdend { afstandOp := some (m 3 1) } (m 3 1) = true ∧ z.bevrijdend { afstandOp := some (m 3 1) } (m 2 28) = false ∧
    z.bevrijdend { verzoek := some { Verzekeraarsmededeling.brief (m 3 2) with vorm := .mondeling } } (m 12 1) = false ∧ z.bevrijdend { verzoek := some (.brief (m 3 7)) } (m 4 7) = false ∧ z.bevrijdend { verzoek := some (.brief (m 3 7)) } (m 4 8) = true ∧
    { z with schadeloosGesteld := 1000 }.bevrijdend {} (m 3 1) = true := by decide +kernel

/-- **De dader kan de uitkering voor het letsel niet weggeven, en zijn schuldeisers kunnen er geen beslag op leggen.** Voor het deel dat bijvoorbeeld de auto betreft, kan dat wel. -/
theorem art7_954_lid4_beslag : let z : Letselzaak := { schade := 1000, polis := 800 }
    art7_954_lid4_beschikbaar [z] 1000 = 200 ∧ art7_954_lid4_beschikbaar [] 1000 = 1000 ∧ art7_954_lid4_vatbaarVoorBeslag [z] none 1000 = 200 ∧ art7_954_lid4_vatbaarVoorBeslag [z] (some 0) 1000 = 1000 ∧ art7_954_lid4_vatbaarVoorBeslag [{ z with schadeloosGesteld := 1000 }] none 1000 = 1000 := by decide

/-- **Zijn er twee gewonden, dan houden schuldeisers van de dader van beiden af, en de ene gewonde van de andere.** Van 1000 is 300 voor de eerste en 600 voor de tweede. Een gewone schuldeiser kan op 100 beslag leggen, de eerste gewonde op 400 en de tweede op 700. -/
theorem art7_954_lid4_tweeBenadeelden : let l : List Letselzaak := [{ schade := 300, polis := 300 }, { schade := 600, polis := 600 }]
    [none, some 0, some 1].map (art7_954_lid4_vatbaarVoorBeslag l · 1000) = [100, 400, 700] ∧ art7_954_lid4_beschikbaar l 1000 = 100 := by decide

/-- **Wat de verzekeraar zelf al betaalde, betaalt hij niet nog eens; wat de dader betaalde, telt alleen bij de schade.** Van 1000 schade is 800 gedekt. Na 300 van de verzekeraar blijft 500 te verlangen, na 300 van de dader 700. -/
theorem art7_954_lid7_alBetaald : let z : Letselzaak := { schade := 1000, polis := 800 }
    z.bedrag = 800 ∧ { z with alBetaald := 300 }.bedrag = 500 ∧ { z with schadeloosGesteld := 300 }.bedrag = 700 ∧ { z with polis := 1500, alBetaald := 300 }.bedrag = 700 := by decide

/-- **Of de verzekeraar eerst op het eigen recht betaalt of eerst volgens dit artikel, maakt niet uit.** Bij 1000 schade, 800 dekking en een eigen recht op 400 betaalt hij in totaal 800. Zolang hij op het eigen recht `n` van de `e` betaalt, blijft het bedrag van dit artikel gelijk. -/
theorem art7_954_lid7_volgorde (z : Letselzaak) (e n : Nat) (h : z.eigenRecht = e) (hn : n ≤ e) : { z with eigenRecht := e - n, alBetaald := z.alBetaald + n }.bedrag = z.bedrag ∧
    (let w : Letselzaak := { schade := 1000, polis := 800, eigenRecht := 400 }; w.bedrag = 400 ∧ { w with alBetaald := 400 }.bedrag = 0 ∧ { w with eigenRecht := 0, alBetaald := 400 }.bedrag = 400) := by
  subst h
  refine ⟨?_, by decide⟩
  simp only [Letselzaak.bedrag]
  split
  · omega
  · rfl

/-- **Het slachtoffer kan niet rechtstreeks bij de herverzekeraar terecht.** -/
theorem art7_954_en_927 (z : Letselzaak) (d : Dag) (h : z.verzekering.herverzekering = true) : z.teVerlangen d = 0 := by
  simp [Letselzaak.teVerlangen, Letselzaak.bedrag, Verzekering.onderTitel, h]

/-- **Ook de ouders en de weduwe zijn benadeelden met schade door dood of letsel.** Zij kunnen de affectieschade en het gederfde levensonderhoud rechtstreeks laten betalen, maar kosten die een ander krachtens een verzekering maakte niet. Is de dader niet aansprakelijk, dan is er niets. -/
theorem art7_954_en_6_107_108 : persoonsschade true [(.vanGekwetste, 100)] = 100 ∧ persoonsschade true [(.bijLetsel (.affectieschade .ouder true), 20), (.bijLetsel (.kostenDerde false true), 5)] = 25 ∧ persoonsschade true [(.bijLetsel (.kostenDerde true true), 5)] = 0 ∧
    persoonsschade true [(.bijOverlijden (.levensonderhoud .partnerOfMinderjarigKind), 300), (.bijOverlijden (.affectieschade (.echtgenoot true)), 20)] = 300 ∧
    persoonsschade false [(.vanGekwetste, 100), (.bijLetsel (.affectieschade .ouder true), 20), (.bijOverlijden (.levensonderhoud .partnerOfMinderjarigKind), 300)] = 0 := by decide

/-- **Bij faillissement van de dader heeft het slachtoffer op dit bedrag een voorrecht (3:287), en hij hoeft daar niet op te wachten.** Het rechtstreekse bedrag is gelijk aan het bevoorrechte deel. Een pandrecht op de polis helpt een ander bij geen van beide. -/
theorem art7_954_en_3_287 (schade polis : Nat) (d : Dag) : let z : Letselzaak := { melders := [{ gemeldOp := some d }], schade := schade, polis := polis }
    z.teVerlangen d = (art3_287_opPolis schade polis).1 ∧ art7_954_lid4_beschikbaar [z] (art3_287_opPolis schade polis).1 = 0 ∧ Polisrecht.ander.tegenwerpbaar = false := by
  simp [Letselzaak.teVerlangen, art7_954_lid4_beschikbaar, Letselzaak.bedrag, Verzekering.onderTitel, Verzekeringssoort.isAansprakelijkheid, art3_287_opPolis, Polisrecht.tegenwerpbaar, Nat.min_comm]

/-! ## Te weinig voor alle benadeelden (art. 7:954 lid 5) -/

/-- De schade van één benadeelde waarvoor de verzekerde aansprakelijk is, of het deel van de uitkering daarvoor (art. 7:954 lid 5). -/
@[artikel "7:954" 5]
structure Benadeeldenschade where
  doodOfLetsel : Nat := 0
  ander : Nat := 0
  deriving DecidableEq, Repr

def Benadeeldenschade.totaal (b : Benadeeldenschade) : Nat := b.doodOfLetsel + b.ander

/-- Art. 7:954 lid 5, eerste zin: het deel van de uitkering voor elke benadeelde en voor elk van beide schadesoorten. Is de verzekerde som te laag, dan krijgt alles hetzelfde evenredige deel. -/
@[artikel "7:954" 5, artikel "7:955" 1]
def art7_954_lid5_toerekening (som : Nat) (schaden : List Benadeeldenschade) : List Benadeeldenschade :=
  let totaal := (schaden.map (·.totaal)).sum
  let deel (x : Nat) := if totaal ≤ som then x else som * x / totaal
  schaden.map fun b => { doodOfLetsel := deel b.doodOfLetsel, ander := deel b.ander }

/-- Art. 7:954 lid 5, tweede zin: wat de andere benadeelden nog krijgen als de verzekeraar al `betaald` heeft aan één van hen of aan de verzekerde. Kende hij hun vorderingen niet en was hij te goeder trouw, dan alleen wat van de som over is (lezing 4). `delen`: wat hun volgens de eerste zin toekwam. -/
@[artikel "7:954" 5]
def art7_954_lid5_anderen (som betaald : Nat) (onbekend teGoederTrouw : Bool) (delen : List Nat) : List Nat := if onbekend && teGoederTrouw then verdeelGroep (som - betaald) delen else delen

/-- Art. 7:954 lid 5, derde zin: hoeveel van de gevraagde betaling kan de verzekeraar opschorten? Alleen wat door de verdeling van de eerste zin op redelijke gronden twijfelachtig is; `zeker`: wat hij in elk geval moet betalen. -/
@[artikel "7:954" 5]
def art7_954_lid5_opTeSchorten (gevraagd zeker : Nat) (redelijkeTwijfelDoorVerdeling : Bool) : Nat := if redelijkeTwijfelDoorVerdeling then gevraagd - zeker else 0

/-- **Is er 100 voor 200 schade, dan krijgt ieder de helft, en het letsel gaat niet voor de auto.** Wie allebei heeft, kan alleen het deel voor het letsel rechtstreeks laten betalen. Is er genoeg, dan krijgt ieder alles. -/
theorem art7_954_lid5_verdeling : let b : List Benadeeldenschade := [{ doodOfLetsel := 100, ander := 40 }, { ander := 60 }]
    art7_954_lid5_toerekening 100 b = [{ doodOfLetsel := 50, ander := 20 }, { ander := 30 }] ∧ art7_954_lid5_toerekening 200 b = b ∧
    (art7_954_lid5_toerekening 100 b).map (fun x => ({ melders := [{ gemeldOp := some 1 }], schade := 100, polis := x.doodOfLetsel } : Letselzaak).teVerlangen 1) = [50, 0] ∧ art7_954_lid5_toerekening 199 b = [{ doodOfLetsel := 99, ander := 39 }, { ander := 59 }] := by decide

/-- De twee schadesoorten van elke benadeelde achter elkaar. -/
def Benadeeldenschade.soorten (l : List Benadeeldenschade) : List Nat := l.flatMap fun b => [b.doodOfLetsel, b.ander]

theorem Benadeeldenschade.soorten_som (l : List Benadeeldenschade) : (Benadeeldenschade.soorten l).sum = (l.map (·.totaal)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [Benadeeldenschade.soorten] at ih
    simp only [Benadeeldenschade.soorten, List.flatMap_cons, List.cons_append, List.nil_append, List.sum_cons, List.map_cons, Benadeeldenschade.totaal, ih]
    omega

/-- **De verdeling is die tussen gelijke schuldeisers (3:277)**, met elke schadesoort als eigen vordering. Hoeveel benadeelden er ook zijn, er gaat nooit meer uit dan de som. -/
theorem art7_954_lid5_en_3_277 (som : Nat) (l : List Benadeeldenschade) : Benadeeldenschade.soorten (art7_954_lid5_toerekening som l) = verdeelGroep som (Benadeeldenschade.soorten l) ∧ ((art7_954_lid5_toerekening som l).map (·.totaal)).sum ≤ som := by
  have h : Benadeeldenschade.soorten (art7_954_lid5_toerekening som l) = verdeelGroep som (Benadeeldenschade.soorten l) := by
    by_cases h : (l.map (·.totaal)).sum ≤ som
    · simp [art7_954_lid5_toerekening, verdeelGroep, Benadeeldenschade.soorten_som, h]
    · simp [art7_954_lid5_toerekening, verdeelGroep, evenredig, Benadeeldenschade.soorten_som, h]
      simp [Benadeeldenschade.soorten, List.flatMap_map, List.map_flatMap]
  refine ⟨h, ?_⟩
  rw [← Benadeeldenschade.soorten_som, h]
  exact verdeelGroep_nietMeer _ _

/-- **Wist de verzekeraar niet van het tweede slachtoffer, dan hoeft hij niet meer te betalen dan de som.** Wist hij het wel, of was hij niet te goeder trouw, dan krijgt dat slachtoffer toch zijn volle deel. Twee anderen verdelen wat over is. -/
theorem art7_954_lid5_goedeTrouw : art7_954_lid5_anderen 100 80 true true [50] = [20] ∧ art7_954_lid5_anderen 100 80 false true [50] = [50] ∧ art7_954_lid5_anderen 100 80 true false [50] = [50] ∧ art7_954_lid5_anderen 100 50 true true [50] = [50] ∧
    art7_954_lid5_anderen 100 80 true true [30, 10] = [15, 5] ∧ art7_954_lid5_opTeSchorten 100 30 true = 70 ∧ art7_954_lid5_opTeSchorten 100 30 false = 0 := by decide

/-- **Volgens 6:107 lid 4 mogen ouders de gekwetste niet in de weg zitten, en 7:954 lid 5 deelt gewoon naar verhouding.** Met een som van 100, een gekwetste met 100 schade en een ouder met 25 krijgt de gekwetste volgens het eerste alles en volgens het tweede 80. -/
theorem art7_954_lid5_en_6_107 : art6_107_lid4_verdeling 100 100 25 = (100, 0) ∧ art7_954_lid5_toerekening 100 [{ doodOfLetsel := 100 }, { doodOfLetsel := 25 }] = [{ doodOfLetsel := 80 }, { doodOfLetsel := 20 }] := by decide

/-! ## Dezelfde schade bij meer verzekeraars (art. 7:961) -/

/-- Een verzekeraar bij wie dezelfde schade is verzekerd (art. 7:961). -/
@[artikel "7:961" 1, artikel "7:961" 2, artikel "7:961" 3]
structure Medeverzekeraar where
  /-- Waarvoor hij afzonderlijk kan worden aangesproken. -/
  aanspreekbaar : Nat := 0
  /-- Lid 2: wat hij van deze schade onverplicht vergoedt. -/
  onverplicht : Nat := 0
  /-- Wat hij aan de verzekerde betaalde. -/
  betaald : Nat := 0
  /-- Lid 3: zijn redelijke kosten tot het vaststellen van de schade. -/
  vaststelling : Nat := 0
  /-- Lid 3: zijn redelijke kosten van verweer in en buiten rechte. -/
  verweer : Nat := 0
  deriving DecidableEq, Repr

/-- Het bedrag waarmee hij meetelt (lezing 5). -/
@[artikel "7:961" 2, artikel "7:961" 3]
def Medeverzekeraar.gewicht (v : Medeverzekeraar) : Nat := v.aanspreekbaar + v.onverplicht

/-- Art. 7:961 lid 1 en 2: is dezelfde schade "door meer dan een verzekering" gedekt? -/
@[artikel "7:961" 1, artikel "7:961" 2]
def art7_961_samenloop (vs : List Medeverzekeraar) : Bool := decide (1 < (vs.filter fun v => decide (0 < v.gewicht)).length)

/-- Art. 7:961 lid 1 met 7:960: wat de verzekerde van deze verzekeraar kan vragen als hij van de anderen al `ontvangen` kreeg. Hij kiest wie hij aanspreekt, maar krijgt bij elkaar niet meer dan 7:960 toelaat. -/
@[artikel "7:961" 1, artikel "7:960"]
def Medeverzekeraar.teVragen (v : Medeverzekeraar) (t : Taxatie) (grens schade ontvangen : Nat) : Nat := min v.aanspreekbaar (t.vergoeding grens schade - ontvangen)

/-- Art. 7:961 lid 1, tweede zin: mag de aangesproken verzekeraar opschorten? Tot de verzekerde de andere verzekeringen heeft genoemd. -/
@[artikel "7:961" 1]
def art7_961_magOpschorten (vs : List Medeverzekeraar) (andereGenoemd : Bool) : Bool := art7_961_samenloop vs && !andereGenoemd

/-- Verdeelt `bedrag` naar gewicht zonder rest: ieders deel is het verschil tussen twee oplopende totalen, elk naar beneden afgerond (lezing 5). `totaal`: alle gewichten samen; `voor`: de gewichten van wie al is geweest. -/
def verdeelZonderRest (bedrag totaal : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | voor, g :: gs => (bedrag * (voor + g) / totaal - bedrag * voor / totaal) :: verdeelZonderRest bedrag totaal (voor + g) gs

/-- Art. 7:961 lid 3: het onderling verhaal over een bedrag dat ieder droeg, zoals de betaalde schade. Alleen verzekeraars die de schade dekken doen mee, en ieder draagt naar evenredigheid. Uitkomst per verzekeraar: (wat hij van de anderen ontvangt, wat hij nog bijdraagt). -/
@[artikel "7:961" 3]
def art7_961_verhaal (vs : List Medeverzekeraar) (droeg : Medeverzekeraar → Nat) : List (Nat × Nat) :=
  let gedragen := vs.map fun v => if v.gewicht = 0 then 0 else droeg v
  let gewichten := vs.map (·.gewicht)
  List.zipWith (fun deel g => (g - deel, deel - g)) (verdeelZonderRest gedragen.sum gewichten.sum 0 gewichten) gedragen

/-- Art. 7:961 lid 3, eerste zin: het verhaal over de betaalde schade. -/
@[artikel "7:961" 3]
def art7_961_schadeverhaal (vs : List Medeverzekeraar) : List (Nat × Nat) := art7_961_verhaal vs (·.betaald)

/-- Art. 7:961 lid 3, tweede zin: "op gelijke voet" het verhaal over de redelijke kosten van vaststelling en verweer. -/
@[artikel "7:961" 3]
def art7_961_kostenverhaal (vs : List Medeverzekeraar) : List (Nat × Nat) := art7_961_verhaal vs fun v => v.vaststelling + v.verweer

/-- Art. 7:961 lid 3, derde zin: schendt de verzekerde met een gedraging zijn plicht tegenover een verzekeraar? Zij moet afbreuk doen aan het onderling verhaal, en dat ten koste van deze verzekeraar. -/
@[artikel "7:961" 3]
def art7_961_lid3_geschonden (doetAfbreuk tenKosteVanDeze : Bool) : Bool := doetAfbreuk && tenKosteVanDeze

/-- Art. 7:961 lid 4: zijn bij dezelfde verzekering meer verzekeraars betrokken, dan is ieder hoogstens aansprakelijk voor zijn evenredig deel van het totaal. -/
@[artikel "7:961" 4]
def art7_961_lid4_delen (totaal : Nat) (aandelen : List Nat) : List Nat := evenredig totaal aandelen

/-- **Wie zijn koffer bij twee verzekeraars heeft verzekerd, kiest wie hij aanspreekt, maar krijgt zijn schade één keer.** Betaalde de eerste al 60 van de 100, dan kan hij bij de tweede nog 40 vragen. -/
theorem art7_961_lid1_koffer : let v : Medeverzekeraar := { aanspreekbaar := 80 }
    v.teVragen .geen 100 100 0 = 80 ∧ v.teVragen .geen 100 100 60 = 40 ∧ v.teVragen .geen 100 100 100 = 0 ∧ v.teVragen .geen 100 130 60 = 40 ∧ v.teVragen (.doorDeskundige true) 100 130 60 = 70 ∧ ({ onverplicht := 80 } : Medeverzekeraar).teVragen .geen 100 100 0 = 0 := by decide

/-- **De verzekeraar mag wachten tot hij weet wie er nog meer verzekerde.** Dat geldt ook als de ander uit coulance betaalt. Is er maar één verzekering, dan geldt dit niet. -/
theorem art7_961_lid1_2_opschorten : let v : Medeverzekeraar := { aanspreekbaar := 80 }
    art7_961_magOpschorten [v, v] false = true ∧ art7_961_magOpschorten [v, v] true = false ∧ art7_961_magOpschorten [v, {}] false = false ∧ art7_961_magOpschorten [v, { onverplicht := 1 }] false = true ∧ art7_961_magOpschorten [v] false = false := by decide

/-- **De verzekeraar die alles betaalde, haalt bij de ander diens deel terug.** Kon de een voor 100 en de ander voor 50 worden aangesproken, dan draagt de ander een derde, ook van de kosten van de expert en van het verweer. Wie onverplicht 30 gaf, telt voor 30 mee: van 100 draagt hij 24, en hij krijgt 6 terug. -/
theorem art7_961_lid3_verhaal : let a : Medeverzekeraar := { aanspreekbaar := 100, betaald := 90, vaststelling := 20, verweer := 10 }; let b : Medeverzekeraar := { aanspreekbaar := 50 }
    art7_961_schadeverhaal [a, b] = [(30, 0), (0, 30)] ∧ art7_961_kostenverhaal [a, b] = [(10, 0), (0, 10)] ∧ art7_961_schadeverhaal [a, { b with betaald := 15 }] = [(20, 0), (0, 20)] ∧ art7_961_schadeverhaal [{ a with betaald := 70 }, { onverplicht := 30, betaald := 30 }] = [(0, 6), (6, 0)] ∧
    art7_961_kostenverhaal [a, { b with verweer := 30 }] = [(0, 10), (10, 0)] ∧ art7_961_lid3_geschonden true true = true ∧ art7_961_lid3_geschonden true false = false ∧ art7_961_lid3_geschonden false true = false := by decide

/-- **Een verzekeraar die de schade niet dekt, staat buiten het verhaal.** Hij draagt niets bij en krijgt ook zijn eigen kosten niet vergoed, want zijn er geen twee verzekeringen die dekken, dan is er geen onderling verhaal. -/
theorem art7_961_lid3_alleenDekkend (a b : Medeverzekeraar) (ha : 0 < a.gewicht) (hb : b.gewicht = 0) : art7_961_samenloop [a, b] = false ∧ art7_961_schadeverhaal [a, b] = [(0, 0), (0, 0)] ∧ art7_961_kostenverhaal [a, b] = [(0, 0), (0, 0)] ∧
    art7_961_kostenverhaal [{ aanspreekbaar := 100 }, { vaststelling := 50 }, { aanspreekbaar := 100, verweer := 20 }] = [(0, 10), (0, 0), (10, 0)] := by
  have h0 : a.gewicht ≠ 0 := by omega
  refine ⟨by simp [art7_961_samenloop, ha, hb], ?_, ?_, by decide⟩ <;> simp [art7_961_schadeverhaal, art7_961_kostenverhaal, art7_961_verhaal, verdeelZonderRest, hb, h0, Nat.mul_div_cancel _ ha]

theorem verdeelZonderRest_som (b t : Nat) (gs : List Nat) (voor : Nat) : (verdeelZonderRest b t voor gs).sum + b * voor / t = b * (voor + gs.sum) / t := by
  induction gs generalizing voor with
  | nil => simp [verdeelZonderRest]
  | cons g gs ih =>
    have h := ih (voor + g)
    have hm : b * voor / t ≤ b * (voor + g) / t := Nat.div_le_div_right (Nat.mul_le_mul_left b (Nat.le_add_right voor g))
    simp only [verdeelZonderRest, List.sum_cons]
    rw [← Nat.add_assoc voor g gs.sum, ← h]; omega

theorem verdeelZonderRest_lengte (b t : Nat) (gs : List Nat) (voor : Nat) : (verdeelZonderRest b t voor gs).length = gs.length := by
  induction gs generalizing voor with
  | nil => rfl
  | cons g gs ih => simp [verdeelZonderRest, ih]

theorem verhaal_saldo (ds gs : List Nat) (h : ds.length = gs.length) : let l := List.zipWith (fun deel g => (g - deel, deel - g)) ds gs
    (l.map (·.1)).sum + ds.sum = (l.map (·.2)).sum + gs.sum := by
  induction ds generalizing gs with
  | nil => cases gs with
    | nil => rfl
    | cons g gs => simp at h
  | cons d ds ih => cases gs with
    | nil => simp at h
    | cons g gs =>
      have := ih gs (by simpa using h)
      simp only [List.zipWith_cons_cons, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- **Wat de een ontvangt, is precies wat de anderen bijdragen**, hoeveel verzekeraars er ook zijn en wat er ook wordt verdeeld. Betaalt van drie gelijke verzekeraars de eerste 100, dan krijgt hij 67 terug: 33 van de een en 34 van de ander. -/
theorem art7_961_lid3_sluitend (vs : List Medeverzekeraar) (f : Medeverzekeraar → Nat) : ((art7_961_verhaal vs f).map (·.1)).sum = ((art7_961_verhaal vs f).map (·.2)).sum ∧
    (let v : Medeverzekeraar := { aanspreekbaar := 100 }; art7_961_schadeverhaal [{ v with betaald := 100 }, v, v] = [(67, 0), (0, 33), (0, 34)]) := by
  refine ⟨?_, by decide⟩
  have hs : ∀ l : List Medeverzekeraar, (l.map (·.gewicht)).sum = 0 → (l.map fun v => if v.gewicht = 0 then 0 else f v).sum = 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons v l ih =>
      intro h
      simp only [List.map_cons, List.sum_cons] at h ⊢
      have h1 : v.gewicht = 0 := by omega
      simp [h1, ih (by omega)]
  have hz := verhaal_saldo (verdeelZonderRest (vs.map fun v => if v.gewicht = 0 then 0 else f v).sum (vs.map (·.gewicht)).sum 0 (vs.map (·.gewicht))) (vs.map fun v => if v.gewicht = 0 then 0 else f v) (by simp [verdeelZonderRest_lengte])
  have hd := verdeelZonderRest_som (vs.map fun v => if v.gewicht = 0 then 0 else f v).sum (vs.map (·.gewicht)).sum (vs.map (·.gewicht)) 0
  have hv : (verdeelZonderRest (vs.map fun v => if v.gewicht = 0 then 0 else f v).sum (vs.map (·.gewicht)).sum 0 (vs.map (·.gewicht))).sum = (vs.map fun v => if v.gewicht = 0 then 0 else f v).sum := by
    rcases Nat.eq_zero_or_pos (vs.map (·.gewicht)).sum with h | h
    · have := hs vs h
      simp only [this, Nat.zero_mul, Nat.zero_div, Nat.add_zero] at hd ⊢; exact hd
    · simpa [Nat.mul_div_cancel _ h] using hd
  simp only [art7_961_verhaal]
  simp only at hz
  omega

/-- **Het onderling verhaal is dat van hoofdelijke schuldenaren (6:10 en 6:12).** Betaalt de eerste alles, dan draagt de tweede precies bij wat een medeschuldenaar met dat aandeel zou bijdragen. -/
theorem art7_961_lid3_en_6_10 (a c betaald : Nat) (ha : 0 < a) : let eigen := betaald * a / (a + c)
    art7_961_schadeverhaal [{ aanspreekbaar := a, betaald := betaald }, { aanspreekbaar := c }] = [(betaald - eigen, 0), (0, (art6_10_bijdrage betaald eigen (betaald - eigen) betaald 0 false).1)] ∧ (art6_10_bijdrage betaald eigen (betaald - eigen) betaald 0 false).1 = art6_12_subrogatie betaald eigen (betaald - eigen) := by
  have h1 : a ≠ 0 := by omega
  have h2 : betaald * a / (a + c) ≤ betaald := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_add_right a c))
  refine ⟨?_, rfl⟩
  simp [art7_961_schadeverhaal, art7_961_verhaal, verdeelZonderRest, Medeverzekeraar.gewicht, art6_10_bijdrage, h1, Nat.mul_div_cancel _ (show 0 < a + c by omega), Nat.sub_eq_zero_of_le h2]

/-- **Tekenen twee verzekeraars samen op één polis, dan moet de verzekerde bij allebei aankloppen.** Bij twee losse polissen kan hij er een voor de hele schade aanspreken. -/
theorem art7_961_lid4_samenOpPolis (t : Nat) (l : List Nat) : art7_961_lid4_delen 100 [60, 40] = [60, 40] ∧ art7_961_lid4_delen 50 [60, 40] = [30, 20] ∧ (art7_961_lid4_delen t l).sum ≤ t ∧ ({ aanspreekbaar := 100 } : Medeverzekeraar).teVragen .geen 100 100 0 = 100 := by
  exact ⟨by decide, by decide, evenredig_nietMeer t l, by decide⟩

/-! ## De verzekeraar in de plaats van de verzekerde (art. 7:962) -/

/-- De aansprakelijke derde, gezien vanuit een verzekerde (art. 7:962 lid 3). -/
@[artikel "7:962" 3]
inductive Verhaalsderde where
  | verzekeringnemer
  | medeVerzekerde
  /-- Echtgenoot of geregistreerde partner. -/
  | partner (relatie : Relatie)
  /-- "de andere levensgezel" -/
  | levensgezel
  | bloedverwant (v : Verwantschap)
  /-- Een werknemer van de verzekerde. -/
  | werknemer
  /-- De werkgever van de verzekerde. -/
  | werkgever
  /-- Iemand in dienst van dezelfde werkgever als de verzekerde. -/
  | collega
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 7:962 lid 3, eerste zin: krijgt de verzekeraar op deze persoon in beginsel geen vordering? Van tafel en bed gescheiden of gescheiden echtgenoten, en bloedverwanten in de zijlijn, zijn niet beschermd. -/
@[artikel "7:962" 3, artikel "1:3" 1]
def Verhaalsderde.beschermd : Verhaalsderde → Bool
  | .verzekeringnemer | .medeVerzekerde | .levensgezel | .werknemer | .werkgever | .collega => true
  | .partner r => r.titel6
  | .bloedverwant v => v.rechteLijn
  | .buitenstaander => false

/-- De omstandigheid waarvoor de derde tegenover de verzekerde aansprakelijk is (art. 7:962 lid 3, tweede zin). -/
@[artikel "7:962" 3]
inductive Verhaalsomstandigheid where
  /-- Zijn eigen schuld aan de schade. -/
  | schuld (s : Schadeschuld)
  /-- Iets anders. `uitkeringDan`: wat de verzekeraar had uitgekeerd als het aan de verzekerde was toe te rekenen. -/
  | ander (uitkeringDan : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:962 lid 3, tweede zin: zou deze omstandigheid afbreuk hebben gedaan aan de uitkering als zij aan de verzekerde was toe te rekenen? Bij schuld zegt 7:952 dat, met wat de polis toch dekt. -/
@[artikel "7:962" 3, artikel "7:952"]
def Verhaalsomstandigheid.doetAfbreuk (uitkering : Nat) (tochGedekt : Schadeschuld → Bool) : Verhaalsomstandigheid → Bool
  | .schuld s => art7_952_uitgesloten 0 [(0, s)] tochGedekt
  | .ander dan => decide (dan < uitkering)

/-- Hoe de verzekeraar de vordering kreeg (art. 7:962 lid 2). -/
@[artikel "7:962" 1, artikel "7:962" 2]
inductive Verhaalsweg where
  | subrogatie
  /-- De verzekerde droeg de vordering voor dit bedrag aan hem over. -/
  | overdracht (bedrag : Nat)
  deriving DecidableEq, Repr

/-- Schade die de verzekeraar vergoedde en waarvoor een derde aansprakelijk is (art. 7:962). -/
@[artikel "7:962" 1, artikel "7:962" 2, artikel "7:962" 3]
structure Verzekeraarsverhaal where
  /-- De schade van de verzekerde. -/
  schade : Nat
  /-- Wat de verzekeraar daarvan vergoedde, "al dan niet verplicht". -/
  vergoed : Nat
  /-- De vordering tot schadevergoeding van de verzekerde op de derde. -/
  vordering : Nat
  /-- Lid 1: die vordering komt zelf uit een verzekering; dan geldt art. 7:961 en niet dit artikel. -/
  uitVerzekering : Bool := false
  weg : Verhaalsweg := .subrogatie
  derde : Verhaalsderde := .buitenstaander
  omstandigheid : Verhaalsomstandigheid := .schuld .onvoorzichtigheid
  /-- Welke schuld de polis ondanks 7:952 dekt. -/
  tochGedekt : Schadeschuld → Bool := fun _ => false
  /-- De regel waarop de aansprakelijkheid berust (art. 6:197). -/
  regel : Aansprakelijkheidsregel := .boek6 162
  /-- Art. 6:197 lid 2: de uitkering betreft de aansprakelijkheid van de verzekerde, en de derde was mede aansprakelijk. -/
  aansprakelijkheidsverzekering : Bool := false

namespace Verzekeraarsverhaal

/-- Art. 7:962 lid 1: het bedrag dat op de verzekeraar overgaat "voor zover deze … die schade vergoedt", of dat hem is overgedragen; nog zonder lid 3 en art. 6:197. -/
@[artikel "7:962" 1, artikel "7:962" 2]
def overgegaan (v : Verzekeraarsverhaal) : Nat := match v.weg with
  | .subrogatie => if v.uitVerzekering then 0 else min (min v.vergoed v.schade) v.vordering
  | .overdracht b => min b v.vordering

/-- Art. 7:962 lid 3: staat de persoon van de derde in de weg (lezing 7 en 8)? -/
@[artikel "7:962" 3]
def derdeBeschermd (v : Verzekeraarsverhaal) : Bool := v.derde.beschermd && !v.omstandigheid.doetAfbreuk v.vergoed v.tochGedekt

/-- Art. 7:962 lid 1 en 3 met art. 6:197 lid 2 en 3: de vordering die de verzekeraar krijgt. -/
@[artikel "7:962" 1, artikel "7:962" 3, artikel "6:197" 2, artikel "6:197" 3]
def gekregen (v : Verzekeraarsverhaal) : Nat := if v.derdeBeschermd || !(Verhaalzoeker.verzekeraar v.aansprakelijkheidsverzekering).kanVerhalen v.regel (v.weg != .subrogatie) then 0 else v.overgegaan

/-- Art. 7:962 lid 2: wat de verzekeraar kan innen als bij de derde `beschikbaar` te halen is. De schade die hij niet vergoedde, gaat voor (lezing 6). -/
@[artikel "7:962" 2]
def teInnen (v : Verzekeraarsverhaal) (beschikbaar : Nat) : Nat := min v.gekregen (min v.vordering beschikbaar - (v.schade - v.vergoed))

end Verzekeraarsverhaal

/-- **De verzekeraar die de deuk betaalt, krijgt de vordering op de veroorzaker, tot wat hij betaalde.** Ook als hij niet hoefde te betalen. Meer dan de schade of dan de vordering gaat niet over, en een vordering op een andere verzekeraar ook niet. -/
theorem art7_962_lid1_deuk : let v : Verzekeraarsverhaal := { schade := 1000, vergoed := 800, vordering := 1000 }
    v.gekregen = 800 ∧ { v with vergoed := 1200 }.gekregen = 1000 ∧ { v with vordering := 500 }.gekregen = 500 ∧ { v with uitVerzekering := true }.gekregen = 0 ∧ { v with weg := .overdracht 900 }.gekregen = 900 ∧ { v with weg := .overdracht 1100 }.gekregen = 1000 := by decide

/-- **De verzekerde gaat voor.** Van 1000 schade vergoedde de verzekeraar 800. Is bij de dader maar 600 te halen, dan krijgt de verzekerde eerst zijn 200 en de verzekeraar 400. Hetzelfde geldt als de dader maar voor 600 aansprakelijk is, en voor een vordering die hij kocht. -/
theorem art7_962_lid2_verzekerdeVooraan : let v : Verzekeraarsverhaal := { schade := 1000, vergoed := 800, vordering := 1000 }
    v.teInnen 600 = 400 ∧ v.teInnen 1000 = 800 ∧ v.teInnen 200 = 0 ∧ { v with vordering := 600 }.teInnen 1000 = 400 ∧ { v with weg := .overdracht 1000 }.teInnen 600 = 400 := by decide

/-- **Nooit ten nadele van de verzekerde**: wat de verzekeraar int, laat altijd genoeg over voor de schade die hij niet vergoedde, als dat er was. -/
theorem art7_962_lid2_nooitTenNadele (v : Verzekeraarsverhaal) (b : Nat) (h : v.schade - v.vergoed ≤ min v.vordering b) : (v.schade - v.vergoed) + v.teInnen b ≤ min v.vordering b := by
  simp only [Verzekeraarsverhaal.teInnen]; omega

/-- **Geen verhaal op wie dicht bij de verzekerde staat**: partner, ouders, kinderen, kleinkinderen, werkgever, werknemers en collega's. Wel op een broer, een neef of een ex. Ook een overgedragen vordering helpt de verzekeraar niet. -/
theorem art7_962_lid3_kring : let krijgt (d : Verhaalsderde) (w : Verhaalsweg) := ({ schade := 1000, vergoed := 800, vordering := 1000, derde := d, weg := w } : Verzekeraarsverhaal).gekregen
    (∀ d ∈ [Verhaalsderde.verzekeringnemer, .medeVerzekerde, .partner .gehuwd, .partner .geregistreerd, .levensgezel, .bloedverwant ⟨1, 0⟩, .bloedverwant ⟨0, 2⟩, .werknemer, .werkgever, .collega], krijgt d .subrogatie = 0 ∧ krijgt d (.overdracht 800) = 0) ∧
    (∀ d ∈ [Verhaalsderde.partner .tafelEnBedGescheiden, .partner .geeindigd, .bloedverwant ⟨1, 1⟩, .bloedverwant ⟨2, 1⟩, .buitenstaander], krijgt d .subrogatie = 800) := by decide

/-- **Steekt de zoon het huis expres in brand, dan kan de verzekeraar wel bij hem terecht**, want ook de eigenaar had na eigen opzet niets gekregen. Bij een ongelukje niet. Dekt de polis roekeloosheid, dan is een roekeloze zoon ook veilig. Een andere omstandigheid telt alleen als de uitkering
daardoor lager was geworden. -/
theorem art7_962_lid3_opzet : let v : Verzekeraarsverhaal := { schade := 1000, vergoed := 800, vordering := 1000, derde := .bloedverwant ⟨0, 1⟩ }
    v.gekregen = 0 ∧ { v with omstandigheid := .schuld .opzet }.gekregen = 800 ∧ { v with omstandigheid := .schuld .roekeloosheid }.gekregen = 800 ∧ { v with omstandigheid := .schuld .roekeloosheid, tochGedekt := (· == Schadeschuld.roekeloosheid) }.gekregen = 0 ∧
    { v with omstandigheid := .ander 799 }.gekregen = 800 ∧ { v with omstandigheid := .ander 800 }.gekregen = 0 := by decide

/-- Art. 7:962 lid 1, tweede zin: schendt de verzekerde zijn plicht door op dag `op` iets te doen dat afbreuk doet aan het recht van de verzekeraar tegen de derde? Pas nadat het risico zich heeft verwezenlijkt. -/
@[artikel "7:962" 1]
def art7_962_lid1_geschonden (r : Verzekeringsrisico) (op : Dag) (doetAfbreuk : Bool) : Bool := r.verwezenlijktOp.any (· ≤ op) && doetAfbreuk

/-- **Wie na de aanrijding de dader zijn schuld kwijtscheldt, benadeelt zijn verzekeraar; wie vooraf met een verhuizer afsprak dat die niet aansprakelijk is, niet.** Anders dan bij 6:154 maakt niet uit of de verzekeraar op dat recht mocht rekenen. -/
theorem art7_962_lid1_kwijtschelden : let r : Verzekeringsrisico := { verwezenlijktOp := some 10 }
    art7_962_lid1_geschonden r 10 true = true ∧ art7_962_lid1_geschonden r 9 true = false ∧ art7_962_lid1_geschonden r 10 false = false ∧ art7_962_lid1_geschonden {} 10 true = false ∧ art6_154_geschonden (Subrogatiegrond.eigenGoedVerbonden.overgegaan 1000 0) true false = false := by decide

/-- **Zonder dit artikel trad de verzekeraar niet in de plaats van zijn klant.** Betalen wat je zelf verschuldigd bent, staat niet tussen de gronden van 6:150. Met dit artikel krijgt hij bij volledige aansprakelijkheid evenveel als de derde die daar wel genoemd is. -/
theorem art7_962_en_6_150 (s u : Nat) (h : u ≤ s) : Subrogatiegrond.geen.overgegaan u 0 = 0 ∧ ({ schade := s, vergoed := u, vordering := s } : Verzekeraarsverhaal).gekregen = Subrogatiegrond.goedUitgewonnen.overgegaan u 0 := by
  simp [Verzekeraarsverhaal.gekregen, Verzekeraarsverhaal.derdeBeschermd, Verhaalsderde.beschermd, Verhaalzoeker.kanVerhalen, Aansprakelijkheidsregel.alleenVoorSlachtoffer, Verzekeraarsverhaal.overgegaan, Subrogatiegrond.overgegaan, Subrogatiegrond.gaatOver]
  omega

/-- **Valt er een dakpan op de auto, dan krijgt de eigenaar zijn schade van de huiseigenaar vergoed, maar zijn verzekeraar niets (6:174 en 6:197).** Ook niet als de verzekerde zijn vordering overdraagt. Bij een bijtende hond (6:179) wel. Betaalt een aansprakelijkheidsverzekeraar en is een ander
mede aansprakelijk, dan kan hij ook bij de dakpan verhaal nemen. -/
theorem art7_962_en_6_197 : let v : Verzekeraarsverhaal := { schade := 1000, vergoed := 800, vordering := 1000, regel := .boek6 174 }
    v.gekregen = 0 ∧ { v with weg := .overdracht 800 }.gekregen = 0 ∧ { v with regel := .boek6 179 }.gekregen = 800 ∧ { v with aansprakelijkheidsverzekering := true }.gekregen = 800 := by decide

/-- **De zorgverzekeraar kan de ziekenhuisrekening niet als derde verhalen (6:107 lid 1 onder a), maar wel in de plaats van het slachtoffer.** Artikel 6:107 sluit kosten krachtens een verzekering uit; de eigen vordering van het slachtoffer gaat over. -/
theorem art7_962_en_6_107 (k : Nat) : (Letselpost.kostenDerde true true).vergoed true = false ∧ ({ schade := k, vergoed := k, vordering := k } : Verzekeraarsverhaal).gekregen = k := by
  simp [Letselpost.vergoed, Verzekeraarsverhaal.gekregen, Verzekeraarsverhaal.derdeBeschermd, Verhaalsderde.beschermd, Verhaalzoeker.kanVerhalen, Aansprakelijkheidsregel.alleenVoorSlachtoffer, Verzekeraarsverhaal.overgegaan]

/-- **De eigen schuld van de verzekerde raakt ook zijn verzekeraar (6:101), maar de verzekerde verliest daardoor niets extra's.** Droegen dader en verzekerde evenveel bij aan 1000 schade, dan is de vordering 500. Van de 700 die hij vergoedde, haalt de verzekeraar 200 terug; de
verzekerde krijgt de andere 300 en heeft zo alles. -/
theorem art7_962_en_6_101 : let v : Verzekeraarsverhaal := { schade := 1000, vergoed := 700, vordering := ({ benadeelde := 1 } : EigenSchuld).vergoeding 1000 }
    v.vordering = 500 ∧ v.teInnen 1000 = 200 ∧ v.vordering - v.teInnen 1000 + v.vergoed = v.schade := by decide

/-! ## Afwijken bij overeenkomst (art. 7:963) -/

/-- Art. 7:963: hoe dwingend is deze bepaling van afdeling 2? Gaat het om een heel artikel of lid (lid of zin 0), dan telt de beschermde zin of het beschermde lid daarin (lezing 11). Bij art. 7:959 lid 1 geldt dat alleen voor kosten tot het bedrag van de som; zie `art7_963_beding`. -/
@[artikel "7:963" 1, artikel "7:963" 2, artikel "7:963" 3, artikel "7:963" 4, artikel "7:963" 5, artikel "7:963" 6]
def art7_963_dwang (b : Verzekeringsbepaling) : Verzekeringsdwang := match b.artikel, b.lid, b.zin with
  | 960, _, _ | 962, 0, _ | 962, 2, _ | 962, 3, 0 | 962, 3, 1 => .volledig
  | 953, _, _ => .tenGunsteVan [.verzekerde] false
  | 947, _, 0 | 947, _, 2 => .tenGunsteVan [.derde] false
  | 954, _, _ => .tenGunsteVan [.benadeelde] false
  | 957, 0, _ | 957, 2, _ => .tenGunsteVan [.verzekeringnemer, .verzekerde] false
  | 959, 0, _ | 959, 1, _ => .tenGunsteVan [.verzekeringnemer, .verzekerde] true
  | _, _, _ => .regelend

/-- Art. 7:963 met 7:927: het gevolg van een beding dat afwijkt van bepaling `b`. `kostenBovenSom`: bij art. 7:959 lid 1, voor zover de kosten hoger zijn dan de verzekerde som (lid 6); daarover kan altijd iets anders worden afgesproken. Bij herverzekering en sommenverzekering geldt deze afdeling niet. -/
@[artikel "7:963" 1, artikel "7:963" 2, artikel "7:963" 3, artikel "7:963" 4, artikel "7:963" 5, artikel "7:963" 6, artikel "7:927"]
def art7_963_beding (v : Verzekering) (b : Verzekeringsbepaling) (nadeelVoor : List Verzekeringsbetrokkene) (kostenBovenSom : Bool := false) : Geldigheid :=
  if !v.onderTitel || !v.soort.isSchade || (b.artikel == 959 && kostenBovenSom) then .geldig else (art7_963_dwang b).gevolg v.nemer nadeelVoor

/-- Art. 7:963 lid 6 met 7:959 lid 1: welke kosten van art. 7:957 en van vaststelling de verzekeraar vergoedt als de polis bepaalt dat schade en kosten samen nooit meer zijn dan de som (lezing 10). Is dat beding vernietigbaar en wordt het vernietigd, dan ten minste de kosten tot een bedrag gelijk
aan de som. Een beding dat de vergoeding van de bereddingskosten zelf beperkt, valt onder lid 5 en niet onder deze regel. -/
@[artikel "7:963" 6, artikel "7:959" 1]
def art7_963_lid6_kosten (v : Verzekering) (som schade kosten : Nat) : Nat :=
  let volgensPolis := min kosten (som - schade)
  if art7_963_beding v { artikel := 959, lid := 1 } [.verzekerde] == .geldig then volgensPolis else max volgensPolis (min kosten som)

/-- De bepalingen van afdeling 2, per lid, en per zin waar 7:963 een zin noemt. -/
@[artikel "7:963" 1, artikel "7:963" 3]
def verzekeringsafdeling2 : List Verzekeringsbepaling :=
  let heel (l : List Nat) := l.map fun a => ({ artikel := a } : Verzekeringsbepaling)
  let leden (a n : Nat) := (List.range n).map fun i => ({ artikel := a, lid := i + 1 } : Verzekeringsbepaling)
  heel [944, 945] ++ leden 946 2 ++ [{ artikel := 947, zin := 1 }, { artikel := 947, zin := 2 }] ++ leden 948 5 ++ heel [949, 950, 951, 952, 953] ++ leden 954 7 ++ leden 955 2 ++ heel [956] ++ leden 957 3 ++ leden 958 5 ++ leden 959 2 ++ heel [960] ++ leden 961 4 ++
    leden 962 2 ++ [{ artikel := 962, lid := 3, zin := 1 }, { artikel := 962, lid := 3, zin := 2 }]

/-- **De tabel van 7:963.** Volledig dwingend zijn 7:960 en 7:962 lid 2 en lid 3, eerste zin. Niet ten nadele van de verzekerde: 7:953; van de derde: 7:947, tweede zin; van de benadeelde: 7:954; van de verzekeringnemer of verzekerde: 7:957 lid 2 en, bij een particulier, 7:959 lid 1. De rest is
regelend, ook 7:951, 7:952, 7:961 en de rest van 7:962. -/
theorem art7_963_tabel : let lijst (d : Verzekeringsdwang) := (verzekeringsafdeling2.filter fun b => art7_963_dwang b == d).map fun b => (b.artikel, b.lid, b.zin)
    lijst .volledig = [(960, 0, 0), (962, 2, 0), (962, 3, 1)] ∧ lijst (.tenGunsteVan [.verzekerde] false) = [(953, 0, 0)] ∧ lijst (.tenGunsteVan [.derde] false) = [(947, 0, 2)] ∧
    lijst (.tenGunsteVan [.benadeelde] false) = [(954, 1, 0), (954, 2, 0), (954, 3, 0), (954, 4, 0), (954, 5, 0), (954, 6, 0), (954, 7, 0)] ∧ lijst (.tenGunsteVan [.verzekeringnemer, .verzekerde] false) = [(957, 2, 0)] ∧ lijst (.tenGunsteVan [.verzekeringnemer, .verzekerde] true) = [(959, 1, 0)] ∧
    lijst .regelend = [(944, 0, 0), (945, 0, 0), (946, 1, 0), (946, 2, 0), (947, 0, 1), (948, 1, 0), (948, 2, 0), (948, 3, 0), (948, 4, 0), (948, 5, 0), (949, 0, 0), (950, 0, 0), (951, 0, 0), (952, 0, 0), (955, 1, 0), (955, 2, 0), (956, 0, 0), (957, 1, 0), (957, 3, 0), (958, 1, 0), (958, 2, 0),
      (958, 3, 0), (958, 4, 0), (958, 5, 0), (959, 2, 0), (961, 1, 0), (961, 2, 0), (961, 3, 0), (961, 4, 0), (962, 1, 0), (962, 3, 2)] := by decide +kernel

/-- **Ook een bedrijf kan de rechten van het slachtoffer niet wegcontracteren.** Nadeel voor een ander dan wie het lid beschermt, maakt een beding niet aantastbaar. Afspreken dat de verzekeraar op een broer geen verhaal neemt (7:962 lid 1),
dat hij ook na opzet van een partner geen verhaal neemt (lid 3, tweede zin) of dat de polis roekeloosheid dekt, mag; afspreken dat hij op een partner altijd verhaal neemt (lid 3, eerste zin), niet. -/
theorem art7_963_bedrijf : let zaak : Verzekering := { nemer := ⟨true, true⟩, soort := .aansprakelijkheid false }; let g (a l z : Nat) (n : List Verzekeringsbetrokkene) := art7_963_beding zaak { artikel := a, lid := l, zin := z } n
    g 954 1 0 [.benadeelde] = .vernietigbaar ∧ g 954 1 0 [.verzekerde] = .geldig ∧ g 953 0 0 [.verzekerde] = .vernietigbaar ∧ g 953 0 0 [.verzekeraar] = .geldig ∧ g 947 0 2 [.derde] = .vernietigbaar ∧ g 947 0 1 [.derde] = .geldig ∧ g 957 2 0 [.verzekeringnemer] = .vernietigbaar ∧
    g 957 2 0 [.verzekerde] = .vernietigbaar ∧ g 962 3 1 [] = .nietig ∧ g 962 3 2 [.verzekeraar] = .geldig ∧ g 962 1 0 [.verzekeraar] = .geldig ∧ g 952 0 0 [.verzekeraar] = .geldig ∧ g 960 0 0 [] = .nietig ∧ art7_963_beding { herverzekering := true } { artikel := 960 } [] = .geldig ∧ art7_963_beding { soort := .sommen } { artikel := 960 } [] = .geldig := by decide

/-- **Een beding dat een heel artikel of lid opzijzet, raakt ook de beschermde zin daarin** (lezing 11). Zet een beding ook de bescherming van 7:962 lid 2 of lid 3, eerste zin, opzij, dan is het in zoverre nietig; spreken partijen alleen af dat de verzekeraar geen verhaal neemt, dan wijkt dat af van lid 1 en is het geldig; wie heel 7:947 ten nadele van de derde uitsluit, een vernietigbaar beding. Voor kosten boven de som blijft afwijken van 7:959 mogelijk. -/
theorem art7_963_heelArtikel : [(960, 0), (962, 0), (962, 3)].map (fun (a, l) => art7_963_beding {} { artikel := a, lid := l } []) = [.nietig, .nietig, .nietig] ∧ art7_963_beding {} { artikel := 962, lid := 1 } [.verzekeraar] = .geldig ∧
    [(947, Verzekeringsbetrokkene.derde), (953, .verzekerde), (954, .benadeelde), (957, .verzekerde), (959, .verzekerde), (961, .verzekerde)].map (fun (a, w) => art7_963_beding { soort := .aansprakelijkheid false } { artikel := a } [w]) = [.vernietigbaar, .vernietigbaar, .vernietigbaar, .vernietigbaar, .vernietigbaar, .geldig] ∧
    art7_963_beding {} { artikel := 959 } [.verzekerde] true = .geldig ∧ art7_963_beding { nemer := ⟨true, true⟩ } { artikel := 959 } [.verzekerde] = .geldig := by decide

/-- **Is het huis van een particulier voor de hele som vergoed, dan krijgt hij het redden en blussen toch nog, tot nog eens de som**, ook als de polis alles samen tot de som beperkt. Bij een som van 1000 en 1500 kosten is dat 1000. Een bedrijf of een vereniging is aan die grens gebonden
en krijgt dan alleen wat na de schade van de som over is, dus soms niets. Een beding dat de vergoeding voor redden en blussen zelf uitsluit (7:957 lid 2), is ook bij een bedrijf vernietigbaar. -/
theorem art7_963_lid6_particulier : let bedrijf : Verzekering := { nemer := ⟨true, true⟩ }; let vereniging : Verzekering := { nemer := ⟨false, false⟩ }
    art7_963_lid6_kosten {} 1000 1000 1500 = 1000 ∧ art7_963_lid6_kosten {} 1000 1000 600 = 600 ∧ art7_963_lid6_kosten {} 1000 400 800 = 800 ∧ art7_963_lid6_kosten bedrijf 1000 1000 600 = 0 ∧ art7_963_lid6_kosten bedrijf 1000 400 800 = 600 ∧ art7_963_lid6_kosten bedrijf 1000 400 500 = 500 ∧
    art7_963_lid6_kosten vereniging 1000 1000 600 = 0 ∧ art7_963_beding bedrijf { artikel := 957, lid := 2 } [.verzekerde] = .vernietigbaar ∧
    art7_963_beding {} { artikel := 959, lid := 1 } [.verzekeringnemer] = .vernietigbaar ∧ art7_963_beding {} { artikel := 959, lid := 1 } [.verzekeringnemer] true = .geldig ∧ art7_963_beding {} { artikel := 957, lid := 2 } [.verzekeringnemer] true = .vernietigbaar := by decide

end Wetgeving.BurgerlijkWetboek
