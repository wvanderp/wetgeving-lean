import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Aanhouding
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek5.Rechtshulp

/-!
# Wetboek van Strafvordering, Boek 5, titel 5: het Europees bevriezingsbevel (art. 5.5.1–5.5.19)

Titel 6 is gereserveerd.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Welke regeling geldt voor een bevel uit een andere lidstaat (art. 5.5.1, 5.5.9, 5.5.14 en 5.5.15). -/
@[artikel "5.5.1" 1, artikel "5.5.9" 1, artikel "5.5.14", artikel "5.5.15" 1]
inductive Bevriezingsregime where
  /-- Afdeling 1 en 2: de lidstaat is niet gebonden aan Verordening 2018/1805. -/
  | titel
  /-- Afdeling 3. -/
  | verordening
  deriving DecidableEq, Repr

@[artikel "5.5.1" 1, artikel "5.5.9" 1, artikel "5.5.15" 1, artikel "5.5.19" 1]
def bevriezingsregime (gebondenAanVerordening : Bool) : Bevriezingsregime := if gebondenAanVerordening then .verordening else .titel

/-- Waarvoor het voorwerp in beslag moet worden genomen (art. 5.5.1 lid 3). -/
@[artikel "5.5.1" 2, artikel "5.5.1" 3, artikel "5.5.2" 2]
inductive Bevriezingsdoel where
  /-- a -/ | waarheid
  /-- b -/ | verbeurdverklaring
  /-- c -/ | ontneming
  deriving DecidableEq, Repr

/-- Art. 5.5.2 lid 2 en 5.5.10 lid 3: het rechtshulpverzoek dat bij het bevel hoort: afgifte alleen voor bewijs. -/
@[artikel "5.5.2" 2, artikel "5.5.10" 3]
def Bevriezingsdoel.afgifte (d : Bevriezingsdoel) : Bool := d == .waarheid

/-- Een buitenlands bevriezingsbevel (art. 5.5.2 en 5.5.3). -/
@[artikel "5.5.2" 1, artikel "5.5.2" 3, artikel "5.5.2" 4, artikel "5.5.2" 5, artikel "5.5.3" 2]
structure Bevriezingsbevel where
  doel : Bevriezingsdoel
  /-- Certificaat in orde na de hersteltermijn, of door de officier vervangen of niet nodig geacht. -/
  certificaatInOrde : Bool := true
  /-- b -/ immuniteit : Bool := false
  /-- c -/ neBisInIdem : Bool := false
  /-- d -/ strafbaarInNederland : Bool := true
  /-- Lid 3: een lijstfeit met daar minstens drie jaar. -/ lijstfeitDrieJaar : Bool := false
  /-- e -/ verzoekKansloos : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.5.3 lid 2 en 3: "kan … slechts weigeren": deze gronden en geen andere. -/
@[artikel "5.5.3" 1, artikel "5.5.3" 2, artikel "5.5.3" 3]
def Bevriezingsbevel.magWeigeren (b : Bevriezingsbevel) : Bool :=
  !b.certificaatInOrde || b.immuniteit || b.neBisInIdem || (!b.strafbaarInNederland && !b.lijstfeitDrieJaar) || b.verzoekKansloos

/-- Art. 5.5.3 lid 4: beslissen zo mogelijk binnen vierentwintig uur. -/
@[artikel "5.5.3" 4]
def art5_5_3_streeftermijn : Nat := uur 24

/-- **Een mensenrechtengrond ontbreekt.** Bij gewone rechtshulp en het onderzoeksbevel is dreigende schending van grondrechten een weigeringsgrond; in
art. 5.5.3 staat zij niet, en de opsomming is gesloten. Een foutloos bevel voor een hier strafbaar feit kan volgens de tekst niet worden geweigerd. -/
theorem art5_5_3_geenMensenrechten (d : Bevriezingsdoel) : ({ doel := d } : Bevriezingsbevel).magWeigeren = false := by cases d <;> rfl

/-- Art. 5.5.4: opschorten: lopend onderzoek, al beslag, of voorrangsbeslag. Daarna alsnog uitvoeren. -/
@[artikel "5.5.4" 1, artikel "5.5.4" 2, artikel "5.5.4" 3, artikel "5.5.4" 4]
def Bevriezingsbevel.magOpschorten (b : Bevriezingsbevel) (belangLopendOnderzoek strafbeslagLigtEr anderVoorrangsbeslag : Bool) : Bool :=
  belangLopendOnderzoek || strafbeslagLigtEr || (b.doel != .waarheid && anderVoorrangsbeslag)

/-- Art. 5.5.5 en 5.5.15 lid 2: uitvoeren als Nederlands beslag, met de gevraagde vormen voor zover ons recht dat toelaat; andere bevoegdheden alleen via
art. 5.1.8. Vernietigen of verkopen pas na overleg. -/
@[artikel "5.5.5" 1, artikel "5.5.5" 2, artikel "5.5.5" 3, artikel "5.5.5" 4, artikel "5.5.5" 5, artikel "5.5.5" 6, artikel "5.5.15" 2]
def art5_5_5_vervreemden (overlegd machtiging : Bool) : Bool := overlegd && machtiging

/-- Art. 5.5.6 en 5.5.18: beklag volgens art. 552a; de grondslag van het bevel wordt niet onderzocht, en bij de verordening schorst het beklag niet. -/
@[artikel "5.5.6" 1, artikel "5.5.6" 2, artikel "5.5.18"]
def art5_5_18_schorst (regime : Bevriezingsregime) : Option Bool := if regime == .verordening then some false else none

/-- Art. 5.5.7: het beslag duurt tot op het verzoek is beslist en dat is uitgevoerd, tenzij de rechter het beëindigt of het bevel wordt ingetrokken. -/
@[artikel "5.5.7" 1, artikel "5.5.7" 2, artikel "5.5.7" 3]
def art5_5_7_duurtVoort (verzoekAfgewikkeld lastRechter ingetrokken beperktDoorVoorwaarden : Bool) : Bool :=
  !verzoekAfgewikkeld && !lastRechter && !ingetrokken && !beperktDoorVoorwaarden

/-- **Bevriezing kent geen uiterste duur.** Zolang de andere staat geen verzoek indient en niets intrekt, blijft het beslag liggen; alleen een rechter op
beklag of een voorwaarde van de officier maakt er een einde aan. -/
theorem art5_5_7_onbegrensd : art5_5_7_duurtVoort false false false false = true := rfl

/-- Art. 5.5.8: overdracht van bewijs volgens art. 5.1.10 en 5.1.11. -/
@[artikel "5.5.8"]
def art5_5_8_overdragen (d : Bevriezingsdoel) (o : Overdracht) (nu : Dag) : Bool := d.afgifte && o.toegestaan nu

/-- Een Nederlands bevel (art. 5.5.9–5.5.13 en 5.5.19): beslag volgens art. 94 of 94a lid 2, of bij een ander volgens art. 94a lid 4 en 5; met certificaat en
rechtstreeks toegezonden. Intrekken kan altijd. -/
@[artikel "5.5.9" 2, artikel "5.5.9" 3, artikel "5.5.10" 1, artikel "5.5.10" 2, artikel "5.5.10" 4, artikel "5.5.11" 1, artikel "5.5.11" 2,
  artikel "5.5.11" 3, artikel "5.5.13", artikel "5.5.19" 1, artikel "5.5.19" 2]
def art5_5_9_uitvaardigen (beslagToegestaan certificaat : Bool) : Bool := beslagToegestaan && certificaat

/-- Art. 5.5.12: beklag over het uitvaardigen bij de Nederlandse rechtbank; is het gegrond, dan trekt de officier onmiddellijk in. -/
@[artikel "5.5.12" 1, artikel "5.5.12" 2, artikel "5.5.12" 3]
def art5_5_12_intrekken (beklagGegrond : Bool) : Bool := beklagGegrond

/-- Art. 5.5.16 en 5.5.17: bij de verordening weigeren op de gronden van haar art. 8 lid 1; bij meer bevelen beslist de officier volgens art. 26. -/
@[artikel "5.5.16", artikel "5.5.17"]
def art5_5_16_magWeigeren (grondArt8 : Bool) : Bool := grondArt8

end Wetgeving.WetboekVanStrafvordering
