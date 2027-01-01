import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Boetebeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidInhouden

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 5: boete en proeftijd (art. 7:650–7:652)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. Het concurrentiebeding en het verbod van nevenwerk (art. 7:653 en 7:653a) staan in `ArbeidConcurrentie.lean`.

**Lezingen.**
1. *Strijd met één lid (7:650 lid 6).* Het hele boetebeding is nietig, ook als alleen het bedrag te hoog is. Andere lezing: het beding blijft staan tot het toegestane bedrag.
2. *Afwijken (7:650 lid 6).* De overeenkomst moet zelf zeggen van welk lid zij afwijkt. Een beding dat zwijgt over de bestemming, is dus nietig en geen afwijking. Andere lezing: elk schriftelijk beding dat anders luidt, wijkt af.
3. *Schriftelijk aangegane overeenkomst (7:650 lid 6).* De overeenkomst tussen deze werkgever en deze werknemer, zoals in `ArbeidAfwijken.lean`. Andere lezing: ook een collectieve arbeidsovereenkomst.
4. *Wijziging (7:650 lid 7).* Het uurloon moet bij het aangaan én bij het opleggen hoger zijn dan het minimumloon van dat moment, welk van de twee bedragen ook is gewijzigd. Is dat niet zo, dan ligt een boetebeding dat werkelijk van lid 3, 4 of 5 afwijkt, helemaal stil; komt het loon er weer boven, dan werkt het weer. Een beding dat zelf aan
   die leden voldoet, blijft werken; alleen een afwijking van de weekgrens vervalt dan. Andere lezingen: alleen een hoger minimumloon schorst; of een te hoge boete werkt tot het bedrag van lid 5 door.
5. *Binnen een week (7:650 lid 5).* In elke zeven dagen achtereen. Andere lezing: in elke kalenderweek.
6. *Matigen (7:650 lid 6 en 8).* Volgens lid 6 mag de rechter onder de werkelijke schade gaan, en de werknemer hoeft er niet om te vragen: die grenzen staan alleen in art. 6:94 lid 1. Lid 8 brengt de contractboete van Boek 6 onder dit artikel, maar zet art. 6:94 niet opzij: bij elke boete kan de werknemer
   daarnaast om matiging volgens dat artikel vragen. Andere lezingen: de grenzen van art. 6:94 gelden ook bij lid 6; of art. 7:650 komt helemaal in de plaats van art. 6:94.
   Ligt alleen een afwijking van de weekgrens stil (lezing 4), dan houdt de rechter de bevoegdheid van lid 6 voor de boetes die nog wel kunnen, want de afwijking "is … geschied" en hij is "steeds" bevoegd. Andere lezing: zonder werkende afwijking heeft hij die niet.
7. *Een zelfde feit (7:651 lid 1).* De werkgever kiest per feit tussen boete en schadevergoeding. De boete komt dus niet vanzelf in de plaats van de schadevergoeding, zoals bij art. 6:92 lid 2. Andere lezing: wie een boete bedong, kan zonder andere afspraak alleen de boete vragen.
8. *Duur (7:652 lid 4 en 6).* Zes maanden en twee jaar tellen vanaf de eerste dag van de overeenkomst, die dag meegerekend (`maandenVanaf`): van 1 januari tot en met 30 juni is precies zes maanden. Andere lezing: een overeenkomst tot 1 juli, waarbij die dag zelf nog meetelt, is ook zes maanden.
9. *Begin van de proeftijd (7:652).* De proeftijd loopt vanaf de eerste dag van de overeenkomst. Andere lezing: partijen kunnen haar later laten beginnen, bijvoorbeeld op de eerste werkdag.
10. *Te lange proeftijd (7:652 lid 8).* De hele proeftijd is nietig; er blijft niets van over. Hetzelfde geldt als zij voor de partijen verschilt. Andere lezing: alleen wat te lang is, is nietig, zodat het wettelijke maximum overblijft. De arbeidsovereenkomst zelf blijft in beide lezingen geldig.
11. *Geen kalenderdatum maar wel een uiterste dag (7:652 lid 5 en 6).* Ligt die uiterste dag binnen zes maanden, dan is de overeenkomst "aangegaan voor ten hoogste zes maanden" en kan er geen proeftijd zijn. Andere lezing: lid 5 gaat voor, want het einde zelf heeft geen datum.
12. *Opvolgend (7:652 lid 6).* De wet noemt hier geen grootste tussenpoos, anders dan art. 7:668a. Of een overeenkomst na een tussenpoos nog "opvolgend" is, is invoer. Werk bij een ander, die geen voorganger van deze werkgever is, telt niet als de vorige overeenkomst. Andere lezing: na meer dan zes maanden is er nooit opvolging.
13. *Ruimere cao (7:652 lid 7).* Lid 7 noemt zelf geen grootste duur. Het noemt alleen lid 4 onder a en lid 5: bij ten hoogste zes maanden, bij opvolging, bij twee jaar of langer en bij onbepaalde tijd kan de cao niets ten nadele van de werknemer veranderen. Andere lezing: ook een cao mag niet boven de twee maanden uitkomen.
14. *Het bedrag vermeld (7:650 lid 1, 4 en 6).* Van lid 1 kan niet worden afgeweken, dus er moet altijd een bedrag staan. Van lid 4 kan dat wel: dan mag het een bedrag in ander geld zijn, een bedrag per eenheid of een maximum. Andere lezing: lid 1 eist het bedrag van de boete zelf, zodat een afwijking van lid 4 alleen ander geld
   kan inhouden.
15. *Loon voor een halve dag (7:650 lid 5).* Voor het bedrag waarop een boete "wordt gesteld", telt het dagloon bij het aangaan van het beding; voor wat in een week wordt "opgelegd", het dagloon bij het opleggen. Wordt het bedrag per eenheid berekend, dan toetsen wij ook de uitkomst aan het dagloon bij het aangaan, zoals bij een vaste boete. Andere lezing: steeds het dagloon bij het opleggen, zodat een te hoog beding door een loonsverhoging geldig wordt.
16. *Bij het aangaan (7:652 lid 3 en 4).* De proeftijd moet uiterlijk op de dag van het aangaan van de arbeidsovereenkomst schriftelijk zijn overeengekomen. Dat is de dag waarop partijen het eens worden, niet de eerste werkdag. Lid 5 noemt het aangaan niet; wij lezen het daar ook. Andere lezingen: afspreken kan nog tot het werk begint; en
   bij lid 5 ook daarna.
17. *De vorige arbeidsovereenkomst (7:652 lid 6 onder b en c).* De laatst geëindigde in de reeks waarop de nieuwe nog opvolgt; een die nog loopt, geldt als laatste, ook naast een lopende met een einddatum. Bij een gelijk einde tellen zij allemaal, en is één verbod genoeg. Andere lezing: de laatst begonnen overeenkomst.
18. *Te hoog opgelegd (7:650 lid 5).* Een boete boven de grens is helemaal niet verschuldigd. Andere lezing: zij wordt verlaagd tot wat wel mocht.

**Invoer.** Het minimumloon per uur, "bovenmatig", "duidelijk andere vaardigheden of verantwoordelijkheden" en of een werkgever "redelijkerwijze geacht moet worden de opvolger" te zijn. De grens van art. 7:661 aan de schadevergoeding hoort bij een latere afdeling. De Wet op de collectieve arbeidsovereenkomst staat nog niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het boetebeding (art. 7:650 lid 1 tot en met 5) -/

/-- Wie voordeel van een boete heeft (art. 7:650 lid 3). -/
@[artikel "7:650" 3]
inductive Boetebegunstigde where
  | werkgever
  /-- "degene aan wie de werkgever de bevoegdheid heeft verleend om aan werknemers een boete op te leggen" -/
  | boeteoplegger
  /-- Een ander, zoals een goed doel of de personeelsvereniging. -/
  | ander
  deriving DecidableEq, Repr

/-- Wat het beding over de bestemming van de boete zegt. -/
@[artikel "7:650" 3]
structure Boetebestemming where
  nauwkeurigVermeld : Bool := true
  /-- Wie er persoonlijk voordeel van heeft, "onmiddellijk". -/
  onmiddellijk : List Boetebegunstigde := [.ander]
  /-- En "middellijk", dus via een omweg. -/
  middellijk : List Boetebegunstigde := []
  deriving DecidableEq, Repr

/-- Art. 7:650 lid 3: nauwkeurig vermeld, en zonder persoonlijk voordeel voor de werkgever of wie mag beboeten. -/
@[artikel "7:650" 3]
def Boetebestemming.voldoet (b : Boetebestemming) : Bool := b.nauwkeurigVermeld && (b.onmiddellijk ++ b.middellijk).all (· == .ander)

/-- Hoe de hoogte van de boete is afgesproken (art. 7:650 lid 4). -/
@[artikel "7:650" 4]
inductive Boetebedrag where
  /-- "op een bepaald bedrag gesteld", hier in centen (ander geld omgerekend). `inLoongeld`: "uitgedrukt in het geld waarin het loon in geld is vastgesteld". -/
  | bepaald (bedrag : Nat) (inLoongeld : Bool)
  /-- Geen vast bedrag maar een berekening: een vermeld bedrag voor elke eenheid, zoals elke dag dat de overtreding duurt. -/
  | perEenheid (bedrag : Nat)
  /-- Geen vast bedrag maar een vermeld maximum. -/
  | tenHoogste (maximum : Nat)
  /-- Er staat geen bedrag in de overeenkomst. Dat is in strijd met lid 1, en daarvan kan niet worden afgeweken. -/
  | nietVermeld
  deriving DecidableEq, Repr

/-- Art. 7:650 lid 1: is "het bedrag van de boete … vermeld" (lezing 14)? -/
@[artikel "7:650" 1]
def Boetebedrag.vermeld (b : Boetebedrag) : Bool := b != .nietVermeld

/-- Art. 7:650 lid 4: een bepaald bedrag, in het geld van het loon. Is er geen bedrag, dan is het ook niet bepaald. -/
@[artikel "7:650" 4]
def Boetebedrag.voldoet : Boetebedrag → Bool
  | .bepaald _ inLoongeld => inLoongeld
  | .perEenheid _ | .tenHoogste _ | .nietVermeld => false

/-- De hoogste boete die het beding voor één overtreding van `eenheden` eenheden toelaat. -/
@[artikel "7:650" 1, artikel "7:650" 4]
def Boetebedrag.grens (eenheden : Nat) : Boetebedrag → Nat
  | .bepaald n _ | .tenHoogste n => n
  | .perEenheid n => n * eenheden
  | .nietVermeld => 0

/-- Art. 7:650 lid 5: is een bedrag niet hoger dan het loon voor een halve dag? `dagloon`: het in geld vastgestelde loon voor een hele dag. Zonder afronding: het dubbele past in een dagloon. -/
@[artikel "7:650" 5]
def binnenHalveDag (dagloon bedrag : Nat) : Bool := decide (2 * bedrag ≤ dagloon)

/-- Een boetebeding in een arbeidsovereenkomst, met de feiten bij het aangaan. -/
@[artikel "7:650" 1, artikel "7:650" 2, artikel "7:650" 6]
structure Arbeidsboetebeding where
  /-- Lid 1: "in de arbeidsovereenkomst" staat op welke voorschriften boete is gesteld. -/
  voorschriftVermeld : Bool := true
  /-- Lid 2. -/
  schriftelijk : Bool := true
  bestemming : Boetebestemming := {}
  /-- Lid 1 en 4: het bedrag, en hoe het is bepaald. -/
  bedrag : Boetebedrag
  /-- Het in geld vastgestelde loon voor een dag, bij het aangaan (lezing 15). -/
  dagloon : Nat
  /-- Het in geld vastgestelde loon per uur, en het minimumloon per uur dat voor deze werknemer geldt. -/
  uurloon : Nat
  minimumUurloon : Nat
  /-- Van welke leden de overeenkomst afwijkt, en waar dat staat; `none`: nergens van. -/
  afwijking : Option (Afspraakbron × List Nat) := none
  deriving DecidableEq, Repr

vereist WetMinimumloonEnMinimumvakantiebijslag art "7" voor Arbeidsboetebeding omdat "art. 7:650 lid 6: het minimumloon dat voor deze werknemer geldt"
vereist WetMinimumloonEnMinimumvakantiebijslag art "8" lid 1 voor Arbeidsboetebeding omdat "art. 7:650 lid 6 en 7: het bedrag per uur"

/-- Art. 7:650 lid 1 tot en met 5: aan welke leden voldoet het beding zelf niet? -/
@[artikel "7:650" 1, artikel "7:650" 2, artikel "7:650" 3, artikel "7:650" 4, artikel "7:650" 5]
def Arbeidsboetebeding.strijdMet (b : Arbeidsboetebeding) : List Nat :=
  [(1, b.voorschriftVermeld && b.bedrag.vermeld), (2, b.schriftelijk), (3, b.bestemming.voldoet), (4, b.bedrag.voldoet),
    (5, binnenHalveDag b.dagloon (b.bedrag.grens 1))].filterMap fun (lid, goed) => if goed then none else some lid

/-! ## Nietig, afwijken, schorsen en matigen (art. 7:650 lid 6 en 7) -/

/-- De leden waarvan bij een hoger loon kan worden afgeweken. -/
@[artikel "7:650" 6, artikel "7:650" 7]
def art7_650_afwijkbaar : List Nat := [3, 4, 5]

/-- Art. 7:650 lid 6: hoe dwingend is een lid? "Elk beding in strijd met enige bepaling van dit artikel is nietig"; van lid 3, 4 en 5 kan schriftelijk worden afgeweken als het loon per uur "meer bedraagt dan" het minimumloon. -/
@[artikel "7:650" 6]
def art7_650_lid6_dwang (lid uurloon minimumUurloon : Nat) : Arbeidsdwang :=
  if art7_650_afwijkbaar.contains lid && decide (minimumUurloon < uurloon) then .tenNadeleAlleen [.schriftelijk] (some .nietig) else .dwingend (some .nietig)

/-- Art. 7:650 lid 6: is van dit lid geldig afgeweken (lezing 2 en 3)? -/
@[artikel "7:650" 6]
def Arbeidsboetebeding.afgeweken (b : Arbeidsboetebeding) (lid : Nat) : Bool :=
  b.afwijking.any fun (bron, leden) => leden.contains lid && (art7_650_lid6_dwang lid b.uurloon b.minimumUurloon).beding bron true == .geldig

/-- Art. 7:650 lid 6: hoe staat het beding ervoor (lezing 1)? -/
@[artikel "7:650" 6]
def Arbeidsboetebeding.geldigheid (b : Arbeidsboetebeding) : Geldigheid := if b.strijdMet.all b.afgeweken then .geldig else .nietig

/-- Wijkt het boetebeding zelf werkelijk van lid 3, 4 of 5 af? Een beding dat zegt af te wijken maar aan die leden voldoet, doet dat niet. -/
@[artikel "7:650" 6, artikel "7:650" 7]
def Arbeidsboetebeding.wijktWerkelijkAf (b : Arbeidsboetebeding) : Bool := art7_650_afwijkbaar.any fun lid => b.strijdMet.contains lid && b.afgeweken lid

/-- Art. 7:650 lid 7: ligt het boetebeding stil bij dit loon en dit minimumloon (lezing 4)? Alleen een beding dat werkelijk van lid 3, 4 of 5 afwijkt, en zodra het uurloon "niet meer bedraagt dan" het minimumloon. -/
@[artikel "7:650" 7]
def Arbeidsboetebeding.geschorst (b : Arbeidsboetebeding) (uurloonNu minimumNu : Nat) : Bool := b.wijktWerkelijkAf && decide (uurloonNu ≤ minimumNu)

/-- Art. 7:650 lid 5 tot en met 7: zijn de grenzen van lid 5 bij het opleggen opzijgezet? Dat is een eigen afwijking, ook als het afgesproken bedrag binnen een half dagloon blijft. Bij een te laag uurloon ligt zij stil en gelden de grenzen weer. -/
@[artikel "7:650" 5, artikel "7:650" 6, artikel "7:650" 7]
def Arbeidsboetebeding.zonderLid5 (b : Arbeidsboetebeding) (uurloonNu minimumNu : Nat) : Bool := b.afgeweken 5 && decide (minimumNu < uurloonNu)

/-- Een boete die de werkgever wil opleggen, met het loon van dat moment. -/
@[artikel "7:650" 5, artikel "7:650" 7]
structure Boeteoplegging where
  op : Dag
  bedrag : Nat
  /-- Hoeveel eenheden de overtreding telt, voor een boete per eenheid. -/
  eenheden : Nat := 1
  /-- De boetes die deze werknemer al kreeg, met de dag. -/
  eerder : List (Dag × Nat) := []
  /-- Het dagloon bij het opleggen (lezing 15). -/
  dagloon : Nat
  uurloon : Nat
  minimumUurloon : Nat
  deriving DecidableEq, Repr

/-- Art. 7:650 lid 5: de gezamenlijke boetes in de zeven dagen tot en met deze (lezing 5). -/
@[artikel "7:650" 5]
def Boeteoplegging.weeksom (o : Boeteoplegging) : Nat := ((o.eerder.filter fun e => decide (e.1 ≤ o.op) && decide (o.op < e.1 + 7)).map (·.2)).sum + o.bedrag

/-- Art. 7:650 lid 1 en 5 tot en met 7: mag de werkgever deze boete opleggen? Het beding moet geldig zijn en niet geschorst, de boete niet hoger dan het bedrag dat volgens de overeenkomst kan, en niet hoger dan een half dagloon, tenzij van lid 5 is afgeweken: samen met de andere boetes van de week naar het dagloon van nu, en op zichzelf
naar het dagloon bij het aangaan, ook als het bedrag pas bij het opleggen wordt berekend (lezing 15). -/
@[artikel "7:650" 1, artikel "7:650" 5, artikel "7:650" 6, artikel "7:650" 7]
def Arbeidsboetebeding.magOpleggen (b : Arbeidsboetebeding) (o : Boeteoplegging) : Bool :=
  b.geldigheid == .geldig && !b.geschorst o.uurloon o.minimumUurloon && decide (o.bedrag ≤ b.bedrag.grens o.eenheden) && (b.zonderLid5 o.uurloon o.minimumUurloon || (binnenHalveDag o.dagloon o.weeksom && binnenHalveDag b.dagloon o.bedrag))

/-- Art. 7:650 lid 6, slot: wat van een opgelegde boete overblijft na de bevoegdheid van dit lid. Mocht de werkgever haar niet opleggen, zoals bij een nietig of geschorst beding, dan is er niets verschuldigd. Alleen als is afgeweken, mag de rechter haar "op een kleinere som … bepalen". `passend`: het bedrag dat hij dan
kiest; `none`: de boete komt hem niet bovenmatig voor. De matiging van art. 6:94, op verzoek en tot de schade, staat hier los van (lezing 6). -/
@[artikel "7:650" 6, artikel "7:650" 7]
def Arbeidsboetebeding.naMatiging (b : Arbeidsboetebeding) (o : Boeteoplegging) (passend : Option Nat) : Nat :=
  if !b.magOpleggen o then 0 else if b.wijktWerkelijkAf || b.afgeweken 5 then passend.elim o.bedrag (min o.bedrag) else o.bedrag

/-- Een boete van € 60 bij een dagloon van € 160 en een uurloon van € 20; het minimumloon is hier € 15. -/
def voorbeeldBoete : Arbeidsboetebeding := { bedrag := .bepaald 6000 true, dagloon := 16000, uurloon := 2000, minimumUurloon := 1500 }

/-- **Elke eis telt, en een halve dag loon is de grens.** Een boete van precies een half dagloon kan, een cent meer niet. Ontbreekt iets of gaat het geld naar de baas of de chef, ook via een omweg, dan is het hele beding nietig. -/
theorem art7_650_eisen : let b := voorbeeldBoete
    b.geldigheid = .geldig ∧ { b with bedrag := .bepaald 8000 true }.geldigheid = .geldig ∧ { b with bedrag := .bepaald 8001 true }.geldigheid = .nietig ∧
    (∀ c ∈ [{ b with voorschriftVermeld := false }, { b with schriftelijk := false }, { b with bestemming := { nauwkeurigVermeld := false } }, { b with bestemming := { onmiddellijk := [.werkgever] } }, { b with bestemming := { onmiddellijk := [.ander, .boeteoplegger] } },
      { b with bestemming := { middellijk := [.werkgever] } }, { b with bestemming := { middellijk := [.boeteoplegger] } }, { b with bedrag := .bepaald 6000 false }, { b with bedrag := .perEenheid 1000 }, { b with bedrag := .tenHoogste 6000 }, { b with bedrag := .nietVermeld }], c.geldigheid = .nietig) := by decide

/-- **Wie meer dan het minimumloon verdient, kan een hogere boete of een andere bestemming op papier afspreken.** Precies het minimumloon is niet genoeg. Van lid 1 en 2 kan nooit worden afgeweken, in een cao of mondeling kan het niet, en de afwijking moet het goede lid noemen. -/
theorem art7_650_lid6_afwijken : let hoog : Arbeidsboetebeding := { voorbeeldBoete with bedrag := .bepaald 50000 true, bestemming := { onmiddellijk := [.werkgever] } }
    { hoog with afwijking := some (.schriftelijk, [3, 5]) }.geldigheid = .geldig ∧ (∀ v ∈ [Boetebedrag.bepaald 6000 false, .perEenheid 1000, .tenHoogste 6000], { voorbeeldBoete with bedrag := v, afwijking := some (.schriftelijk, [4]) }.geldigheid = .geldig) ∧ { hoog with afwijking := some (.schriftelijk, [3, 5]), uurloon := 1501 }.geldigheid = .geldig ∧
    { hoog with afwijking := some (.schriftelijk, [3, 5]), uurloon := 1500 }.geldigheid = .nietig ∧
    (∀ a ∈ [(Afspraakbron.schriftelijk, [3]), (.schriftelijk, [5]), (.cao, [3, 5]), (.bestuursorgaan, [3, 5]), (.mondeling, [3, 5])], { hoog with afwijking := some a }.geldigheid = .nietig) ∧
    { voorbeeldBoete with voorschriftVermeld := false, afwijking := some (.schriftelijk, [1, 2, 3, 4, 5]) }.geldigheid = .nietig ∧ { voorbeeldBoete with schriftelijk := false, afwijking := some (.schriftelijk, [1, 2, 3, 4, 5]) }.geldigheid = .nietig := by decide

/-- **Per week hoogstens een half dagloon aan boetes samen.** Bij € 160 per dag kan na een boete van € 60 binnen zeven dagen nog € 20, en na zeven dagen weer € 60. Met een geldige afwijking van lid 5 geldt die grens niet, maar het afgesproken bedrag wel. -/
theorem art7_650_lid5_week : let o (op bedrag : Nat) : Boeteoplegging := { op, bedrag, eerder := [(100, 6000)], dagloon := 16000, uurloon := 2000, minimumUurloon := 1500 }
    let ruim : Arbeidsboetebeding := { voorbeeldBoete with bedrag := .bepaald 50000 true, afwijking := some (.schriftelijk, [5]) }
    voorbeeldBoete.magOpleggen (o 100 2000) = true ∧ voorbeeldBoete.magOpleggen (o 100 2001) = false ∧ voorbeeldBoete.magOpleggen (o 106 2001) = false ∧ voorbeeldBoete.magOpleggen (o 107 6000) = true ∧ voorbeeldBoete.magOpleggen (o 107 6001) = false ∧ voorbeeldBoete.magOpleggen (o 99 6000) = true ∧
    ruim.magOpleggen (o 100 50000) = true ∧ ruim.magOpleggen (o 100 50001) = false ∧ { voorbeeldBoete with schriftelijk := false }.magOpleggen (o 107 6000) = false ∧
    { voorbeeldBoete with bedrag := .tenHoogste 8000, afwijking := some (.schriftelijk, [4]) }.magOpleggen (o 107 8000) = true ∧ { voorbeeldBoete with bedrag := .tenHoogste 7000, afwijking := some (.schriftelijk, [4]) }.magOpleggen (o 107 7001) = false := by decide

/-- **Zonder bedrag in de overeenkomst is er geen boete, wat partijen ook over afwijken schrijven.** Lid 6 laat van lid 4 afwijken, maar niet van lid 1. -/
theorem art7_650_lid1_bedragVermeld (b : Arbeidsboetebeding) (h : b.bedrag = .nietVermeld) (o : Boeteoplegging) : b.geldigheid = .nietig ∧ b.magOpleggen o = false := by
  have hs : 1 ∈ b.strijdMet := by simp [Arbeidsboetebeding.strijdMet, h, Boetebedrag.vermeld]
  have ha : b.afgeweken 1 = false := by
    have hd : art7_650_lid6_dwang 1 b.uurloon b.minimumUurloon = .dwingend (some .nietig) := by simp [art7_650_lid6_dwang, art7_650_afwijkbaar]
    have hn : ((Geldigheid.nietig) == Geldigheid.geldig) = false := by decide
    cases hb : b.afwijking <;> simp [Arbeidsboetebeding.afgeweken, hb, hd, Arbeidsdwang.beding, hn]
  have hg : b.geldigheid = .nietig := by
    have : b.strijdMet.all b.afgeweken = false := by
      rw [List.all_eq_false]; exact ⟨1, hs, by simp [ha]⟩
    simp [Arbeidsboetebeding.geldigheid, this]
  have hn : ((Geldigheid.nietig) == Geldigheid.geldig) = false := by decide
  exact ⟨hg, by simp [Arbeidsboetebeding.magOpleggen, hg, hn]⟩

/-- **Na een afwijking van lid 4 kan de boete een berekening of een maximum zijn, maar verder dan dat komt de werkgever niet.** Bij € 10 per dag kost een overtreding van drie dagen hoogstens € 30; bij een maximum van € 60 is dat de grens. De weekgrens van een half dagloon blijft gelden, hier € 80. -/
theorem art7_650_lid4_grens : let o (bedrag eenheden : Nat) : Boeteoplegging := { op := 100, bedrag, eenheden, dagloon := 16000, uurloon := 2000, minimumUurloon := 1500 }
    let b (v : Boetebedrag) : Arbeidsboetebeding := { voorbeeldBoete with bedrag := v, afwijking := some (.schriftelijk, [4]) }
    (b (.perEenheid 1000)).magOpleggen (o 3000 3) = true ∧ (b (.perEenheid 1000)).magOpleggen (o 3001 3) = false ∧ (b (.perEenheid 1000)).magOpleggen (o 8000 9) = true ∧ (b (.perEenheid 1000)).magOpleggen (o 8001 9) = false ∧
    (b (.tenHoogste 6000)).magOpleggen (o 6000 9) = true ∧ (b (.tenHoogste 6000)).magOpleggen (o 6001 9) = false := by decide

/-- **Of de boete te hoog is afgesproken, hangt van het loon bij het aangaan af; hoeveel er in een week mag, van het loon van dat moment** (lezing 15). Een te hoge boete kan dus niet door een loonsverhoging, ook niet als zij per eenheid wordt berekend, en na een loonsverlaging kan minder worden opgelegd. -/
theorem art7_650_lid5_dagloon : let o (dagloon bedrag : Nat) : Boeteoplegging := { op := 100, bedrag, dagloon, uurloon := 2000, minimumUurloon := 1500 }
    { voorbeeldBoete with bedrag := .bepaald 8001 true }.magOpleggen (o 20000 8001) = false ∧
    (let b : Arbeidsboetebeding := { voorbeeldBoete with bedrag := .perEenheid 1000, afwijking := some (.schriftelijk, [4]) }; b.magOpleggen { o 20000 8000 with eenheden := 9 } = true ∧ b.magOpleggen { o 20000 8001 with eenheden := 9 } = false ∧ { b with afwijking := some (.schriftelijk, [4, 5]) }.magOpleggen { o 20000 8001 with eenheden := 9 } = true) ∧ voorbeeldBoete.magOpleggen (o 10000 5000) = true ∧ voorbeeldBoete.magOpleggen (o 10000 5001) = false := by decide

/-- **Haalt het minimumloon het uurloon in, dan ligt een ruimere boete stil**, ook als de twee gelijk zijn; stijgt het loon daarna, dan werkt zij weer. Dat geldt voor een afwijking van lid 3, van lid 4 en van lid 5. -/
theorem art7_650_lid7_schorsing : let o (uurloon minimum : Nat) : Boeteoplegging := { op := 100, bedrag := 6000, dagloon := 16000, uurloon := uurloon, minimumUurloon := minimum }
    (∀ b ∈ [{ voorbeeldBoete with bestemming := { onmiddellijk := [.werkgever] }, afwijking := some (.schriftelijk, [3]) }, { voorbeeldBoete with bedrag := .bepaald 6000 false, afwijking := some (.schriftelijk, [4]) }, { voorbeeldBoete with bedrag := .bepaald 8001 true, afwijking := some (.schriftelijk, [5]) }],
      b.magOpleggen (o 2000 1999) = true ∧ b.magOpleggen (o 2000 2000) = false ∧ b.magOpleggen (o 2000 2001) = false ∧ b.magOpleggen (o 2100 2001) = true ∧ b.magOpleggen (o 1500 1500) = false) ∧
    voorbeeldBoete.magOpleggen (o 2000 2001) = true := by decide

/-- **Een boete die gewoon aan lid 3, 4 en 5 voldoet, ligt nooit stil, ook al noemt de overeenkomst een afwijking.** Alleen de ruimte om in een week meer dan een half dagloon op te leggen, vervalt dan: na een boete van € 60 kan nog € 20 en niet nog eens € 60. -/
theorem art7_650_lid7_alleenAfwijking : let o (minimum bedrag : Nat) (eerder : List (Dag × Nat)) : Boeteoplegging := { op := 100, bedrag, eerder, dagloon := 16000, uurloon := 2000, minimumUurloon := minimum }
    (∀ lid ∈ [3, 4, 5], { voorbeeldBoete with afwijking := some (.schriftelijk, [lid]) }.magOpleggen (o 2001 6000 []) = true) ∧
    (let b : Arbeidsboetebeding := { voorbeeldBoete with afwijking := some (.schriftelijk, [5]) }; b.magOpleggen (o 1999 6000 [(100, 6000)]) = true ∧ b.magOpleggen (o 2000 6000 [(100, 6000)]) = false ∧ b.magOpleggen (o 2000 2000 [(100, 6000)]) = true) := by decide

/-- **Bij een afwijking kan de rechter verder omlaag dan bij een gewone contractboete.** Van € 10.000 boete bij € 400 schade kan hij volgens lid 6 € 100 maken; art. 6:94 lid 1 houdt minstens de schade over. Verhogen kan hij niet. Zonder afwijking geeft lid 6 die macht niet en blijft alleen art. 6:94 over: daar moet de werknemer
om vragen, en € 60 boete kan bij € 10 schade niet lager worden dan € 10. Uit een nietig of geschorst beding volgt niets, dus valt er niets te matigen. -/
theorem art7_650_lid6_naast_6_94 : let b : Arbeidsboetebeding := { voorbeeldBoete with bedrag := .bepaald 1000000 true, afwijking := some (.schriftelijk, [5]) }
    let o (bedrag : Nat) : Boeteoplegging := { op := 100, bedrag, dagloon := 16000, uurloon := 2000, minimumUurloon := 1500 }
    b.naMatiging (o 1000000) (some 10000) = 10000 ∧ ({ matigingVerlangd := true, billijkBedrag := some 10000 } : Boeteverzoek).toegekend 1000000 40000 = 40000 ∧ b.naMatiging (o 1000000) none = 1000000 ∧ b.naMatiging (o 1000000) (some 2000000) = 1000000 ∧
    voorbeeldBoete.naMatiging (o 6000) (some 100) = 6000 ∧ ({ matigingVerlangd := true, billijkBedrag := some 100 } : Boeteverzoek).toegekend 6000 1000 = 1000 ∧ ({ billijkBedrag := some 100 } : Boeteverzoek).toegekend 6000 1000 = 6000 ∧
    { b with schriftelijk := false }.naMatiging (o 1000000) none = 0 ∧ b.naMatiging { o 1000000 with minimumUurloon := 2000 } none = 0 := by decide

/-- **Elke afwijking opent de matiging van lid 6**, ook een andere bestemming (lid 3) of alleen een ruimere weekgrens (lid 5) bij een boete die zelf binnen een half dagloon blijft. Een afwijking van lid 3 die er feitelijk geen is, doet dat niet. -/
theorem art7_650_lid6_elkeAfwijking : let o : Boeteoplegging := { op := 100, bedrag := 6000, dagloon := 16000, uurloon := 2000, minimumUurloon := 1500 }; let b (lid : Nat) : Arbeidsboetebeding := { voorbeeldBoete with afwijking := some (.schriftelijk, [lid]) }
    { b 3 with bestemming := { onmiddellijk := [.werkgever] } }.naMatiging o (some 100) = 100 ∧ (b 5).naMatiging o (some 100) = 100 ∧ (b 3).naMatiging o (some 100) = 6000 := by decide

/-- **Ook het bedrag per eenheid mag zonder afwijking van lid 5 niet boven een half dagloon liggen**: bij € 160 per dag kan € 80 per eenheid, een cent meer niet. -/
theorem art7_650_lid5_perEenheid : let b (n : Nat) : Arbeidsboetebeding := { voorbeeldBoete with bedrag := .perEenheid n, afwijking := some (.schriftelijk, [4]) }
    (b 8000).geldigheid = .geldig ∧ (b 8001).geldigheid = .nietig := by decide

/-! ## Ook een gewone contractboete (art. 7:650 lid 8) -/

/-- Art. 7:650 lid 8: is dit een boete in de zin van dit artikel? Een boete op een voorschrift van de arbeidsovereenkomst (lid 1), en ook een boetebeding van art. 6:91 dat de werkgever bedingt. Een boete die de werknemer van de werkgever bedingt, niet. -/
@[artikel "7:650" 8]
def art7_650_lid8_isBoete (bedongenDoor : Arbeidspartij) (opVoorschrift bijTekortkoming prestatieVerschuldigd : Bool) : Bool := bedongenDoor == .werkgever && (opVoorschrift || art6_91_boetebeding bijTekortkoming prestatieVerschuldigd)

/-- Art. 7:650 lid 6 en 8: hoe staat een beding over een boete ervoor volgens dit artikel? -/
@[artikel "7:650" 6, artikel "7:650" 8]
def art7_650_lid8_geldigheid (bedongenDoor : Arbeidspartij) (opVoorschrift bijTekortkoming prestatieVerschuldigd : Bool) (b : Arbeidsboetebeding) : Geldigheid :=
  if art7_650_lid8_isBoete bedongenDoor opVoorschrift bijTekortkoming prestatieVerschuldigd then b.geldigheid else .geldig

/-- **Een boete op overtreding van een geheimhoudings- of concurrentiebeding kan de werkgever niet buiten art. 7:650 om afspreken** door haar een contractboete te noemen. Staat de werkgever zelf een boete toe aan de werknemer, dan geldt dit artikel niet. -/
theorem art7_650_lid8_contractboete (b : Arbeidsboetebeding) : art7_650_lid8_geldigheid .werkgever false true true b = b.geldigheid ∧ art7_650_lid8_geldigheid .werkgever true false false b = b.geldigheid ∧
    (∀ v, art7_650_lid8_geldigheid .werknemer v true true b = .geldig) ∧ art7_650_lid8_geldigheid .werkgever false false true b = .geldig ∧ art7_650_lid8_geldigheid .werkgever false true false b = .geldig := ⟨rfl, rfl, fun v => by cases v <;> rfl, rfl, rfl⟩

/-! ## De boete van het loon aftrekken (art. 7:632 lid 1 onder b) -/

/-- Art. 7:632 lid 1 onder b met 7:650: de vordering waarmee de werkgever wil verrekenen. Uit een nietig beding volgt geen boete "volgens artikel 650"; `none`: dan is er niets te verrekenen. `bewijs` met `bedrag`, `tijd`, `reden` en `bepaling`: het schriftelijke bewijs dat hij afgaf. -/
@[artikel "7:632" 1, artikel "7:650" 2, artikel "7:650" 6]
def Arbeidsboetebeding.tegenvordering (b : Arbeidsboetebeding) (o : Boeteoplegging) (bewijs bedrag tijd reden bepaling : Bool) : Option Loontegenvordering :=
  if b.magOpleggen o then some (.boete bewijs bedrag tijd reden bepaling b.schriftelijk) else none

/-- **Een boete die mag, kan met het bewijs erbij van het loon af; een boete uit een nietig of mondeling beding niet.** -/
theorem art7_650_met_632 : let o : Boeteoplegging := { op := 100, bedrag := 6000, dagloon := 16000, uurloon := 2000, minimumUurloon := 1500 }
    voorbeeldBoete.tegenvordering o true true true true true = some goedeBoete ∧ (voorbeeldBoete.tegenvordering o true true true false true).map (·.toegelaten) = some false ∧
    { voorbeeldBoete with schriftelijk := false }.tegenvordering o true true true true true = none ∧ { voorbeeldBoete with bestemming := { onmiddellijk := [.werkgever] } }.tegenvordering o true true true true true = none := by decide

/-- **Bij een werkweek van vijf dagen passen de boetes van een week precies in het tiende deel van het weekloon.** Een half dagloon is dan een tiende van vijf daglonen (art. 7:650 lid 5 en 7:632 lid 2). Bij minder werkdagen is art. 7:632 strenger: bij drie dagen van € 160 mag van € 80 boete maar € 48 van het loon af. -/
theorem art7_650_lid5_tiende (dagloon boete minimum voet : Nat) (h : binnenHalveDag dagloon boete = true) :
    ({ loon := 5 * dagloon, minimum := minimum, beslagvrij := voet, vorderingen := [(goedeBoete, boete)] } : Loonverrekening).boetes = boete ∧
    ({ loon := 3 * 16000, minimum := 0, beslagvrij := 0, vorderingen := [(goedeBoete, 8000)] } : Loonverrekening).boetes = 4800 ∧ binnenHalveDag 16000 8000 = true := by
  refine ⟨?_, by decide, by decide⟩
  have hb : 2 * boete ≤ dagloon := by simpa [binnenHalveDag] using h
  have hs : ({ loon := 5 * dagloon, minimum := minimum, beslagvrij := voet, vorderingen := [(goedeBoete, boete)] } : Loonverrekening).som (·.isBoete) = boete := by
    simp [Loonverrekening.som, goedeBoete, Loontegenvordering.toegelaten, Loontegenvordering.isBoete]
  unfold Loonverrekening.boetes
  rw [hs]
  simp only
  omega

/-! ## Boete of schadevergoeding (art. 7:651) -/

/-- Wat de werkgever voor een feit vraagt. Feiten hebben een nummer. -/
@[artikel "7:651" 1]
inductive Werkgeversactie where
  | boete (feit : Nat)
  | schadevergoeding (feit : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:651 lid 1: mag de werkgever dit allemaal samen? Niet voor een zelfde feit boete heffen "en tevens schadevergoeding vorderen". -/
@[artikel "7:651" 1]
def art7_651_lid1_mag (acties : List Werkgeversactie) : Bool := acties.all fun
  | .boete feit => !acties.contains (.schadevergoeding feit)
  | .schadevergoeding _ => true

/-- **Voor elk feit kiest de werkgever: boete of schadevergoeding.** Dat hij een boete had kunnen opleggen, kost hem zijn schadevergoeding niet, en voor twee feiten kan hij ze naast elkaar vragen. -/
theorem art7_651_lid1_perFeit (a b : Nat) : art7_651_lid1_mag [.schadevergoeding a] = true ∧ art7_651_lid1_mag [.boete a] = true ∧
    (art7_651_lid1_mag [.boete a, .schadevergoeding b] = true ↔ a ≠ b) ∧ (art7_651_lid1_mag [.schadevergoeding b, .boete a] = true ↔ a ≠ b) := by
  refine ⟨rfl, by simp [art7_651_lid1_mag], ?_, ?_⟩ <;> simp [art7_651_lid1_mag]

/-- Een afspraak over boete en schadevergoeding. -/
@[artikel "7:651" 2]
inductive Cumulatiebeding where
  /-- De werkgever mag voor een zelfde feit beide vragen. -/
  | beide
  /-- De werkgever krijgt alleen de boete, ook als de schade hoger is. -/
  | alleenBoete
  deriving DecidableEq, Repr

/-- Art. 7:651 lid 2: "Elk beding in strijd met de tweede zin van lid 1 is nietig". Een beding over de eerste zin noemt dit lid niet. -/
@[artikel "7:651" 2]
def art7_651_lid2_beding : Cumulatiebeding → Geldigheid
  | .beide => .nietig
  | .alleenBoete => .geldig

/-- Art. 7:651 lid 1 en 2: wat de werkgever voor één feit krijgt. `kiestBoete`: zijn keuze (lezing 7). -/
@[artikel "7:651" 1, artikel "7:651" 2]
def art7_651_ontvangt (beding : Option Cumulatiebeding) (kiestBoete : Bool) (boete schade : Nat) : Nat := match beding.filter fun b => art7_651_lid2_beding b == .geldig with
  | some .beide => boete + schade
  | some .alleenBoete => boete
  | none => if kiestBoete then boete else schade

/-- **Boven op de schadevergoeding een boete vragen kan in een gewoon contract wel, in een arbeidsovereenkomst niet.** Art. 6:92 lid 2 laat die afspraak toe; art. 7:651 lid 2 maakt haar nietig. Zonder afspraak komt de boete in Boek 6 in de plaats van de schadevergoeding, terwijl de werkgever hier kan kiezen voor de hogere schade. -/
theorem art7_651_naast_6_92 (k : Bool) (boete schade : Nat) : ({ inPlaatsVanSchade := false } : Boeteverzoek).toegekend boete schade = boete + schade ∧ art7_651_ontvangt (some .beide) k boete schade = art7_651_ontvangt none k boete schade ∧
    art7_651_ontvangt (some .beide) k boete schade ≤ max boete schade ∧ ({} : Boeteverzoek).toegekend boete schade = boete ∧ art7_651_ontvangt none true boete schade = boete ∧ art7_651_ontvangt none false boete schade = schade ∧ art7_651_ontvangt (some .alleenBoete) k boete schade = boete := by
  refine ⟨rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  cases k
  · exact Nat.le_max_right _ _
  · exact Nat.le_max_left _ _

/-! ## Hoe lang mag de proeftijd zijn (art. 7:652 lid 3 tot en met 7) -/

/-- Voor hoe lang de arbeidsovereenkomst is aangegaan. -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 5]
inductive Contractduur where
  | onbepaald
  /-- Voor bepaalde tijd, tot en met een kalenderdatum. -/
  | totDatum (totEnMet : Dag)
  /-- Voor bepaalde tijd, waarbij het einde "niet op een kalenderdatum is gesteld", zoals de duur van een project. `uiterlijk`: de dag waarop zij in elk geval eindigt, als die is afgesproken. -/
  | zonderDatum (uiterlijk : Option Dag)
  deriving DecidableEq, Repr

/-- De laatste dag van de overeenkomst, als die bij het aangaan vaststaat of een uiterste heeft. -/
@[artikel "7:652" 4, artikel "7:652" 6]
def Contractduur.uiterlijk : Contractduur → Option Dag
  | .onbepaald => none
  | .totDatum t => some t
  | .zonderDatum u => u

/-- Een eerdere arbeidsovereenkomst van dezelfde werknemer (art. 7:652 lid 6 onder b en c). -/
@[artikel "7:652" 6]
structure EerdereArbeid where
  dienst : Dienstverband
  /-- De nieuwe overeenkomst is ten opzichte van deze "opvolgend" (lezing 12). -/
  opvolgend : Bool := true
  /-- De nieuwe overeenkomst eist "duidelijk andere vaardigheden" dan deze. -/
  andereVaardigheden : Bool := false
  /-- "of verantwoordelijkheden" -/
  andereVerantwoordelijkheden : Bool := false
  deriving DecidableEq, Repr

/-- De arbeidsovereenkomst waarbij een proeftijd wordt afgesproken. -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 5, artikel "7:652" 6, artikel "7:652" 7]
structure Proeftijdcontract where
  /-- De eerste dag waarvoor de overeenkomst geldt. -/
  van : Dag
  /-- De dag van "het aangaan": waarop partijen de overeenkomst sloten, vaak eerder dan de eerste dag. Zonder opgave die eerste dag. -/
  aangegaan : Dag := van
  duur : Contractduur
  werkgever : Nat := 1
  /-- De werkgevers van wie deze werkgever "ten aanzien van de verrichte arbeid redelijkerwijze geacht moet worden de opvolger … te zijn". -/
  opvolgerVan : List Nat := []
  /-- De eerdere overeenkomsten van de werknemer, in willekeurige volgorde. -/
  eerdere : List EerdereArbeid := []
  /-- Een ruimer maximum, in maanden, en waar dat staat (lid 7). -/
  ruimer : Option (Afspraakbron × Nat) := none
  deriving DecidableEq, Repr

/-- De nieuwe overeenkomst als dienstverband, om haar met eerdere te vergelijken. -/
@[artikel "7:652" 6]
def Proeftijdcontract.dienst (c : Proeftijdcontract) : Dienstverband := { van := c.van, totEnMet := c.duur.uiterlijk, werkgever := c.werkgever, opvolgerVan := c.opvolgerVan }

/-- Is `e` niet eerder geëindigd dan `f`? Een overeenkomst zonder einde loopt nog en geldt als laatste. -/
@[artikel "7:652" 6]
def EerdereArbeid.nietEerderGeeindigd (e f : EerdereArbeid) : Bool := match e.dienst.totEnMet, f.dienst.totEnMet with
  | none, _ => true
  | some _, none => false
  | some a, some b => decide (b ≤ a)

/-- Art. 7:652 lid 6 onder b en c: de eerder begonnen overeenkomsten met dezelfde werkgever of met een werkgever van wie deze de opvolger is. Werk bij een ander telt niet (lezing 12). -/
@[artikel "7:652" 6]
def Proeftijdcontract.reeks (c : Proeftijdcontract) : List EerdereArbeid := c.eerdere.filter fun e => decide (e.dienst.van < c.van) && c.dienst.zelfdeReeks e.dienst

/-- Art. 7:652 lid 6 onder b en c: "de vorige arbeidsovereenkomst": de laatst geëindigde uit de reeks, voor zover de nieuwe daarop opvolgt. Eindigden er meer op dezelfde dag, dan zijn het die allemaal (lezing 17). -/
@[artikel "7:652" 6]
def Proeftijdcontract.vorige (c : Proeftijdcontract) : List EerdereArbeid := let l := c.reeks.filter (·.opvolgend); l.filter fun e => l.all e.nietEerderGeeindigd

/-- Waarom er geen proeftijd kan zijn (art. 7:652 lid 6). -/
@[artikel "7:652" 6]
inductive Proeftijdverbod where
  /-- a: "aangegaan voor ten hoogste zes maanden". -/
  | kort
  /-- b: opvolgend bij dezelfde werkgever. -/
  | zelfdeWerkgever
  /-- c: opvolgend bij de opvolger van de vorige werkgever. -/
  | opvolger
  deriving DecidableEq, Repr

/-- Art. 7:652 lid 6: welke verboden gelden? De uitzondering voor andere vaardigheden of verantwoordelijkheden staat alleen in onderdeel b. -/
@[artikel "7:652" 6]
def Proeftijdcontract.verboden (c : Proeftijdcontract) : List Proeftijdverbod :=
  (if c.duur.uiterlijk.any fun t => decide (t ≤ eindeMaanden c.van 6) then [.kort] else []) ++
  (if c.vorige.any fun e => e.dienst.werkgever == c.werkgever && !(e.andereVaardigheden || e.andereVerantwoordelijkheden) then [.zelfdeWerkgever] else []) ++ (if c.vorige.any (·.dienst.werkgever != c.werkgever) then [.opvolger] else [])

/-- Valt de overeenkomst onder lid 4 onder a of onder lid 5? Alleen daarvan laat lid 7 afwijken. -/
@[artikel "7:652" 4, artikel "7:652" 5, artikel "7:652" 7]
def Proeftijdcontract.eenMaand (c : Proeftijdcontract) : Bool := match c.duur with
  | .onbepaald => false
  | .totDatum t => decide (t < eindeMaanden c.van 24)
  | .zonderDatum _ => true

/-- Art. 7:652 lid 3 tot en met 6: hoeveel maanden de proeftijd volgens de wet ten hoogste duurt; nul als er geen kan zijn. -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 5, artikel "7:652" 6]
def Proeftijdcontract.wettelijkMaximum (c : Proeftijdcontract) : Nat := if c.verboden ≠ [] then 0 else if c.eenMaand then 1 else 2

/-- Art. 7:652 lid 7 en 8: hoe dwingend het maximum is. -/
@[artikel "7:652" 7, artikel "7:652" 8]
def Proeftijdcontract.dwang (c : Proeftijdcontract) : Arbeidsdwang := if c.verboden = [] ∧ c.eenMaand then .tenNadeleAlleen collectieveBronnen (some .nietig) else .dwingend (some .nietig)

/-- Art. 7:652 lid 3 tot en met 7: het maximum in maanden, met een geldige afwijking (lezing 13). -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 5, artikel "7:652" 6, artikel "7:652" 7]
def Proeftijdcontract.maximum (c : Proeftijdcontract) : Nat := ((c.ruimer.filter fun r => c.dwang.beding r.1 true == .geldig).map (·.2)).elim c.wettelijkMaximum (max c.wettelijkMaximum)

/-- **Precies zes maanden is te kort voor een proeftijd; één dag langer geeft een maand.** Dat geldt ook als de overeenkomst op de 31e begint en in februari eindigt. -/
theorem art7_652_lid6_zesMaanden : let m (van tot : Datum) := ({ van := van.nr, duur := .totDatum tot.nr } : Proeftijdcontract).wettelijkMaximum
    m ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ = 0 ∧ m ⟨2026, 1, 1⟩ ⟨2026, 7, 1⟩ = 1 ∧ m ⟨2026, 8, 31⟩ ⟨2027, 2, 28⟩ = 0 ∧ m ⟨2026, 8, 31⟩ ⟨2027, 3, 1⟩ = 1 ∧ m ⟨2027, 8, 31⟩ ⟨2028, 2, 29⟩ = 0 ∧ m ⟨2027, 8, 31⟩ ⟨2028, 3, 1⟩ = 1 := by decide +kernel

/-- **Precies twee jaar geeft al twee maanden; een dag korter maar één.** Van 1 maart 2026 loopt twee jaar tot en met 29 februari 2028; wie op 29 februari 2028 begint, is op 28 februari 2030 twee jaar verder. -/
theorem art7_652_lid4_tweeJaar : let m (van tot : Datum) := ({ van := van.nr, duur := .totDatum tot.nr } : Proeftijdcontract).wettelijkMaximum
    m ⟨2026, 1, 1⟩ ⟨2027, 12, 31⟩ = 2 ∧ m ⟨2026, 1, 1⟩ ⟨2027, 12, 30⟩ = 1 ∧ m ⟨2026, 3, 1⟩ ⟨2028, 2, 29⟩ = 2 ∧ m ⟨2026, 3, 1⟩ ⟨2028, 2, 28⟩ = 1 ∧ m ⟨2028, 2, 29⟩ ⟨2030, 2, 28⟩ = 2 ∧ m ⟨2028, 2, 29⟩ ⟨2030, 2, 27⟩ = 1 := by decide +kernel

/-- **Een vast contract geeft twee maanden, een project zonder einddatum één**, hoe lang het ook duurt. Staat er een uiterste dag bij binnen zes maanden, dan kan er geen proeftijd zijn. -/
theorem art7_652_lid3_lid5 : let m (d : Contractduur) := ({ van := Datum.nr ⟨2026, 1, 1⟩, duur := d } : Proeftijdcontract).wettelijkMaximum
    m .onbepaald = 2 ∧ m (.zonderDatum none) = 1 ∧ m (.zonderDatum (some (Datum.nr ⟨2030, 1, 1⟩))) = 1 ∧ m (.zonderDatum (some (Datum.nr ⟨2026, 7, 1⟩))) = 1 ∧ m (.zonderDatum (some (Datum.nr ⟨2026, 6, 30⟩))) = 0 := by decide +kernel

/-- **Bij dezelfde baas geen tweede proeftijd, tenzij het werk duidelijk iets anders vraagt; bij de opvolger van de baas nooit.** Een baan bij een ander ertussen verandert dat niet. De vergelijking is met de laatst geëindigde overeenkomst in de reeks, in welke volgorde zij ook staan. -/
theorem art7_652_lid6_opvolgend : let e (w van : Nat) : EerdereArbeid := { dienst := { van := van, totEnMet := some (van + 99), werkgever := w } }
    let c (o : List Nat) (l : List EerdereArbeid) : Proeftijdcontract := { van := 1000, duur := .onbepaald, opvolgerVan := o, eerdere := l }
    (c [] [e 1 800]).verboden = [.zelfdeWerkgever] ∧ (c [] [{ e 1 800 with andereVaardigheden := true }]).verboden = [] ∧ (c [] [{ e 1 800 with andereVerantwoordelijkheden := true }]).verboden = [] ∧ (c [] [{ e 1 800 with opvolgend := false }]).verboden = [] ∧
    (c [2] [e 2 800]).verboden = [.opvolger] ∧ (c [2] [{ e 2 800 with andereVaardigheden := true, andereVerantwoordelijkheden := true }]).verboden = [.opvolger] ∧ (c [] [e 2 800]).verboden = [] ∧ (c [] [e 2 900, e 1 800]).verboden = [.zelfdeWerkgever] ∧
    (let ander := { e 1 900 with andereVaardigheden := true }; (c [2] [ander, e 2 800]).verboden = [] ∧ (c [2] [e 2 800, ander]).verboden = [] ∧ (c [] [e 1 950, ander]).verboden = [.zelfdeWerkgever] ∧ (c [] [ander, e 1 950]).verboden = [.zelfdeWerkgever]) ∧ (c [] [e 1 1000]).verboden = [] ∧ (c [] [e 1 800]).maximum = 0 ∧ (c [2] [e 2 800]).maximum = 0 := by decide +kernel

/-- **Het laatst geëindigde werk telt, in welke volgorde de overeenkomsten ook staan.** Contract A liep van dag 500 tot en met 999, een kort contract B voor ander werk daarbinnen van dag 600 tot en met 610: A is de vorige, dus geen proeftijd. Een contract dat nog loopt, gaat voor. Eindigden er twee op dezelfde dag, dan
is één verbod genoeg: bij dezelfde werkgever zonder duidelijk ander werk (onderdeel b), of bij een voorganger (onderdeel c), ook als het andere contract een proeftijd zou toelaten. -/
theorem art7_652_lid6_laatstGeeindigd : let e (w van : Nat) (tot : Option Nat) (ander : Bool) : EerdereArbeid := { dienst := { van := van, totEnMet := tot, werkgever := w }, andereVaardigheden := ander }
    let v (x y : EerdereArbeid) := [[x, y], [y, x]].map fun l => ({ van := 1000, duur := .onbepaald, opvolgerVan := [2], eerdere := l } : Proeftijdcontract).verboden
    v (e 1 500 (some 999) false) (e 1 600 (some 610) true) = [[.zelfdeWerkgever], [.zelfdeWerkgever]] ∧ v (e 1 500 (some 999) true) (e 1 600 (some 610) false) = [[], []] ∧ v (e 1 500 none true) (e 1 600 (some 999) false) = [[], []] ∧
    v (e 1 500 (some 999) true) (e 1 600 (some 999) false) = [[.zelfdeWerkgever], [.zelfdeWerkgever]] ∧ v (e 1 500 (some 999) true) (e 2 600 (some 999) true) = [[.opvolger], [.opvolger]] ∧ v (e 1 500 none true) (e 2 600 none false) = [[.opvolger], [.opvolger]] ∧
    v (e 1 500 (some 999) false) (e 2 600 (some 999) false) = [[.zelfdeWerkgever, .opvolger], [.zelfdeWerkgever, .opvolger]] ∧ v (e 1 500 (some 998) false) (e 2 600 (some 999) false) = [[.opvolger], [.opvolger]] ∧
    v (e 1 500 (some 900) false) { e 2 600 (some 950) false with opvolgend := false } = [[.zelfdeWerkgever], [.zelfdeWerkgever]] := by decide +kernel

/-- **Een cao kan de ene maand verlengen, maar geen proeftijd geven waar de wet die verbiedt.** Bij een contract van een jaar of een project zonder einddatum kan een cao of bestuursregeling meer toestaan; de werkgever en de werknemer zelf kunnen dat niet. Bij een half jaar, bij een vast contract, bij twee jaar en
bij opvolging verandert ook de cao niets. -/
theorem art7_652_lid7_cao : let m (d : Contractduur) (b : Afspraakbron) := ({ van := Datum.nr ⟨2026, 1, 1⟩, duur := d, ruimer := some (b, 3) } : Proeftijdcontract).maximum
    let jaar : Contractduur := .totDatum (Datum.nr ⟨2026, 12, 31⟩)
    (∀ b ∈ [Afspraakbron.cao, .bestuursorgaan], m jaar b = 3 ∧ m (.zonderDatum none) b = 3 ∧ m (.totDatum (Datum.nr ⟨2026, 6, 30⟩)) b = 0 ∧ m (.zonderDatum (some (Datum.nr ⟨2026, 6, 30⟩))) b = 0 ∧ m .onbepaald b = 2 ∧ m (.totDatum (Datum.nr ⟨2027, 12, 31⟩)) b = 2) ∧
    (∀ b ∈ [Afspraakbron.schriftelijk, .mondeling], m jaar b = 1 ∧ m (.zonderDatum none) b = 1) ∧
    ({ van := Datum.nr ⟨2026, 1, 1⟩, duur := jaar, ruimer := some (.cao, 3), eerdere := [{ dienst := { van := 1 } }] } : Proeftijdcontract).maximum = 0 := by decide +kernel

/-! ## Het beding zelf (art. 7:652 lid 1, 2 en 8) -/

/-- Een proeftijd, voor elke partij tot en met een dag. -/
@[artikel "7:652" 1, artikel "7:652" 2]
structure Proeftijdbeding where
  contract : Proeftijdcontract
  schriftelijk : Bool := true
  /-- De dag waarop de proeftijd zo is overeengekomen. Zonder opgave de dag van het aangaan. -/
  overeengekomen : Dag := contract.aangegaan
  totEnMet : Arbeidspartij → Dag

/-- Art. 7:652 lid 1: is de proeftijd "voor beide partijen gelijk"? -/
@[artikel "7:652" 1]
def Proeftijdbeding.gelijk (p : Proeftijdbeding) : Bool := p.totEnMet .werkgever == p.totEnMet .werknemer

/-- Art. 7:652 lid 3 en 4: is de proeftijd "bij het aangaan" van de arbeidsovereenkomst overeengekomen, of daarvoor (lezing 16)? -/
@[artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 5]
def Proeftijdbeding.bijAangaan (p : Proeftijdbeding) : Bool := decide (p.overeengekomen ≤ p.contract.aangegaan)

/-- Art. 7:652 lid 1 tot en met 8: hoe staat de proeftijd ervoor (lezing 9 en 10)? -/
@[artikel "7:652" 1, artikel "7:652" 2, artikel "7:652" 3, artikel "7:652" 4, artikel "7:652" 8]
def Proeftijdbeding.geldigheid (p : Proeftijdbeding) : Geldigheid := if p.gelijk && p.schriftelijk && p.bijAangaan && decide (p.totEnMet .werknemer ≤ eindeMaanden p.contract.van p.contract.maximum) then .geldig else .nietig

/-- De laatste dag van de proeftijd die overblijft; `none`: er is geen proeftijd, want een nietig beding houdt niets over (lezing 10). -/
@[artikel "7:652" 8]
def Proeftijdbeding.overgebleven (p : Proeftijdbeding) : Option Dag := if p.geldigheid = .geldig ∧ p.contract.van ≤ p.totEnMet .werknemer then some (p.totEnMet .werknemer) else none

/-- Is dag `op` een dag van een geldige proeftijd? -/
@[artikel "7:652" 1, artikel "7:652" 8]
def Proeftijdbeding.loopt (p : Proeftijdbeding) (op : Dag) : Bool := decide (p.contract.van ≤ op) && p.overgebleven.any (op ≤ ·)

/-- **Eén dag te lang, en er is helemaal geen proeftijd.** Bij een vast contract vanaf 1 januari kan zij tot en met 28 februari lopen; met 1 maart erbij is ook de eerste dag geen proeftijd meer. Vanaf 31 januari loopt twee maanden tot en met 30 maart. Ongelijk of mondeling is ook nietig. De arbeidsovereenkomst blijft bestaan (art. 3:41). -/
theorem art7_652_lid8_teLang : let p (van : Datum) (g n : Datum) : Proeftijdbeding := { contract := { van := van.nr, duur := .onbepaald }, totEnMet := fun | .werkgever => g.nr | .werknemer => n.nr }
    let goed := p ⟨2026, 1, 1⟩ ⟨2026, 2, 28⟩ ⟨2026, 2, 28⟩; let lang := p ⟨2026, 1, 1⟩ ⟨2026, 3, 1⟩ ⟨2026, 3, 1⟩
    goed.overgebleven = some (Datum.nr ⟨2026, 2, 28⟩) ∧ goed.loopt (Datum.nr ⟨2026, 1, 1⟩) = true ∧ goed.loopt (Datum.nr ⟨2026, 2, 28⟩) = true ∧ goed.loopt (Datum.nr ⟨2026, 3, 1⟩) = false ∧ goed.loopt (Datum.nr ⟨2025, 12, 31⟩) = false ∧
    lang.geldigheid = .nietig ∧ lang.overgebleven = none ∧ lang.loopt (Datum.nr ⟨2026, 1, 1⟩) = false ∧ (p ⟨2027, 1, 31⟩ ⟨2027, 3, 30⟩ ⟨2027, 3, 30⟩).geldigheid = .geldig ∧ (p ⟨2027, 1, 31⟩ ⟨2027, 3, 31⟩ ⟨2027, 3, 31⟩).geldigheid = .nietig ∧
    (p ⟨2026, 1, 1⟩ ⟨2026, 2, 28⟩ ⟨2026, 1, 31⟩).geldigheid = .nietig ∧ (p ⟨2026, 1, 1⟩ ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩).geldigheid = .nietig ∧ { goed with schriftelijk := false }.geldigheid = .nietig ∧
    art3_41_perDeel .meerzijdig [{}, { gebreken := [.anders lang.geldigheid] }] = [.geldig, .nietig] := by decide +kernel

/-- **Een proeftijd die pas na het sluiten van het contract wordt getekend, is nietig.** Het vaste contract loopt vanaf 1 januari 2026. Is het die dag gesloten en de proeftijd op 10 februari getekend, dan geldt zij niet, ook al valt zij binnen twee maanden. Is het contract op 15 december gesloten, dan kan de proeftijd
tot en met die dag worden afgesproken, maar op 16 december niet meer, hoewel het werk dan nog moet beginnen. Voor een contract van een jaar geldt hetzelfde. -/
theorem art7_652_lid3_lid4_bijAangaan : let p (d : Contractduur) (aangegaan overeengekomen : Datum) : Proeftijdbeding := { contract := { van := Datum.nr ⟨2026, 1, 1⟩, aangegaan := aangegaan.nr, duur := d }, overeengekomen := overeengekomen.nr, totEnMet := fun _ => Datum.nr ⟨2026, 1, 31⟩ }
    ∀ d ∈ [Contractduur.onbepaald, .totDatum (Datum.nr ⟨2026, 12, 31⟩), .zonderDatum none], (p d ⟨2026, 1, 1⟩ ⟨2026, 2, 10⟩).geldigheid = .nietig ∧ (p d ⟨2026, 1, 1⟩ ⟨2026, 1, 2⟩).geldigheid = .nietig ∧ (p d ⟨2026, 1, 1⟩ ⟨2026, 1, 1⟩).geldigheid = .geldig ∧
      (p d ⟨2025, 12, 15⟩ ⟨2025, 12, 15⟩).geldigheid = .geldig ∧ (p d ⟨2025, 12, 15⟩ ⟨2025, 12, 16⟩).geldigheid = .nietig ∧ (p d ⟨2025, 12, 15⟩ ⟨2025, 12, 10⟩).geldigheid = .geldig := by decide +kernel

/-- **Waar geen proeftijd kan zijn, is zelfs één dag nietig**, ook als een cao haar toestaat. Hier duurt de overeenkomst een half jaar. -/
theorem art7_652_lid6_eenDag : let p (tot : Datum) : Proeftijdbeding := { contract := { van := Datum.nr ⟨2026, 1, 1⟩, duur := .totDatum tot.nr, ruimer := some (.cao, 1) }, totEnMet := fun _ => Datum.nr ⟨2026, 1, 1⟩ }
    (p ⟨2026, 6, 30⟩).geldigheid = .nietig ∧ (p ⟨2026, 6, 30⟩).overgebleven = none ∧ (p ⟨2026, 7, 1⟩).geldigheid = .geldig ∧ (p ⟨2026, 7, 1⟩).loopt (Datum.nr ⟨2026, 1, 1⟩) = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
