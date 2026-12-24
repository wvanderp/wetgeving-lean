import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel IV, derde afdeling, § 4: teruggave en bewaring van beslag (art. 116–119a)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Deze module gebruikt alleen lichte onderdelen van het wetboek, zodat andere wetten haar kunnen importeren.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 116 lid 1: de (hulp)officier houdt het beslag alleen in stand in het belang van de strafvordering; anders gaat het voorwerp
onverwijld terug naar degene bij wie het in beslag is genomen. -/
@[artikel "116" 1]
def art116_teruggave (belangStrafvordering : Bool) : Bool := !belangStrafvordering

/-- Wat er na afstand met het voorwerp kan gebeuren (art. 116 lid 2). -/
@[artikel "116" 2]
inductive Afstandsgevolg where
  /-- a: terug naar de redelijkerwijs rechthebbende. -/
  | teruggaveRechthebbende
  /-- b: bewaren voor de rechthebbende, als teruggave nog niet kan. -/
  | bewaren
  /-- c: handelen alsof het verbeurd is verklaard of onttrokken is aan het verkeer. -/
  | alsVerbeurd
  deriving DecidableEq, Repr

/-- De afstand of het zwijgen van degene bij wie beslag ligt (art. 116 lid 2–4). -/
@[artikel "116" 2, artikel "116" 3]
structure Afstandssituatie where
  /-- Lid 2: hij verklaart schriftelijk afstand te doen. -/
  afstand : Bool := false
  /-- Lid 2 onder c: hij verklaart dat het voorwerp van hem is. -/
  verklaartEigenaar : Bool := false
  rechthebbendeBekend : Bool := false
  /-- Lid 3: de dag van de schriftelijke kennisgeving van het voornemen. -/
  kennisgeving : Option Dag := none
  /-- Lid 3: hij beklaagde zich binnen veertien dagen. -/
  beklaagd : Option Dag := none
  beklagOngegrond : Bool := false
  deriving DecidableEq, Repr

/-- Art. 116 lid 3: is de weg zonder afstand vrij? Veertien dagen na de kennisgeving zonder tijdig beklag, of met een ongegrond
beklag. -/
@[artikel "116" 3]
def Afstandssituatie.geenBezwaar (s : Afstandssituatie) (op : Dag) : Bool :=
  s.kennisgeving.any fun k => if s.beklaagd.any (tijdig k 14) then s.beklagOngegrond else decide (uitersteDag k 14 < op)

/-- Art. 116 lid 2 en 3: is deze beslissing mogelijk? De beslissing onder c vraagt altijd afstand. -/
@[artikel "116" 2, artikel "116" 3]
def Afstandssituatie.mogelijk (s : Afstandssituatie) (op : Dag) : Afstandsgevolg → Bool
  | .teruggaveRechthebbende => (s.afstand || s.geenBezwaar op) && s.rechthebbendeBekend
  | .bewaren => (s.afstand || s.geenBezwaar op) && !s.rechthebbendeBekend
  | .alsVerbeurd => s.afstand && s.verklaartEigenaar

/-- **Zwijgen kost de beslagene het voorwerp, maar nooit aan de Staat.** Zonder verklaring kan het naar een ander gaan, niet als verbeurd
worden behandeld. -/
theorem art116_zwijgen (s : Afstandssituatie) (op : Dag) (h : s.afstand = false) : s.mogelijk op .alsVerbeurd = false := by
  simp [Afstandssituatie.mogelijk, h]

/-- Art. 116 lid 4: vooruitlopend op teruggave het voorwerp al bij de rechthebbende in bewaring geven, die het mag gebruiken: als de
beslagene het kennelijk door een strafbaar feit aan hem onttrok. -/
@[artikel "116" 4]
def art116_lid4_voorlopigTerug (s : Afstandssituatie) (kennelijkOnttrokkenDoorStrafbaarFeit : Bool) : Bool :=
  !s.afstand && s.rechthebbendeBekend && kennelijkOnttrokkenDoorStrafbaarFeit

/-- Art. 116 lid 5 en 6: wordt de rechthebbende bekend, dan volgt teruggave; ieders burgerlijke rechten blijven gelijk. -/
@[artikel "116" 5, artikel "116" 6]
def art116_lid5_teruggeven (inBewaring rechthebbendeBekend : Bool) : Bool := inBewaring && rechthebbendeBekend

/-- Een voorwerp waarvoor een machtiging wordt gevraagd (art. 117 lid 2). -/
@[artikel "117" 2]
structure Beslagvoorwerp where
  /-- a. -/ ongeschiktVoorOpslag : Bool := false
  /-- b: de bewaarkosten staan niet in verhouding tot de waarde. -/ duur : Bool := false
  /-- c: vervangbaar, met eenvoudig te bepalen tegenwaarde. -/ vervangbaar : Bool := false
  /-- Ongecontroleerd bezit is in strijd met de wet of het algemeen belang. -/ gevaarlijkBezit : Bool := false
  deriving DecidableEq, Repr

/-- Wat er met een beslagen voorwerp kan gebeuren (art. 117 lid 1). -/
@[artikel "117" 1]
inductive Beschikking117 where
  | vervreemden | vernietigen | prijsgeven | anderDoel
  deriving DecidableEq, Repr

/-- Art. 117 lid 1 en 2: kan het openbaar ministerie hiervoor machtiging geven? Bij ongewenst bezit alleen tot vernietiging. -/
@[artikel "117" 1, artikel "117" 2]
def Beslagvoorwerp.machtiging (v : Beslagvoorwerp) (b : Beschikking117) : Bool :=
  if v.gevaarlijkBezit then b == .vernietigen else v.ongeschiktVoorOpslag || v.duur || v.vervangbaar

/-- Wapens of drugs mogen dus nooit worden verkocht. -/
theorem art117_nooitVerkopen (v : Beslagvoorwerp) (h : v.gevaarlijkBezit = true) : v.machtiging .vervreemden = false := by
  simp [Beslagvoorwerp.machtiging, h]

/-- Art. 117 lid 3 en 4: de bewaarder bepaalt de waarde op dat ogenblik; bij verkoop blijft het beslag op de opbrengst rusten. -/
@[artikel "117" 3, artikel "117" 4]
def art117_beslagOpOpbrengst (b : Beschikking117) (tegenBaat : Bool) : Bool := b == .vervreemden && tegenBaat

/-- Art. 117 lid 5: de dag waarna de bewaarder zelf mag handelen als het openbaar ministerie niet op zijn verzoek beslist: zes weken. -/
@[artikel "117" 5]
def art117_lid5_vanaf (verzoek : Dag) : Dag := uitersteDag verzoek 42 + 1

/-- Art. 117a: is de rechter-commissaris bezig, dan hoort hij van beslissingen op grond van art. 116 en 117. -/
@[artikel "117a"]
def art117a_mededeling (onderzoekRC : Bool) : Bool := onderzoekRC

/-- Art. 118 lid 1 en 2: naar een bewaarder, zodra het onderzoek het toelaat: bij bewaring voor de rechthebbende, of als teruggave niet kan
en er geen machtiging is. Een andere bewaarder kan als dat nodig is. -/
@[artikel "118" 1, artikel "118" 2]
def art118_naarBewaarder (bewarenVoorRechthebbende teruggaveKan machtiging onderzoekLaatToe : Bool) : Bool :=
  onderzoekLaatToe && (bewarenVoorRechthebbende || (!teruggaveKan && !machtiging))

/-- De bewaring en haar einde (art. 118 lid 3–5). -/
@[artikel "118" 3, artikel "118" 4]
structure Bewaring118 where
  inbeslagneming : Dag
  geld : Bool := false
  /-- Lid 4: de rechter gelastte de bewaring (art. 353 lid 2 onder c); de dag waarop de uitspraak onherroepelijk werd, als dat zo is. -/
  lastRechter : Option (Option Dag) := none
  /-- Lid 5: de schriftelijke kennisgeving van de bewaarder. -/
  kennisgeving : Option Dag := none
  /-- Lid 5: het openbaar ministerie maakte binnen veertien dagen bezwaar. -/
  bezwaarOM : Bool := false
  deriving DecidableEq, Repr

/-- Art. 118 lid 3 en 4: vanaf welke dag kan de bewaarder de bewaring beëindigen? Twee jaar na de inbeslagneming (hier 730 dagen), en bij een
last van de rechter ook niet voor drie maanden (90 dagen) na het onherroepelijk worden. Geld blijft bewaard. -/
@[artikel "118" 3, artikel "118" 4]
def Bewaring118.vanaf (b : Bewaring118) : Option Dag :=
  if b.geld then none
  else match b.lastRechter with
    | none => some (b.inbeslagneming + 730)
    | some none => none
    | some (some d) => some (max (b.inbeslagneming + 730) (d + art136_maand 3))

/-- Art. 118 lid 5: mag de bewaarder op deze dag beëindigen? Hij moet het hebben aangekondigd, en veertien dagen wachten. -/
@[artikel "118" 5]
def Bewaring118.magBeeindigen (b : Bewaring118) (op : Dag) : Bool :=
  b.vanaf.any (fun v => decide (v ≤ op)) && !b.bezwaarOM && b.kennisgeving.any (fun k => decide (uitersteDag k 14 < op))

/-- **Wie langer dan twee jaar op zijn zaak wacht, kan zijn spullen kwijt zijn**: zonder last van de rechter telt alleen de tijd sinds de
inbeslagneming, niet of de zaak al is afgedaan. -/
theorem art118_tweeJaar (d : Dag) : ({ inbeslagneming := d } : Bewaring118).vanaf = some (d + 730) := rfl

/-- Art. 118a: teruggave van conservatoir beslag tegen zekerheid (storting of waarborg) die het openbaar ministerie aanvaardt. -/
@[artikel "118a" 1, artikel "118a" 2]
def art118a_teruggave (conservatoir zekerheid aanvaard : Bool) : Bool := conservatoir && zekerheid && aanvaard

/-- Wat de bewaarder doet na een last tot teruggave (art. 119). -/
@[artikel "119"]
inductive Teruggave119 where
  | voorwerp
  /-- Lid 2: de prijs die het voorwerp opbracht of redelijkerwijs had opgebracht. -/
  | prijs
  /-- Lid 3: ter beschikking houden. -/
  | beschikbaarHouden
  /-- Lid 4: niets, zolang er civiel beslag van een derde op rust. -/
  | geblokkeerd
  deriving DecidableEq, Repr

/-- Art. 119 lid 1–4: hoe de bewaarder de last uitvoert. -/
@[artikel "119" 1, artikel "119" 2, artikel "119" 3, artikel "119" 4]
def art119_uitvoering (beslagDerde lastBepaaltAnders bewaringBeeindigd kanTeruggeven : Bool) : Teruggave119 :=
  if beslagDerde && !lastBepaaltAnders then .geblokkeerd
  else if bewaringBeeindigd then .prijs
  else if kanTeruggeven then .voorwerp
  else .beschikbaarHouden

/-- Art. 119 lid 3, laatste zin: na een last van de rechter blijft het voorwerp minstens drie maanden na het onherroepelijk worden
beschikbaar. -/
@[artikel "119" 3]
def art119_beschikbaarTot (onherroepelijk : Dag) : Dag := onherroepelijk + art136_maand 3

/-- Art. 119a: aanbieden, bewaren en beschikbaar houden worden bij of krachtens algemene maatregel van bestuur geregeld. -/
@[artikel "119a"]
def art119a_onderwerpen : List String := ["aanbieden aan de bewaarder", "bewaren", "ter beschikking van het onderzoek houden"]

end Wetgeving.WetboekVanStrafvordering
