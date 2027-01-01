import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening

/-!
# Burgerlijk Wetboek Boek 6: de wettelijke rente (art. 6:119, 6:119a, 6:120 lid 1 en 6:125)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De hoogte van de rente staat in het Besluit vaststelling wettelijke rente (`BesluitWettelijkeRente.art1_wettelijkeRente`); de besluiten zijn hier invoer. Een rentevoet telt in
honderdsten van een procent (400 is 4%). Rente over een deel van een jaar gaat naar het aantal dagen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De rentevoet (art. 6:120) -/

/-- Een vastgestelde rentevoet met de dag waarop hij ingaat. -/
@[artikel "6:120" 1]
structure Rentebesluit where
  vanaf : Dag
  voet : Nat
  deriving DecidableEq, Repr

/-- Art. 6:120 lid 1: de rentevoet op een dag. Een nieuwe voet geldt "met ingang van dat tijdstip" ook voor rente die al loopt. De besluiten staan op volgorde, het
oudste vooraan. -/
@[artikel "6:120" 1]
def art6_120_voet (besluiten : List Rentebesluit) (op : Dag) : Nat := besluiten.foldl (fun v b => if b.vanaf ≤ op then b.voet else v) 0

/-- **Zonder vastgestelde voet loopt er geen rente**, en een besluit telt vanaf de dag zelf, niet eerder. -/
theorem art6_120_vanafDeDag (d : Nat) : art6_120_voet [] d = 0 ∧ art6_120_voet [⟨d, 400⟩] d = 400 ∧ art6_120_voet [⟨d + 1, 400⟩] d = 0 := by simp [art6_120_voet, Nat.not_succ_le_self]

/-! ## Rente en rente op rente (art. 6:119) -/

/-- De som van de rentevoeten over `n` dagen vanaf `van`. -/
def voetsom (voet : Dag → Nat) (van n : Nat) : Nat := ((List.range n).map fun i => voet (van + i)).sum

/-- De rente over `n` dagen binnen het verzuimjaar van `jaarVan` tot `jaarTot`, dat zonder schrikkeldag een jaar later eindigt. -/
@[artikel "6:119" 1]
def renteInJaar (voet : Dag → Nat) (bedrag jaarVan n : Nat) (jaarTot : Nat := Kalender.jarenLater jaarVan 1) : Nat :=
  bedrag * voetsom voet jaarVan n / (10000 * (jaarTot - jaarVan))

/-- Art. 6:119 lid 2: het bedrag waarover rente loopt na een aantal hele jaren verzuim: elk jaar "vermeerderd met de over dat jaar verschuldigde rente".
Elk jaar begint waar het vorige eindigde. Begon het verzuim op 29 februari, dan hoort 28 februari van een schrikkeljaar dus nog bij het oude jaar, dat dan 366 dagen telt. -/
@[artikel "6:119" 2]
def renteGrondslag (voet : Dag → Nat) (hoofdsom : Nat) (van : Dag) : Nat → Nat
  | 0 => hoofdsom
  | n + 1 =>
    let b := renteGrondslag voet hoofdsom van n
    let begin_ := Kalender.jarenLater van n
    let eind := Kalender.jarenLater van (n + 1)
    b + renteInJaar voet b begin_ (eind - begin_) eind

/-- Art. 6:119 lid 1 en 2: de wettelijke rente over een verzuim dat op `van` begint en op `tot` voorbij is; `tot` telt zelf niet mee. -/
@[artikel "6:119" 1, artikel "6:119" 2]
def art6_119_rente (voet : Dag → Nat) (hoofdsom : Nat) (van tot : Dag) : Nat :=
  let jaren := (Kalender.datumVan van).volleJaren (Kalender.datumVan tot)
  let begin_ := Kalender.jarenLater van jaren
  let b := renteGrondslag voet hoofdsom van jaren
  b + renteInJaar voet b begin_ (tot - begin_) (Kalender.jarenLater van (jaren + 1)) - hoofdsom

/-- De grondslag daalt nooit: rente wordt er alleen bij geteld. -/
theorem renteGrondslag_minstens (voet : Dag → Nat) (h : Nat) (van : Dag) (n : Nat) : h ≤ renteGrondslag voet h van n := by
  induction n with
  | zero => exact Nat.le_refl h
  | succ n ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- **Na een jaar loopt er rente over de rente.** Bij een verzonnen voet van 4% is € 1.000 na een jaar € 40 en na twee jaar € 81,60 aan rente, niet € 80. Bedragen in
centen. -/
theorem art6_119_renteOpRente : let van := Datum.nr ⟨2025, 3, 1⟩
    art6_119_rente (fun _ => 400) 100000 van (Datum.nr ⟨2026, 3, 1⟩) = 4000 ∧ art6_119_rente (fun _ => 400) 100000 van (Datum.nr ⟨2027, 3, 1⟩) = 8160 := by
  decide +kernel

/-- **Wie op 29 februari in verzuim raakt, betaalt ook over 28 februari van het volgende schrikkeljaar rente.** Over € 1.000.000 is de rente op 29 februari 2028 één dag hoger dan
op 28 februari, en na die vier jaar precies vier keer 6% met rente op rente. -/
theorem art6_119_schrikkeldag : let r := fun tot => art6_119_rente (fun _ => 600) 100000000 (Datum.nr ⟨2024, 2, 29⟩) (Datum.nr tot)
    r ⟨2028, 2, 28⟩ = 26228171 ∧ r ⟨2028, 2, 29⟩ = 26247696 ∧ r ⟨2028, 3, 1⟩ = 26268449 ∧ r ⟨2025, 2, 28⟩ = 6000000 := by decide +kernel

/-- **Een nieuwe rentevoet werkt meteen door in een lopende schuld.** Gaat de voet halverwege van 4% naar 2%, dan is de rente over het jaar geen € 40 meer. -/
theorem art6_120_lopend : let besluiten : List Rentebesluit := [⟨0, 400⟩, ⟨Datum.nr ⟨2025, 9, 1⟩, 200⟩]
    art6_119_rente (art6_120_voet besluiten) 100000 (Datum.nr ⟨2025, 3, 1⟩) (Datum.nr ⟨2026, 3, 1⟩) = 3008 := by decide +kernel

/-- Art. 6:119 lid 3: een afgesproken rente loopt door in plaats van de wettelijke als zij hoger is. Leeskeuze: beide zijn bedragen over hetzelfde tijdvak, want de wet vergelijkt met wat "krachtens de vorige leden verschuldigd zou zijn", dus met rente op rente (lid 2).
Andere lezing: vergelijk de rentevoeten. -/
@[artikel "6:119" 3]
def art6_119_lid3_verschuldigd (wettelijk : Nat) (bedongen : Option Nat) : Nat := bedongen.elim wettelijk (max wettelijk)

/-- Een schuldeiser gaat er door een lage afgesproken rente nooit op achteruit. -/
theorem art6_119_lid3_minstens (w : Nat) (b : Option Nat) : w ≤ art6_119_lid3_verschuldigd w b := by
  cases b with
  | none => exact Nat.le_refl w
  | some b => exact Nat.le_max_left w b

/-- **Een iets hogere afgesproken voet wint het niet altijd.** € 1.000, tien jaar: 4% met rente op rente geeft € 480,21, een afgesproken 4,1% zonder rente op rente € 410. Dan is de wettelijke rente verschuldigd; bij 5%, dus € 500, de afgesproken. -/
theorem art6_119_lid3_renteOpRente : let wettelijk := art6_119_rente (fun _ => 400) 100000 (Datum.nr ⟨2025, 3, 1⟩) (Datum.nr ⟨2035, 3, 1⟩)
    wettelijk = 48021 ∧ art6_119_lid3_verschuldigd wettelijk (some 41000) = wettelijk ∧ art6_119_lid3_verschuldigd wettelijk (some 50000) = 50000 := by decide +kernel

/-! ## Koersverlies (art. 6:125) -/

/-- Waar en in welk geld moet worden betaald. -/
@[artikel "6:125" 2]
structure Betaalplaats where
  nederlandsGeld : Bool
  inNederland : Bool
  /-- De schuldeiser woonde in Nederland toen de verbintenis ontstond. -/
  schuldeiserWoondeInNederland : Bool
  deriving DecidableEq, Repr

/-- Art. 6:125: naast de rente is er recht op vergoeding van koersverlies na het verzuim. Is alles Nederlands, dan niet. `schadeDoorKoers`: na het intreden van het verzuim veranderde de koers "ten opzichte van die van het geld van een of meer andere landen", en daardoor leed
de schuldeiser schade; een koers die in zijn voordeel verandert, geeft geen recht. -/
@[artikel "6:125" 1, artikel "6:125" 2]
def art6_125_koersverlies (schadeDoorKoers : Bool) (b : Betaalplaats) : Bool :=
  schadeDoorKoers && !(b.nederlandsGeld && b.inNederland && b.schuldeiserWoondeInNederland)

/-- **Eén buitenlands element is genoeg.** -/
theorem art6_125_buitenland (b : Betaalplaats) : art6_125_koersverlies true b = false ↔ b = ⟨true, true, true⟩ := by
  obtain ⟨g, p, w⟩ := b
  cases g <;> cases p <;> cases w <;> decide

/-! ## De handelsovereenkomst (art. 6:119a) -/

/-- Een partij bij een overeenkomst. -/
@[artikel "6:119a" 1]
structure Partij where
  natuurlijkPersoon : Bool
  /-- "handelen in de uitoefening van een beroep of bedrijf" -/
  inBeroepOfBedrijf : Bool
  deriving DecidableEq, Repr

/-- Een natuurlijk persoon in beroep of bedrijf, of een rechtspersoon. -/
@[artikel "6:119a" 1]
def Partij.handeltZakelijk (p : Partij) : Bool := !p.natuurlijkPersoon || p.inBeroepOfBedrijf

/-- Art. 6:119a lid 1: een handelsovereenkomst: "om baat", met een plicht "iets te geven of te doen", tussen zakelijke partijen. -/
@[artikel "6:119a" 1]
def art6_119a_handelsovereenkomst (omBaat ietsGevenOfDoen : Bool) (a b : Partij) : Bool := omBaat && ietsGevenOfDoen && a.handeltZakelijk && b.handeltZakelijk

/-- Art. 6:119a lid 1 en 2: de eerste dag waarover handelsrente loopt. Met een afgesproken uiterste dag: de dag daarna. Anders dertig dagen na de dag die volgt op de
ontvangst van de factuur, of van de prestatie als die later kwam of de factuurdatum niet vaststaat, of op de aanvaarding als die was bedongen en de factuur al binnen
was. -/
@[artikel "6:119a" 1, artikel "6:119a" 2]
def art6_119a_renteVanaf (uiterstedag factuur : Option Dag) (prestatie : Dag) (aanvaarding : Option Dag) : Dag :=
  match uiterstedag with
  | some d => d + 1
  | none =>
    let basis := match factuur with
      | none => prestatie
      | some f => match aanvaarding with
        | some a => if f < a then a else f
        | none => max f prestatie
    basis + 1 + 30

/-- De cijfers van beide partijen op één balansdatum, met die van hun groepsmaatschappijen (`Jaarcijfers.metGroep`, art. 2:397 lid 2). -/
@[artikel "6:119a" 6]
structure Balansdatum where
  op : Dag
  schuldenaar : Jaarcijfers
  schuldeiser : Jaarcijfers
  deriving DecidableEq, Repr

/-- De partijen bij een handelsovereenkomst, voor art. 6:119a lid 6. -/
@[artikel "6:119a" 6]
structure Handelspartijen where
  schuldenaar : Partij
  schuldeiser : Partij
  /-- De dag waarop de betaaltermijn is overeengekomen. -/
  geslotenOp : Dag
  /-- De opeenvolgende balansdata, de oudste vooraan. -/
  balansdata : List Balansdatum := []
  deriving DecidableEq, Repr

/-- De balansdata die meetellen: tot en met de dag waarop de termijn is overeengekomen. Lid 6 zegt wat partijen niet "kunnen" overeenkomen en maakt een beding daartegen nietig; dat wijst op dat moment. Groei of krimp daarna verandert het beding niet. -/
@[artikel "6:119a" 6]
def Handelspartijen.totSluiten (p : Handelspartijen) : List Balansdatum := p.balansdata.filter (·.op ≤ p.geslotenOp)

/-- Het laatste paar opeenvolgende balansdata waarop de schuldenaar beide keren niet voldeed aan twee van de drie vereisten van art. 2:397 lid 1. -/
@[artikel "6:119a" 6]
def laatstePaarGroot : List Balansdatum → Option (Balansdatum × Balansdatum)
  | a :: b :: rest => (laatstePaarGroot (b :: rest)).or (if !a.schuldenaar.hooguitMiddelgroot && !b.schuldenaar.hooguitMiddelgroot then some (a, b) else none)
  | _ => none

/-- Art. 6:119a lid 6: een grote rechtspersoon als schuldenaar tegenover een kleinere schuldeiser. De schuldenaar voldeed op twee opeenvolgende balansdata niet aan twee van de vereisten van art. 2:397, en daarna niet twee keer op rij weer wel; art. 2:398, over het eerste en tweede boekjaar en over
organisaties van openbaar belang, noemt lid 6 niet. De schuldeiser voldeed "gedurende die periode" wel. Leeskeuzes: het gaat om de stand bij het overeenkomen van de termijn (`totSluiten`), die periode is het laatste paar balansdata waarop de schuldenaar te groot was, en de eis geldt ook voor een schuldeiser die natuurlijk persoon is. -/
@[artikel "6:119a" 6]
def Handelspartijen.grootTegenKlein (p : Handelspartijen) : Bool :=
  !p.schuldenaar.natuurlijkPersoon && p.schuldeiser.handeltZakelijk && tweeJaarOpRij false (p.totSluiten.map (!·.schuldenaar.hooguitMiddelgroot)) &&
    (laatstePaarGroot p.totSluiten).any fun (a, b) => a.schuldeiser.hooguitMiddelgroot && b.schuldeiser.hooguitMiddelgroot

/-- Art. 6:119a lid 5 en 6: de langste betaaltermijn die partijen kunnen afspreken, in dagen. `none`: geen vast maximum, omdat zij uitdrukkelijk een langere termijn
kozen die niet kennelijk onbillijk is. Een grote rechtspersoon kan tegenover een kleinere schuldeiser nooit verder dan dertig dagen. -/
@[artikel "6:119a" 5, artikel "6:119a" 6]
def art6_119a_langsteTermijn (p : Handelspartijen) (langerUitdrukkelijkEnBillijk : Bool) : Option Nat :=
  if p.grootTegenKlein then some 30 else if langerUitdrukkelijkEnBillijk then none else some 60

/-- Cijfers voor de voorbeelden: onder en boven de grenzen van art. 2:397 lid 1. -/
def voorbeeldcijfersKlein : Jaarcijfers := ⟨1000000, 2000000, 10⟩
def voorbeeldcijfersGroot : Jaarcijfers := ⟨30000000, 60000000, 300⟩

/-- Twee partijen met hun cijfers op dezelfde balansdata; `true` is groot. Beide zijn rechtspersonen, tenzij anders gezegd. De balansdata zijn dag 0, 1, 2 enzovoort; de overeenkomst is van daarna, tenzij anders gezegd. -/
def Handelspartijen.voorbeeld (cijfers : List (Bool × Bool)) (schuldenaar schuldeiser : Partij := ⟨false, false⟩) (geslotenOp : Dag := cijfers.length) : Handelspartijen :=
  let c (groot : Bool) : Jaarcijfers := if groot then voorbeeldcijfersGroot else voorbeeldcijfersKlein
  { schuldenaar, schuldeiser, geslotenOp, balansdata := cijfers.zipIdx.map fun (x, dag) => ⟨dag, c x.1, c x.2⟩ }

/-- **Een grootbedrijf kan zijn kleine leverancier niet laten wachten, ook niet als die ermee instemt.** Andersom kan het wel, en tussen twee grote bedrijven ook. -/
theorem art6_119a_grootbedrijf (b : Bool) : art6_119a_langsteTermijn (.voorbeeld [(true, false), (true, false)]) b = some 30 ∧
    art6_119a_langsteTermijn (.voorbeeld [(false, true), (false, true)]) true = none ∧ art6_119a_langsteTermijn (.voorbeeld [(true, true), (true, true)]) false = some 60 := by cases b <;> decide

/-- **Twee balansdata zijn nodig, en beide partijen tellen over dezelfde periode.** Een nieuwe bv met één balansdatum boven de grenzen valt nog onder lid 5. Was de leverancier op een van de twee balansdata zelf groot, dan ook. Een klein jaar daarvoor of een enkel klein jaar daarna redt
de schuldenaar niet, twee kleine jaren op rij wel; groeit de leverancier pas in dat ene kleine jaar, dan verandert dat ook niets. -/
theorem art6_119a_lid6_balansdata : let geldt (l : List (Bool × Bool)) := (Handelspartijen.voorbeeld l).grootTegenKlein
    geldt [(true, false)] = false ∧ geldt [(false, false), (true, false)] = false ∧ geldt [(false, false), (true, true), (true, false)] = false ∧ geldt [(true, false), (true, true)] = false ∧
    geldt [(false, true), (true, false), (true, false)] = true ∧ geldt [(true, false), (true, false), (false, false)] = true ∧ geldt [(true, false), (true, false), (false, false), (false, false)] = false ∧
    geldt [(true, true), (true, false), (true, false)] = true ∧ geldt [(true, false), (true, false), (true, true)] = false ∧ geldt [(true, false), (true, false), (false, true)] = true := by decide

/-- **Wat twee kleine bedrijven geldig afspreken, blijft gelden als de schuldenaar later groot wordt.** Een beding dat na de tweede balansdatum als groot bedrijf wordt gemaakt, valt wel onder lid 6, ook op die dag zelf. Omgekeerd redt latere krimp een nietig beding niet. -/
theorem art6_119a_lid6_peilmoment : let groeit (gesloten : Dag) := art6_119a_langsteTermijn (.voorbeeld [(false, false), (true, false), (true, false)] (geslotenOp := gesloten)) true
    let krimpt (gesloten : Dag) := art6_119a_langsteTermijn (.voorbeeld [(true, false), (true, false), (false, false), (false, false)] (geslotenOp := gesloten)) true
    groeit 0 = none ∧ groeit 1 = none ∧ groeit 2 = some 30 ∧ krimpt 1 = some 30 ∧ krimpt 3 = none := by decide

/-- **Een eenmanszaak kan niet onder lid 6 vallen, hoe groot zij ook is**: de schuldenaar moet een rechtspersoon zijn. De schuldeiser mag wel een natuurlijk persoon zijn, als hij handelt in beroep of bedrijf. -/
theorem art6_119a_lid6_wie : let l := [(true, false), (true, false)]
    (Handelspartijen.voorbeeld l ⟨true, true⟩).grootTegenKlein = false ∧ (Handelspartijen.voorbeeld l ⟨false, false⟩ ⟨true, true⟩).grootTegenKlein = true ∧ (Handelspartijen.voorbeeld l ⟨false, false⟩ ⟨true, false⟩).grootTegenKlein = false := by decide

/-- Art. 6:119a lid 5 en 6 en 6:119b lid 5: de afgesproken uiterste dag, als die geldt. `begin_`: de dag vanaf welke partijen de termijn rekenen, zoals die van de factuur; `hoogstens`: de langste termijn die zij kunnen afspreken. Een te lang beding is volgens lid 6 nietig. Leeskeuze: ook
bij lid 5 en 6:119b lid 5, die geen gevolg noemen, telt een te lang beding niet. In beide gevallen is er geen uiterste dag en geldt lid 2. Andere lezing bij lid 5: de termijn wordt ingekort tot het maximum. -/
@[artikel "6:119a" 5, artikel "6:119a" 6, artikel "6:119b" 5]
def geldigeUiterstedag (begin_ : Dag) (termijn : Nat) (hoogstens : Option Nat) : Option Dag := if hoogstens.all (termijn ≤ ·) then some (begin_ + termijn) else none

/-- **Precies het maximum mag, een dag meer maakt het hele beding ongeldig.** Zonder maximum geldt elke afgesproken termijn. -/
theorem geldigeUiterstedag_grens (f n m : Nat) : geldigeUiterstedag f 30 (some 30) = some (f + 30) ∧ geldigeUiterstedag f (m + 1) (some m) = none ∧ geldigeUiterstedag f n none = some (f + n) := by
  simp [geldigeUiterstedag, Nat.not_succ_le_self]

/-- **Een particuliere klant betaalt nooit handelsrente**, een stichting wel. -/
theorem art6_119a_particulier (b d : Bool) (v : Partij) : art6_119a_handelsovereenkomst b d v ⟨true, false⟩ = false ∧
    art6_119a_handelsovereenkomst true true ⟨true, true⟩ ⟨false, false⟩ = true := by simp [art6_119a_handelsovereenkomst, Partij.handeltZakelijk]

/-- **Een vroege factuur vervroegt niets.** Is er geen dag afgesproken en komt de factuur voor de levering, dan telt de levering. -/
theorem art6_119a_vroegeFactuur (f p : Dag) (h : f ≤ p) : art6_119a_renteVanaf none (some f) p none = p + 31 ∧
    art6_119a_renteVanaf none none p none = p + 31 := by
  simp [art6_119a_renteVanaf, Nat.max_eq_right h]

/-- **Een bedongen keuring schuift de rente op, maar alleen met een factuur waarvan de ontvangst vaststaat.** Zonder die datum telt gewoon de levering. -/
theorem art6_119a_keuring (f p a : Dag) (h : f < a) : art6_119a_renteVanaf none (some f) p (some a) = a + 31 ∧
    art6_119a_renteVanaf none none p (some a) = p + 31 ∧ art6_119a_renteVanaf (some f) none p (some a) = f + 1 := by
  simp [art6_119a_renteVanaf, h]

end Wetgeving.BurgerlijkWetboek
