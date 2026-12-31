import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig
import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 4: erfgenaam, erfstelling, legaat en last (art. 4:10, 4:115, 4:117 en 4:130)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie er zonder testament erft (art. 4:10) -/

/-- De band met de overledene. -/
@[artikel "4:10" 1]
inductive Erfband where
  | echtgenoot | kind | ouder | broerOfZus | grootouder | overgrootouder
  deriving DecidableEq, Repr

/-- Waarom iemand die zou erven, wegvalt (art. 4:12 lid 1). -/
@[artikel "4:12" 1]
inductive Wegvalgrond where
  | bestaatNietMeer
  | onwaardig
  | onterfd
  | verworpen
  | erfrechtVervallen
  deriving DecidableEq, Repr

/-- Iemand die misschien erft. Een geregistreerde partner is hier echtgenoot (art. 4:8 lid 1). -/
@[artikel "4:10"]
structure Erfkandidaat where
  band : Erfband
  /-- Waarom hij zelf niet erft; `none` als hij erft. Ook wie leeft maar verwerpt, valt weg. -/
  weg : Option Wegvalgrond := none
  /-- Lid 1 onder a: de echtgenoot is van tafel en bed gescheiden. -/
  gescheidenTafelEnBed : Bool := false
  /-- Lid 3: hij stond in familierechtelijke betrekking tot de overledene; een stiefkind niet. -/
  familierechtelijk : Bool := true
  /-- Hoeveel geboorten zijn naaste afstammeling die zelf kan erven van hem af staat: 1 voor een kind, 2 voor een kleinkind. `none`: die is er niet. -/
  afstammeling : Option Nat := none
  deriving DecidableEq, Repr

/-- De graad van bloedverwantschap met de overledene (art. 1:3 lid 1); de echtgenoot heeft er geen. -/
@[artikel "4:12" 3]
def Erfband.graad : Erfband → Nat
  | .echtgenoot => 0
  | .kind | .ouder => 1
  | .broerOfZus | .grootouder => 2
  | .overgrootouder => 3

/-- Art. 4:10 lid 1: de vier groepen, "achtereenvolgens" geroepen. -/
@[artikel "4:10" 1]
def Erfband.groep : Erfband → Nat
  | .echtgenoot | .kind => 0
  | .ouder | .broerOfZus => 1
  | .grootouder => 2
  | .overgrootouder => 3

/-- Art. 4:10 lid 2: van wie de afstammelingen bij plaatsvervulling erven. De ouder en de echtgenoot staan er niet bij. -/
@[artikel "4:10" 2]
def Erfband.plaatsvervulling : Erfband → Bool
  | .echtgenoot | .ouder => false
  | _ => true

/-- Kan deze kandidaat, of zijn staak, erven als zijn groep aan de beurt is? Plaatsvervulling werkt niet verder dan de zesde graad (art. 4:12 lid 3). -/
@[artikel "4:10" 1, artikel "4:10" 2, artikel "4:10" 3, artikel "4:12" 1, artikel "4:12" 3]
def Erfkandidaat.komtInAanmerking (k : Erfkandidaat) : Bool :=
  (k.weg.isNone || (k.band.plaatsvervulling && k.afstammeling.any fun n => decide (k.band.graad + n ≤ 6))) &&
    (if k.band == .echtgenoot then !k.gescheidenTafelEnBed else k.familierechtelijk)

/-- Art. 4:10: de erfgenamen zonder testament: iedereen uit de eerste groep waarin iemand in aanmerking komt. -/
@[artikel "4:10"]
def art4_10_erfgenamen (ks : List Erfkandidaat) : List Erfkandidaat :=
  let mogelijk := ks.filter (·.komtInAanmerking)
  mogelijk.filter fun k => mogelijk.all fun l => decide (k.band.groep ≤ l.band.groep)

/-- **Is er een kind, dan erven ouders, broers en zussen niets**, hoeveel familie er verder ook is. -/
theorem art4_10_kindGaatVoor (ks : List Erfkandidaat) (kind k : Erfkandidaat) (hk : kind ∈ ks) (hb : kind.band = .kind) (ha : kind.komtInAanmerking = true)
    (h : k ∈ art4_10_erfgenamen ks) : k.band = .echtgenoot ∨ k.band = .kind := by
  simp only [art4_10_erfgenamen, List.mem_filter, List.all_eq_true, decide_eq_true_eq] at h
  have := h.2 kind ⟨hk, ha⟩
  rw [hb] at this
  cases hc : k.band <;> simp_all [Erfband.groep]

/-- **Een stiefkind erft niet vanzelf**, en een overleden ouder geeft zijn plaats niet door; een overleden broer wel. -/
theorem art4_10_stiefkind : let broer : Erfkandidaat := { band := .broerOfZus, weg := some .bestaatNietMeer, afstammeling := some 1 }
    art4_10_erfgenamen [{ band := .kind, familierechtelijk := false }, { band := .ouder, weg := some .bestaatNietMeer, afstammeling := some 1 }, broer] = [broer] := by decide

/-- **Verwerpt het enige kind en heeft het zelf geen kinderen, dan erven de ouders**, al leeft het kind nog. Dat geldt bij elke grond van art. 4:12 lid 1. -/
theorem art4_10_verwerpt (g : Wegvalgrond) : art4_10_erfgenamen [{ band := .kind, weg := some g }, { band := .ouder }] = [{ band := .ouder }] := by cases g <;> decide

/-- **Een staak die alleen nog iemand in de zevende graad heeft, houdt niemand tegen**: de overgrootouder erft. In de zesde graad gaat de staak van de grootouder voor. -/
theorem art4_10_zevendeGraad : let staak (n : Nat) : Erfkandidaat := { band := .grootouder, weg := some .bestaatNietMeer, afstammeling := some n }
    art4_10_erfgenamen [staak 5, { band := .overgrootouder }] = [{ band := .overgrootouder }] ∧ art4_10_erfgenamen [staak 4, { band := .overgrootouder }] = [staak 4] := by decide

/-- Wie van tafel en bed gescheiden is, erft niet; zonder kinderen erven de ouders dan alles. -/
theorem art4_10_tafelEnBed : art4_10_erfgenamen [{ band := .echtgenoot, gescheidenTafelEnBed := true }, { band := .ouder }] = [{ band := .ouder }] ∧
    art4_10_erfgenamen [{ band := .echtgenoot }, { band := .ouder }] = [{ band := .echtgenoot }] := by decide

/-! ## Wat er in een testament kan staan (art. 4:115, 4:117 en 4:130) -/

/-- Wat een uiterste wilsbeschikking doet. -/
@[artikel "4:115", artikel "4:117" 1, artikel "4:130" 1]
inductive Making where
  /-- Zij laat iemand de hele nalatenschap of een aandeel daarin na. -/
  | nalatenschapOfAandeel
  /-- Zij geeft iemand een vorderingsrecht, bijvoorbeeld op een bedrag of een schilderij. -/
  | vorderingsrecht
  /-- Zij legt een plicht op waar niemand een vordering tegenover krijgt, bijvoorbeeld het graf verzorgen. -/
  | verplichting
  /-- Iets anders, zoals een onterving of de benoeming van een executeur. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 4:115: een erfstelling geeft "zijn gehele nalatenschap of een aandeel daarin". -/
@[artikel "4:115"]
def art4_115_erfstelling (m : Making) : Bool := m == .nalatenschapOfAandeel

/-- Art. 4:117 lid 1: een legaat geeft "een vorderingsrecht". -/
@[artikel "4:117" 1]
def art4_117_legaat (m : Making) : Bool := m == .vorderingsrecht

/-- Op wie een testamentaire last kan rusten (art. 4:130 lid 1 en 2). -/
@[artikel "4:130" 1, artikel "4:130" 2]
inductive Belaste where
  | erfgenaam | legataris | executeur | ander
  deriving DecidableEq, Repr

/-- Art. 4:130 lid 1 en 2: een testamentaire last legt een erfgenaam, legataris of executeur "een verplichting" op "die niet bestaat in de uitvoering
van een legaat". -/
@[artikel "4:130" 1, artikel "4:130" 2]
def art4_130_last (m : Making) (b : Belaste) : Bool := m == .verplichting && b != .ander

/-- **"Mijn neef krijgt mijn piano" is een legaat, "mijn neef krijgt de helft" maakt hem erfgenaam, en "verzorg de kat" is een last.** Een beschikking is
nooit twee van de drie tegelijk; een onterving is er geen van. -/
theorem testament_eenSoort (m : Making) (b : Belaste) : (art4_115_erfstelling m && art4_117_legaat m) = false ∧
    (art4_115_erfstelling m && art4_130_last m b) = false ∧ (art4_117_legaat m && art4_130_last m b) = false ∧
    (art4_115_erfstelling .anders || art4_117_legaat .anders || art4_130_last .anders b) = false := by
  cases m <;> cases b <;> decide

/-- Een last op iemand die niets met de nalatenschap te maken heeft, kan niet. -/
theorem art4_130_buitenstaander (m : Making) : art4_130_last m .ander = false := by cases m <;> rfl

/-- Ten laste van wie een legaat komt (art. 4:117 lid 2). -/
@[artikel "4:117" 2]
inductive Legaatbelasten where
  /-- Het testament wijst niemand aan. -/
  | gezamenlijkeErfgenamen
  /-- Bepaalde erfgenamen, genummerd vanaf nul. -/
  | erfgenamen (nummers : List Nat)
  /-- Een of meer legatarissen: een sublegaat. De erfgenamen zijn het dan niet verschuldigd. -/
  | legatarissen
  deriving DecidableEq, Repr

/-- Art. 4:117 lid 2: is de erfgenaam met dit nummer met het legaat belast? -/
@[artikel "4:117" 2]
def Legaatbelasten.erfgenaamBelast (b : Legaatbelasten) (nummer : Nat) : Bool := match b with
  | .gezamenlijkeErfgenamen => true
  | .erfgenamen ns => ns.contains nummer
  | .legatarissen => false

/-- Art. 4:117 lid 2 en 3: tot welk bedrag elke erfgenaam verbonden is, met `delen` als erfdelen. Is de prestatie deelbaar, dan naar erfdeel, of naar de verhouding die de erflater bepaalde
(`afwijkend`). Een ondeelbare prestatie, zoals één schilderij, valt buiten lid 3: ieder is voor het geheel verbonden (art. 6:6 lid 2). -/
@[artikel "4:117" 2, artikel "4:117" 3]
def art4_117_lid3_bijdragen (legaat : Nat) (deelbaar : Bool) (delen : List Nat) (belast : Legaatbelasten) (afwijkend : Option (List Nat)) : List Nat :=
  if deelbaar then evenredig legaat ((afwijkend.getD delen).zipIdx.map fun (d, i) => if belast.erfgenaamBelast i then d else 0)
  else delen.zipIdx.map fun (_, i) => if belast.erfgenaamBelast i then legaat else 0

/-- **Een geldlegaat komt van iedereen naar erfdeel, tenzij het testament iemand aanwijst of een andere verdeling geeft**, en samen betalen zij nooit te veel. Een sublegaat kost de erfgenamen niets,
en een schilderij moet ieder in zijn geheel leveren. -/
theorem art4_117_lid3_verdeling (l : Nat) (ds : List Nat) (b : Legaatbelasten) (a : Option (List Nat)) : (art4_117_lid3_bijdragen l true ds b a).sum ≤ l ∧
    art4_117_lid3_bijdragen 900 true [2, 1] .gezamenlijkeErfgenamen none = [600, 300] ∧ art4_117_lid3_bijdragen 900 true [2, 1] (.erfgenamen [1]) none = [0, 900] ∧
    art4_117_lid3_bijdragen 900 true [1, 1] .gezamenlijkeErfgenamen (some [8, 1]) = [800, 100] ∧ art4_117_lid3_bijdragen 900 true [2, 1] .legatarissen none = [0, 0] ∧
    art4_117_lid3_bijdragen 900 false [2, 1] .gezamenlijkeErfgenamen none = [900, 900] :=
  ⟨by simp only [art4_117_lid3_bijdragen]; exact evenredig_nietMeer _ _, by decide, by decide, by decide, by decide, by decide⟩

/-- Art. 4:130 lid 1 en 2: rust de last (ook) op de gezamenlijke erfgenamen? Bij een executeur rust zij "mede" op hen, tenzij uit haar aard of het testament iets anders volgt. Bij een erfgenaam of legataris:
alleen als het testament niemand bij name belast (`bepaaldePersoon`). -/
@[artikel "4:130" 1, artikel "4:130" 2]
def art4_130_opErfgenamen (b : Belaste) (bepaaldePersoon aardOfWilAnders : Bool) : Bool := match b with
  | .executeur => !aardOfWilAnders
  | .erfgenaam => !bepaaldePersoon
  | .legataris | .ander => false

/-- **Doet de executeur niet wat hem is opgedragen, dan zijn de erfgenamen aan zet**, tenzij het testament of de aard van de last anders meebrengt. Een last op een legataris raakt hen niet. -/
theorem art4_130_executeur (p a : Bool) : art4_130_opErfgenamen .executeur p false = true ∧ art4_130_opErfgenamen .executeur p true = false ∧ art4_130_opErfgenamen .legataris p a = false ∧
    art4_130_opErfgenamen .erfgenaam false a = true ∧ art4_130_opErfgenamen .erfgenaam true a = false := by cases p <;> cases a <;> decide

/-- **Ouders en broers gaan voor grootouders, en die voor overgrootouders.** -/
theorem art4_10_volgorde : art4_10_erfgenamen [{ band := .overgrootouder }, { band := .grootouder }, { band := .ouder }, { band := .broerOfZus }] = [{ band := .ouder }, { band := .broerOfZus }] ∧
    art4_10_erfgenamen [{ band := .overgrootouder }, { band := .grootouder }] = [{ band := .grootouder }] := by decide

/-- De graden van art. 1:3 lid 1: een kind en een ouder staan in de eerste graad, een broer in de tweede. Met vier generaties onder die broer is de zesde graad bereikt, de laatste die erft. -/
theorem art4_12_graden : [Erfband.kind, .ouder, .broerOfZus, .grootouder, .overgrootouder].map Erfband.graad = [1, 1, 2, 2, 3] ∧ Erfband.broerOfZus.graad + 4 = 6 := by decide

/-- Is een legaat ondeelbaar, dan is wie er niet mee is belast, niets verschuldigd. -/
theorem art4_117_ondeelbaar : art4_117_lid3_bijdragen 900 false [2, 1] (.erfgenamen [1]) none = [0, 900] := by decide

end Wetgeving.BurgerlijkWetboek
