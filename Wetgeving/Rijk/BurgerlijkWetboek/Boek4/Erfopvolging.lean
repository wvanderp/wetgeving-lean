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

/-- Iemand die misschien erft. Een geregistreerde partner is hier echtgenoot (art. 4:8 lid 1). -/
@[artikel "4:10"]
structure Erfkandidaat where
  band : Erfband
  leeft : Bool := true
  /-- Lid 1 onder a: de echtgenoot is van tafel en bed gescheiden. -/
  gescheidenTafelEnBed : Bool := false
  /-- Lid 3: hij stond in familierechtelijke betrekking tot de overledene; een stiefkind niet. -/
  familierechtelijk : Bool := true
  /-- Hij is er niet meer, maar heeft afstammelingen. -/
  afstammelingen : Bool := false
  deriving DecidableEq, Repr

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

/-- Kan deze kandidaat, of zijn staak, erven als zijn groep aan de beurt is? -/
@[artikel "4:10" 1, artikel "4:10" 2, artikel "4:10" 3]
def Erfkandidaat.komtInAanmerking (k : Erfkandidaat) : Bool :=
  (k.leeft || (k.band.plaatsvervulling && k.afstammelingen)) && (if k.band == .echtgenoot then !k.gescheidenTafelEnBed else k.familierechtelijk)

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
theorem art4_10_stiefkind : let broer : Erfkandidaat := { band := .broerOfZus, leeft := false, afstammelingen := true }
    art4_10_erfgenamen [{ band := .kind, familierechtelijk := false }, { band := .ouder, leeft := false, afstammelingen := true }, broer] = [broer] := by decide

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
altijd maar een van de drie. -/
theorem testament_eenSoort (m : Making) (b : Belaste) : (art4_115_erfstelling m && art4_117_legaat m) = false ∧
    (art4_115_erfstelling m && art4_130_last m b) = false ∧ (art4_117_legaat m && art4_130_last m b) = false := by
  cases m <;> cases b <;> decide

/-- Een last op iemand die niets met de nalatenschap te maken heeft, kan niet. -/
theorem art4_130_buitenstaander (m : Making) : art4_130_last m .ander = false := by cases m <;> rfl

/-- Art. 4:117 lid 2 en 3: wat elke erfgenaam van een deelbaar legaat betaalt: naar zijn erfdeel. Alleen erfgenamen op wie het legaat rust, doen mee; wijst
het testament niemand aan, dan zijn dat allen. Met `delen` als erfdelen en `belast` als aangewezen erfgenamen (nummers vanaf nul). -/
@[artikel "4:117" 2, artikel "4:117" 3]
def art4_117_lid3_bijdragen (legaat : Nat) (delen : List Nat) (belast : Option (List Nat)) : List Nat :=
  evenredig legaat (delen.zipIdx.map fun (d, i) => if belast.all (·.contains i) then d else 0)

/-- **Een legaat komt van iedereen naar erfdeel, tenzij het testament iemand aanwijst**, en samen betalen zij nooit te veel. -/
theorem art4_117_lid3_verdeling (l : Nat) (ds : List Nat) (b : Option (List Nat)) : (art4_117_lid3_bijdragen l ds b).sum ≤ l ∧
    art4_117_lid3_bijdragen 900 [2, 1] none = [600, 300] ∧ art4_117_lid3_bijdragen 900 [2, 1] (some [1]) = [0, 900] :=
  ⟨evenredig_nietMeer _ _, by decide, by decide⟩

/-- **Ouders en broers gaan voor grootouders, en die voor overgrootouders.** -/
theorem art4_10_volgorde : art4_10_erfgenamen [{ band := .overgrootouder }, { band := .grootouder }, { band := .ouder }, { band := .broerOfZus }] = [{ band := .ouder }, { band := .broerOfZus }] ∧
    art4_10_erfgenamen [{ band := .overgrootouder }, { band := .grootouder }] = [{ band := .grootouder }] := by decide

end Wetgeving.BurgerlijkWetboek
