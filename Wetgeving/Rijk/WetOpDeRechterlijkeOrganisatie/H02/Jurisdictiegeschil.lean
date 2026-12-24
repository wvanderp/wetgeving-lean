import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen

/-!
# Wet op de rechterlijke organisatie, art. 61 en 77: wie beslist als gerechten het oneens zijn over hun bevoegdheid

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open Wetgeving.WetOpDeRechterlijkeIndeling (Rechtbank Gerechtshof)

/-- Een jurisdictiegeschil (art. 77 lid 1). -/
@[artikel "61", artikel "77" 1]
inductive Geschil where
  /-- Onder a. `awb8_9`: het geschil van art. 8:9 Algemene wet bestuursrecht, over de vraag welke rechtbank volgens art. 8:7 bevoegd is; met de
  grondslag van het besluit. -/
  | rechtbanken (a b : Rechtbank) (awb8_9 : Option Awb.Besluitgrondslag)
  /-- Onder b. -/
  | gerechtshoven
  /-- Onder c. -/
  | hofEnRechtbank
  /-- Onder d: een gerecht van de rechterlijke macht en een ander gerecht. -/
  | metAnderGerecht
  /-- Onder e. `andereBestuursrechter`: een andere bestuursrechter is bevoegd te beslissen. -/
  | bestuursrechters (andereBestuursrechter : Bool)

/-- Art. 61: het gerechtshof, als beide rechtbanken in zijn ressort liggen en het geen geschil van art. 8:9 Awb is. -/
@[artikel "61"]
def Geschil.hof : Geschil → Option Gerechtshof
  | .rechtbanken a b none => if a.ressort = b.ressort then some a.ressort else none
  | _ => none

/-- Art. 77 lid 1, naar de letter: de Hoge Raad, bij rechtbanken "tenzij artikel 61 van toepassing is". -/
@[artikel "77" 1]
def Geschil.hogeRaadNaarDeLetter (g : Geschil) : Bool :=
  match g with
  | .rechtbanken _ _ _ => g.hof.isNone
  | .bestuursrechters anders => !anders
  | _ => true

/-- De bestuursrechter die art. 8:9 Awb aanwijst. -/
@[artikel "61"]
def Geschil.bestuursrechter : Geschil → Option Awb.Bestuursrechter
  | .rechtbanken _ _ (some g) => Awb.art8_9_beslist g
  | _ => none

/-- **Bij rechtbanken die over een bestuurszaak twisten, wijst de tekst twee rechters aan.** Art. 61 zondert art. 8:9 Awb uit, maar daardoor is art. 61
"niet van toepassing" en geeft art. 77 lid 1 onder a de zaak alsnog aan de Hoge Raad, naast de hogerberoepsrechter van art. 8:9. Dezelfde uitzondering
ontbreekt onder a en staat alleen onder e. -/
theorem geschil_dubbel (a b : Rechtbank) (g : Awb.Besluitgrondslag) (h : (Awb.art8_9_beslist g).isSome = true) :
    (Geschil.rechtbanken a b (some g)).hogeRaadNaarDeLetter = true ∧ (Geschil.rechtbanken a b (some g)).bestuursrechter.isSome = true :=
  ⟨rfl, h⟩

/-- Wie een jurisdictiegeschil beslist. -/
@[artikel "61", artikel "77" 1]
inductive Geschilrechter where
  | gerechtshof (h : Gerechtshof)
  | hogeRaad
  | bestuursrechter (r : Awb.Bestuursrechter)
  /-- Een andere bestuursrechter, volgens een andere wet. -/
  | anders
  deriving DecidableEq, Repr

/-- **Wie beslist?** Interpretatiekeuze: art. 8:9 Awb gaat als bijzondere regel voor. De andere lezing volgt de letter van art. 77 en laat ook de Hoge
Raad toe. Wijst art. 8:9 niemand aan (belastingzaken, met het hof als hogerberoepsrechter), dan is het de Hoge Raad. -/
@[artikel "61", artikel "77" 1]
def Geschil.beslisser (g : Geschil) : Geschilrechter :=
  match g.hof, g.bestuursrechter with
  | some h, _ => .gerechtshof h
  | none, some r => .bestuursrechter r
  | none, none => if g.hogeRaadNaarDeLetter then .hogeRaad else .anders

/-- Rotterdam en Den Haag liggen in één ressort, dus beslist het hof Den Haag; Rotterdam en Amsterdam niet, dus de Hoge Raad. -/
example : (Geschil.rechtbanken .rotterdam .denHaag none).beslisser = .gerechtshof .denHaag ∧
    (Geschil.rechtbanken .rotterdam .amsterdam none).beslisser = .hogeRaad := by decide

/-- Art. 77 lid 2: is de Hoge Raad zelf partij in het geschil, dan zitten er zoveel mogelijk raadsheren die de zaak nog niet kennen. -/
@[artikel "77" 2]
def art77_lid2_voorkeur {R : Type} (beschikbaar : List R) (kentZaak : R → Bool) (nodig : Nat) : List R :=
  ((beschikbaar.filter (!kentZaak ·)) ++ beschikbaar.filter kentZaak).take nodig

/-- Zijn er genoeg raadsheren die de zaak niet kennen, dan zit er geen bij die haar wel kent. -/
theorem art77_lid2_genoeg {R : Type} (l : List R) (k : R → Bool) (n : Nat) (h : n ≤ (l.filter (!k ·)).length) :
    ∀ r ∈ art77_lid2_voorkeur l k n, k r = false := by
  intro r hr
  rw [art77_lid2_voorkeur, List.take_append_of_le_length h] at hr
  have := (List.mem_filter.mp (List.mem_of_mem_take hr)).2
  simpa using this

end Wetgeving.WetOpDeRechterlijkeOrganisatie
