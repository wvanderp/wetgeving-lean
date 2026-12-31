import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen

/-!
# Wet algemene regels herindeling, art. 36, 39, 41, 44–46, 48–51, 57, 70, 71a en 74: wie treedt in de plaats?

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>

Als een gemeente wordt opgeheven, gaat bijna alles naar de gemeente die haar gebied krijgt. Zijn dat er meer, dan moet de herindelingsregeling er een
aanwijzen. Soms moet zij dat altijd.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

/-! ## Algemene rechtsopvolging -/

/-- Art. 44 lid 1, 46, 48 lid 2, 57 lid 1, 70 lid 1 en 71a: de opvolger van een opgeheven gemeente. `toegevoegdAan`: de gemeenten die een deel van haar
gebied krijgen. `none`: er is geen opvolger bepaald. -/
@[artikel "44" 1, artikel "46", artikel "48" 2, artikel "57" 1, artikel "70" 1, artikel "71a"]
def art44_lid1_opvolger {G : Type} (toegevoegdAan : List G) (aangewezen : Option G) : Option G :=
  match toegevoegdAan with
  | [g] => some g
  | [] | _ :: _ :: _ => aangewezen

/-- Art. 44 lid 2 en 70 lid 2: rechten, verplichtingen en archief die alleen over een stuk gebied gaan, volgen dat gebied. `gebied`: de gemeente die het
stuk krijgt, als het recht daarop betrekking heeft. -/
@[artikel "44" 1, artikel "44" 2, artikel "70" 2]
def art44_rechtNaar {G : Type} (toegevoegdAan : List G) (aangewezen gebied : Option G) : Option G :=
  match gebied with
  | some g => some g
  | none => art44_lid1_opvolger toegevoegdAan aangewezen

/-- **Een gemeente die over meer buren wordt verdeeld, heeft zonder aanwijzing geen opvolger**: haar leningen en contracten zouden van niemand zijn. Gaat zij
in haar geheel over, dan doet een aanwijzing er niet toe. -/
theorem art44_verdeeld {G : Type} (a b : G) (l : List G) (w : Option G) :
    art44_rechtNaar (a :: b :: l) none none = none ∧ art44_rechtNaar [a] w none = some a := ⟨rfl, rfl⟩

/-- Art. 44 lid 4: is een niet-ingeschreven overgang door herindeling tegen te werpen aan wie op het register afging? Art. 3:24 lid 1 BW geldt dan niet. -/
@[artikel "44" 4]
def art44_lid4_tegenwerpbaar (doorHerindeling : Bool) (f : BurgerlijkWetboek.VerzwegenFeit) (v : BurgerlijkWetboek.Registerverkrijger) : Bool :=
  doorHerindeling || BurgerlijkWetboek.art3_24_tegenwerpbaar f v

/-- **Wie van een opgeheven gemeente koopt, wordt niet door het register beschermd.** Bij elke andere verzwegen overgang wel. -/
theorem art44_lid4_registerHelptNiet :
    art44_lid4_tegenwerpbaar true .anderInschrijfbaar ⟨true, true, false⟩ = true ∧ art44_lid4_tegenwerpbaar false .anderInschrijfbaar ⟨true, true, false⟩ = false := by decide

/-! ## Wat de herindelingsregeling moet aanwijzen -/

/-- De bepalingen waarvoor een herindelingsregeling een gemeente aanwijst. -/
@[artikel "36" 1, artikel "36" 2, artikel "39" 2, artikel "41" 3, artikel "44" 1, artikel "45" 2, artikel "48" 2, artikel "70" 1, artikel "71a", artikel "74" 4]
inductive Aanwijzing where
  /-- Art. 36 lid 1 en 2: wier instructies en reglementen van orde voorlopig gelden. -/
  | instructiesEnReglementen
  /-- Art. 39 lid 2: wie oude belastingen heft. -/
  | belastingen
  /-- Art. 41 lid 3: wie de plaats inneemt in gemeenschappelijke regelingen. -/
  | gemeenschappelijkeRegelingen
  /-- Art. 44 lid 1. -/
  | rechtenEnVerplichtingen
  /-- Art. 45 lid 2: drinkwater, elektriciteit en gas. -/
  | nutsvoorzieningen
  /-- Art. 48 lid 2. -/
  | uitkeringen
  /-- Art. 70 lid 1. -/
  | archief
  /-- Art. 71a. -/
  | persoonsregister
  /-- Art. 74 lid 4: de uitkering van de Wet herverdeling wegenbeheer. -/
  | wegenuitkering
  deriving DecidableEq, Repr

/-- Alle aanwijzingen, in de volgorde van de wet. -/
def Aanwijzing.alle : List Aanwijzing :=
  [.instructiesEnReglementen, .belastingen, .gemeenschappelijkeRegelingen, .rechtenEnVerplichtingen, .nutsvoorzieningen, .uitkeringen, .archief,
    .persoonsregister, .wegenuitkering]

/-- Wat een herindeling doet met één gemeente die wordt opgeheven. -/
structure Opheffing where
  /-- Zij gaat op in een nieuwe gemeente. -/
  inNieuweGemeente : Bool
  /-- Hoeveel gemeenten een deel van haar gebied krijgen. -/
  ontvangers : Nat
  /-- Zij doet mee aan gemeenschappelijke regelingen die blijven bestaan (art. 41 lid 3). -/
  inBlijvendeRegelingen : Bool
  /-- Zij verstrekt de uitkering van art. 74 lid 4 aan andere onderhoudsplichtigen. -/
  verstrektWegenuitkering : Bool
  deriving DecidableEq, Repr

/-- Moet de herindelingsregeling voor deze bepaling een gemeente aanwijzen? -/
@[artikel "36" 1, artikel "36" 2, artikel "39" 2, artikel "41" 3, artikel "44" 1, artikel "45" 2, artikel "48" 2, artikel "70" 1, artikel "71a", artikel "74" 4]
def Opheffing.nodig (o : Opheffing) : Aanwijzing → Bool
  | .instructiesEnReglementen => o.inNieuweGemeente
  | .belastingen | .nutsvoorzieningen => true
  | .gemeenschappelijkeRegelingen => o.inBlijvendeRegelingen
  | .rechtenEnVerplichtingen | .uitkeringen | .archief | .persoonsregister => decide (1 < o.ontvangers)
  | .wegenuitkering => o.verstrektWegenuitkering

/-- **Voor oude belastingen en nutsvoorzieningen is altijd een aanwijzing nodig**, ook als er maar één gemeente is die alles overneemt. Voor rechten,
uitkeringen, archief en persoonsregister alleen bij een verdeling. -/
theorem Opheffing.altijdNodig (o : Opheffing) :
    o.nodig .belastingen = true ∧ o.nodig .nutsvoorzieningen = true ∧
      (o.nodig .rechtenEnVerplichtingen = true ↔ 1 < o.ontvangers) := by simp [nodig]

/-- De aanwijzing die `nodig` voor art. 44 eist, is precies die waarzonder er geen opvolger is. -/
theorem Opheffing.opvolgerZonderAanwijzing {G : Type} (o : Opheffing) (l : List G) (hl : l.length = o.ontvangers) (h0 : l ≠ []) :
    art44_lid1_opvolger l none = none ↔ o.nodig .rechtenEnVerplichtingen = true := by
  match l, hl, h0 with
  | [g], hl, _ => simp [art44_lid1_opvolger, nodig, ← hl]
  | _ :: _ :: _, hl, _ => simp [art44_lid1_opvolger, nodig, ← hl]

/-! ## Verrekening (art. 50 en 51) -/

/-- Wie het bedrag van een verrekening vaststelt. -/
@[artikel "50" 1, artikel "51" 1]
inductive Verrekenaar where
  | gedeputeerdeStaten | collegesGezamenlijk | koninklijkBesluit
  deriving DecidableEq, Repr

/-- Art. 51 lid 1: tussen provincies. -/
@[artikel "51" 1]
def art51_verrekenaar (overeenstemming : Bool) : Verrekenaar := if overeenstemming then .collegesGezamenlijk else .koninklijkBesluit

/-- Art. 50 lid 1: tussen gemeenten. -/
@[artikel "50" 1]
def art50_verrekenaar (metProvinciegrens overeenstemming : Bool) : Verrekenaar :=
  if !metProvinciegrens then .gedeputeerdeStaten else if overeenstemming then .collegesGezamenlijk else .koninklijkBesluit

/-- **De Kroon beslist alleen als twee provincies er samen niet uitkomen**, of het nu om geld van gemeenten of van de provincies zelf gaat. -/
theorem art50_51_kroon (p o : Bool) :
    (art50_verrekenaar p o = .koninklijkBesluit ↔ p = true ∧ o = false) ∧ art50_verrekenaar true o = art51_verrekenaar o := by
  cases p <;> cases o <;> decide

end Wetgeving.WetAlgemeneRegelsHerindeling
