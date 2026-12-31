import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 1, titel 1: algemene bepalingen en verwantschap (art. 1:1–1:3)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Verwantschap` legt vast hoe twee mensen familie zijn: zoveel geboorten omhoog naar de gemeenschappelijke voorouder en zoveel
omlaag. Lijn en graad volgen daaruit. `Stamboom.verwantschap` zoekt dat zelf op in een lijst van ouderbanden. Andere regelingen
die "bloed- of aanverwant tot en met de derde graad" zeggen, kunnen hiermee rekenen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vrijheid en het ongeboren kind (art. 1:1 en 1:2) -/

/-- Art. 1:1 lid 1: "Allen die zich in Nederland bevinden, zijn vrij en bevoegd tot het genot van de burgerlijke rechten." Over wie elders is, zegt
het lid niets; dan bepaalt ander recht het (`volgensAnderRecht`). -/
@[artikel "1:1" 1]
def art1_1_lid1_vrijEnBevoegd (inNederland volgensAnderRecht : Bool) : Bool := inNederland || volgensAnderRecht

/-- **Wie voet op Nederlandse bodem zet, is vrij, ook als ander recht hem dat ontzegt.** Wie elders is, ontzegt het lid niets. -/
theorem art1_1_lid1_elders (ander : Bool) :
    art1_1_lid1_vrijEnBevoegd true ander = true ∧ art1_1_lid1_vrijEnBevoegd false ander = ander := by
  simp [art1_1_lid1_vrijEnBevoegd]

/-- Een last ten behoeve van een ander. -/
@[artikel "1:1" 2]
inductive Dienstbaarheid where
  /-- Op een persoon, onder welke benaming ook. -/
  | persoonlijk (benaming : String)
  /-- Op een onroerende zaak (art. 5:70). -/
  | erfdienstbaarheid
  deriving DecidableEq, Repr

/-- Art. 1:1 lid 2: persoonlijke dienstbaarheden "worden niet geduld". -/
@[artikel "1:1" 2]
def Dienstbaarheid.geduld : Dienstbaarheid → Bool
  | .persoonlijk _ => false
  | .erfdienstbaarheid => true

/-- **Slavernij blijft verboden, hoe men haar ook noemt.** Alleen een erf kan dienstbaar zijn, een mens niet. -/
theorem art1_1_lid2_benaming (d : Dienstbaarheid) : d.geduld = true ↔ d = .erfdienstbaarheid := by
  cases d <;> simp [Dienstbaarheid.geduld]

/-- Hoe het met een ongeboren kind is gegaan. -/
@[artikel "1:2"]
inductive Vrucht where
  | nogOngeboren
  | levendGeboren
  | doodGeboren
  deriving DecidableEq, Repr

/-- Art. 1:2: geldt het kind op een moment vóór de geboorte als geboren? Alleen als zijn belang dat vordert, en met terugwerkende kracht
niet als het dood ter wereld komt. -/
@[artikel "1:2"]
def art1_2_alsGeboren (v : Vrucht) (belangVordert : Bool) : Bool := belangVordert && v != .doodGeboren

/-! ## Lijn en graad (art. 1:3) -/

/-- De weg van de een naar de ander over de naaste gemeenschappelijke voorouder. -/
@[artikel "1:3" 1]
structure Verwantschap where
  /-- Geboorten van de een omhoog tot de gemeenschappelijke voorouder; 0 als hij die voorouder zelf is. -/
  omhoog : Nat
  /-- Geboorten van die voorouder omlaag tot de ander. -/
  omlaag : Nat
  deriving DecidableEq, Repr

/-- Art. 1:3 lid 1: de graad is "het getal der geboorten, die de bloedverwantschap hebben veroorzaakt". -/
@[artikel "1:3" 1]
def Verwantschap.graad (v : Verwantschap) : Nat := v.omhoog + v.omlaag

/-- Rechte lijn (opgaand of nederdalend): de een stamt van de ander af. -/
def Verwantschap.rechteLijn (v : Verwantschap) : Bool := (v.omhoog == 0) != (v.omlaag == 0)

/-- Zijlijn: samen een voorouder, maar geen van beiden stamt van de ander af. -/
def Verwantschap.zijlijn (v : Verwantschap) : Bool := v.omhoog != 0 && v.omlaag != 0

/-- Broer of zus, ook een halfbroer of halfzus. -/
def Verwantschap.broerOfZus (v : Verwantschap) : Bool := v == ⟨1, 1⟩

/-- Dezelfde verwantschap vanaf de ander gezien. -/
def Verwantschap.andersom (v : Verwantschap) : Verwantschap := ⟨v.omlaag, v.omhoog⟩

/-- Bloed- of aanverwant tot en met graad `n`, zoals veel wetten vragen. -/
def Verwantschap.totEnMet (v : Verwantschap) (n : Nat) : Bool := decide (1 ≤ v.graad) && decide (v.graad ≤ n)

theorem Verwantschap.graad_andersom (v : Verwantschap) : v.andersom.graad = v.graad := by
  simp [andersom, graad, Nat.add_comm]

/-- **De zijlijn begint bij de tweede graad**: verwanten in de eerste graad zijn altijd ouder en kind. -/
theorem Verwantschap.zijlijn_vanafTwee (v : Verwantschap) (h : v.zijlijn = true) : 2 ≤ v.graad := by
  simp [zijlijn] at h; simp [graad]; omega

/-- Broers en zussen zijn de enige verwanten in de tweede graad van de zijlijn. -/
theorem Verwantschap.zijlijn_twee (v : Verwantschap) (h : v.zijlijn = true) : v.graad = 2 ↔ v.broerOfZus = true := by
  obtain ⟨a, b⟩ := v
  simp [zijlijn] at h
  simp [graad, broerOfZus]; omega

/-- Rechte lijn en zijlijn sluiten elkaar uit; samen dekken zij iedere verwant. -/
theorem Verwantschap.lijnen (v : Verwantschap) (h : 1 ≤ v.graad) : v.rechteLijn = !v.zijlijn := by
  obtain ⟨a, b⟩ := v
  simp [graad] at h
  cases a <;> cases b <;> simp_all [rechteLijn, zijlijn]

/-- Waardoor iemand ouder is. Art. 1:3 lid 1, tweede zin: erkenning, gerechtelijke vaststelling en adoptie tellen als een geboorte. -/
@[artikel "1:3" 1]
inductive Ouderschapsgrond where
  | geboorte
  | erkenning
  | gerechtelijkeVaststelling
  | adoptie
  /-- Alleen van nature, zonder familierechtelijke betrekking: geen verwantschap naar art. 1:3, wel van belang voor art. 1:41. -/
  | alleenBiologisch
  deriving DecidableEq, Repr

/-- Art. 1:3 lid 1: telt deze band als een geboorte? -/
@[artikel "1:3" 1]
def Ouderschapsgrond.teltAlsGeboorte : Ouderschapsgrond → Bool
  | .alleenBiologisch => false
  | _ => true

/-- Een ouderband; personen zijn genummerd. -/
structure Ouderband where
  ouder : Nat
  kind : Nat
  grond : Ouderschapsgrond := .geboorte
  deriving DecidableEq, Repr

abbrev Stamboom := List Ouderband

/-- Alleen de banden die voor art. 1:3 tellen. -/
def Stamboom.familierechtelijk (s : Stamboom) : Stamboom := s.filter (·.grond.teltAlsGeboorte)

/-- De voorouders van `p` met hun afstand, `p` zelf inbegrepen, tot `diepte` generaties terug. -/
def Stamboom.voorouders (s : Stamboom) : (diepte : Nat) → Nat → List (Nat × Nat)
  | 0, p => [(p, 0)]
  | n + 1, p => (p, 0) :: (s.filter (·.kind == p)).flatMap fun b => (s.voorouders n b.ouder).map fun (v, k) => (v, k + 1)

/-- De naaste van een rij verwantschappen. -/
def naaste : List Verwantschap → Option Verwantschap
  | [] => none
  | v :: vs => match naaste vs with
    | some w => some (if w.graad < v.graad then w else v)
    | none => some v

/-- De kortste weg tussen `a` en `b` over een gemeenschappelijke voorouder, langs alle banden in de lijst, ook die alleen van nature. Er is geen
grens aan het aantal generaties: niemand stamt van zichzelf af, dus een weg omhoog telt hoogstens zoveel stappen als er banden zijn. Zo vraagt art. 1:41 het: "hetzij van nature hetzij familierechtelijk". -/
def Stamboom.kortste (s : Stamboom) (a b : Nat) : Option Verwantschap :=
  naaste ((s.voorouders s.length a).flatMap fun (v, i) => ((s.voorouders s.length b).filter (·.1 == v)).map fun (_, j) => ⟨i, j⟩)

/-- De bloedverwantschap tussen `a` en `b` naar art. 1:3: alleen langs banden die als een geboorte tellen. -/
@[artikel "1:3" 1]
def Stamboom.verwantschap (s : Stamboom) (a b : Nat) : Option Verwantschap := s.familierechtelijk.kortste a b

/-- De naaste is echt de naaste. -/
theorem naaste_kleinste (vs : List Verwantschap) (w : Verwantschap) (h : naaste vs = some w) : ∀ v ∈ vs, w.graad ≤ v.graad := by
  induction vs generalizing w with
  | nil => simp
  | cons x xs ih =>
    intro v hv
    simp only [naaste] at h
    cases hn : naaste xs with
    | none =>
      cases xs with
      | nil => simp_all
      | cons y ys => simp only [naaste] at hn; split at hn <;> cases hn
    | some u =>
      rw [hn] at h
      have hu := ih u hn
      simp only [Option.some.injEq] at h
      rcases List.mem_cons.1 hv with rfl | hv
      · split at h <;> subst h <;> omega
      · have := hu v hv
        split at h <;> subst h <;> omega

/-! ## Aanverwantschap (art. 1:3 lid 2 en 3) -/

/-- Een huwelijk of geregistreerd partnerschap tussen twee genummerde personen. -/
@[artikel "1:3" 2, artikel "1:3" 3]
structure Partnerband where
  een : Nat
  ander : Nat
  geeindigd : Bool := false
  /-- De stamboom op het moment van het einde; `none`: sindsdien is er niets veranderd. Ook een band die later met terugwerkende kracht tot vóór het einde is vastgesteld, hoort erin, zoals een
  ouderschap dat volgens art. 1:207 lid 5 vanaf de geboorte geldt. -/
  bijEinde : Option Stamboom := none
  deriving DecidableEq, Repr

/-- De (gewezen) partner van `p` in deze band. -/
def Partnerband.partnerVan (x : Partnerband) (p : Nat) : Option Nat :=
  if x.een == p then some x.ander else if x.ander == p then some x.een else none

/-- De (gewezen) partners van `p`. Lid 3: het einde van het huwelijk heft de aanverwantschap niet op. -/
@[artikel "1:3" 3]
def partnersVan (h : List Partnerband) (p : Nat) : List Nat := h.filterMap (·.partnerVan p)

/-- De stamboom die voor de aanverwantschap telt. "Door huwelijk" ontstaat zij (lid 2): zolang het duurt telt de stamboom van nu (`nu`), daarna die
van het einde. -/
@[artikel "1:3" 2, artikel "1:3" 3]
def Partnerband.stamboom (x : Partnerband) (nu : Stamboom) : Stamboom := if x.geeindigd then x.bijEinde.getD nu else nu

/-- Het huwelijk of partnerschap eindigt terwijl de stamboom `s` is. -/
def Partnerband.eindigt (x : Partnerband) (s : Stamboom) : Partnerband :=
  if x.geeindigd then x else { x with geeindigd := true, bijEinde := some s }

/-- Art. 1:3 lid 2: `a` is met de bloedverwanten van zijn partner aanverwant in dezelfde graad als die partner bloedverwant is; de partner
zelf is geen aanverwant. Lid 3: na het einde blijft bestaan wat er was; er komt niets bij. -/
@[artikel "1:3" 2, artikel "1:3" 3]
def aanverwantschap (s : Stamboom) (h : List Partnerband) (a b : Nat) : Option Verwantschap :=
  naaste ((h.filterMap (fun x => (x.partnerVan a).bind ((x.stamboom s).verwantschap · b)) ++
    h.filterMap (fun x => (x.partnerVan b).bind ((x.stamboom s).verwantschap a ·))).filter (1 ≤ ·.graad))

/-- **Een scheiding verandert niets aan de aanverwantschap** (lid 3): eindigen alle huwelijken vandaag, dan is de uitkomst dezelfde. -/
theorem art1_3_lid3_scheiding (s : Stamboom) (h : List Partnerband) (a b : Nat) :
    aanverwantschap s (h.map (·.eindigt s)) a b = aanverwantschap s h a b := by
  have p (x : Partnerband) (q : Nat) : (x.eindigt s).partnerVan q = x.partnerVan q := by
    unfold Partnerband.eindigt; split <;> rfl
  have t (x : Partnerband) : (x.eindigt s).stamboom s = x.stamboom s := by
    unfold Partnerband.eindigt; split
    · rfl
    · simp_all [Partnerband.stamboom]
  simp [aanverwantschap, List.filterMap_map, Function.comp_def, p, t]

/-- **Na het einde komt er geen aanverwant meer bij en valt er geen af**: hoe de families daarna ook groeien (`later`), wat bij het einde gold, blijft. -/
theorem art1_3_lid3_naEinde (s later : Stamboom) (h : List Partnerband) (a b : Nat) (o : ∀ x ∈ h, x.geeindigd = false) :
    aanverwantschap later (h.map (·.eindigt s)) a b = aanverwantschap s h a b := by
  have e (q : Nat) (f : Stamboom → Nat → Option Verwantschap) :
      (h.map (·.eindigt s)).filterMap (fun x => (x.partnerVan q).bind (f (x.stamboom later))) =
        h.filterMap (fun x => (x.partnerVan q).bind (f (x.stamboom s))) := by
    clear a b
    induction h with
    | nil => rfl
    | cons x xs ih =>
      have hx := o x (.head _)
      have kop : ((x.eindigt s).partnerVan q).bind (f ((x.eindigt s).stamboom later)) = (x.partnerVan q).bind (f (x.stamboom s)) := by
        simp [Partnerband.eindigt, Partnerband.stamboom, Partnerband.partnerVan, hx]
      simp only [List.map_cons, List.filterMap_cons, kop, ih fun y hy => o y (.tail _ hy)]
  unfold aanverwantschap
  rw [e a (fun t p => t.verwantschap p b), e b (fun t p => t.verwantschap a p)]

/-- **Het kind dat je ex na de scheiding met een ander krijgt, is geen familie van jou.** Persoon 1 en 2 waren getrouwd, met stiefkind 8; na de
scheiding krijgt 1 kind 9. Zou het huwelijk nog duren, dan was 9 wel aanverwant. -/
theorem art1_3_lid2_kindNaScheiding :
    let toen : Stamboom := [⟨1, 8, .geboorte⟩]
    let nu : Stamboom := ⟨1, 9, .geboorte⟩ :: toen
    let band : Partnerband := { een := 1, ander := 2 }
    aanverwantschap nu [band.eindigt toen] 2 9 = none ∧ aanverwantschap nu [band.eindigt toen] 2 8 = some ⟨0, 1⟩ ∧
      aanverwantschap nu [band] 2 9 = some ⟨0, 1⟩ := by decide +kernel

/-- **De wet kent geen grens aan de rechte lijn**: ook de voorouder van tien generaties terug is een bloedverwant, in de tiende graad. -/
theorem art1_3_lid1_geenGrens :
    let s : Stamboom := (List.range 10).map fun i => ⟨i, i + 1, .geboorte⟩
    s.verwantschap 0 10 = some ⟨0, 10⟩ ∧ s.verwantschap 10 0 = some ⟨10, 0⟩ := by decide +kernel

/-- Grootouders 1 en 2, hun kinderen 3 en 4, kleinkinderen 5 (van 3) en 6 (van 4); 7 is door 5 geadopteerd; 8 trouwde met 3. -/
def voorbeeldfamilie : Stamboom :=
  [⟨1, 3, .geboorte⟩, ⟨2, 3, .geboorte⟩, ⟨1, 4, .geboorte⟩, ⟨2, 4, .geboorte⟩, ⟨3, 5, .geboorte⟩, ⟨4, 6, .erkenning⟩, ⟨5, 7, .adoptie⟩]

/-- Broer en zus tweede graad, oom en nicht derde, neef en nicht vierde; een schoonzus is aanverwant in de tweede graad. -/
theorem art1_3_voorbeelden :
    voorbeeldfamilie.verwantschap 3 4 = some ⟨1, 1⟩ ∧ voorbeeldfamilie.verwantschap 4 5 = some ⟨1, 2⟩ ∧
      voorbeeldfamilie.verwantschap 5 6 = some ⟨2, 2⟩ ∧ voorbeeldfamilie.verwantschap 1 7 = some ⟨0, 3⟩ ∧
      voorbeeldfamilie.verwantschap 1 8 = none ∧ aanverwantschap voorbeeldfamilie [{ een := 3, ander := 8, geeindigd := true }] 8 4 = some ⟨1, 1⟩ ∧
      aanverwantschap voorbeeldfamilie [{ een := 3, ander := 8, geeindigd := true }] 8 3 = none := by decide +kernel

end Wetgeving.BurgerlijkWetboek
