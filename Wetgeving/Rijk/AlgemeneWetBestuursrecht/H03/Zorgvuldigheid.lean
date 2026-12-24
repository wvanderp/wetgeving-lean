import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Belangenafweging

/-!
# Awb, art. 3:1–3:4: waarop hoofdstuk 3 van toepassing is, zorgvuldigheid en belangenafweging

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 3:4 staat in `Belangenafweging.lean`.
-/

namespace Wetgeving.Awb

/-- De handelingen van een bestuursorgaan die art. 3:1 onderscheidt. -/
@[artikel "3:1"]
inductive Art3_1_Handeling where
  /-- Lid 1: een besluit, inhoudende algemeen verbindende voorschriften. -/
  | algemeenVerbindendVoorschrift
  | anderBesluit
  /-- Lid 2: een andere handeling dan een besluit. -/
  | geenBesluit
  deriving DecidableEq, Repr

/-- Art. 3:1: is afdeling 3.`afdeling` (3.2 tot en met 3.7) van toepassing, zo nodig van overeenkomstige toepassing?
`aardVerzetZich`: de aard van het besluit of de handeling verzet zich ertegen. Afdelingen kennen daarnaast eigen
voorwaarden; zo geldt afdeling 3.4 alleen als dat is bepaald. -/
@[artikel "3:1" 1, artikel "3:1" 2]
def art3_1_afdelingGeldt (h : Art3_1_Handeling) (afdeling : Nat) (aardVerzetZich : Bool) : Bool :=
  match h with
  | .algemeenVerbindendVoorschrift =>
    if afdeling = 2 then !aardVerzetZich else 3 ≤ afdeling && afdeling ≤ 5
  | .anderBesluit => 2 ≤ afdeling && afdeling ≤ 7
  | .geenBesluit => 2 ≤ afdeling && afdeling ≤ 4 && !aardVerzetZich

/-- Voor een handeling van een bestuursorgaan die geen besluit is, zeggen `art3_1_afdelingGeldt` en
`art3_1_lid2_overeenkomstig` hetzelfde over afdeling 3.2. -/
theorem art3_1_lid2_gelijk (f : Besluitfeiten) (aard : Bool) (hb : f.doorBestuursorgaan) (hn : ¬ art1_3_besluit f) :
    art3_1_lid2_overeenkomstig f (aard = true) ↔ art3_1_afdelingGeldt .geenBesluit 2 aard = true := by
  cases aard <;> simp [art3_1_lid2_overeenkomstig, art3_1_afdelingGeldt, hb, hn]

/-- De motiveringsplicht (afdeling 3.7) geldt niet voor algemeen verbindende voorschriften en ook niet voor feitelijk
handelen, wat de aard ervan ook is. -/
theorem art3_1_motiveringAlleenAnderBesluit (h : Art3_1_Handeling) (aard : Bool) :
    art3_1_afdelingGeldt h 7 aard = true ↔ h = .anderBesluit := by
  cases h <;> cases aard <;> decide

/-- Art. 3:2: het bestuursorgaan vergaart bij de voorbereiding de nodige kennis over de relevante feiten en de af te
wegen belangen. `K` is een onderwerp van onderzoek; welke onderwerpen nodig zijn, is een oordeel over het concrete
besluit. -/
@[artikel "3:2"]
def art3_2_nodigeKennis {K : Type} [DecidableEq K] (nodig vergaard : List K) : Bool :=
  nodig.all (vergaard.contains ·)

/-- Art. 3:3: het bestuursorgaan gebruikt de bevoegdheid niet voor een ander doel dan waarvoor zij is verleend. `D` zijn
de mogelijke doelen. Eén vreemd doel naast een geoorloofd doel is al in strijd met deze lezing; volgens een ruimere
lezing telt alleen het doel dat de doorslag gaf. -/
@[artikel "3:3"]
def art3_3_doelInOrde {D : Type} [DecidableEq D] (verleendVoor gebruiktVoor : List D) : Bool :=
  gebruiktVoor.all (verleendVoor.contains ·)

/-- Afdeling 3.2: een besluit voldoet aan art. 3:2, 3:3 en 3:4. -/
@[artikel "3:2", artikel "3:3", artikel "3:4"]
def afdeling3_2_voldaan {K D : Type} [DecidableEq K] [DecidableEq D] (nodig vergaard : List K)
    (verleendVoor gebruiktVoor : List D) (b : Belangenafweging) : Bool :=
  art3_2_nodigeKennis nodig vergaard && art3_3_doelInOrde verleendVoor gebruiktVoor && art3_4_voldaan b

/-- Een evenredige uitkomst redt een besluit niet als nodige kennis ontbreekt. -/
theorem afdeling3_2_kennisOntbreekt {K D : Type} [DecidableEq K] [DecidableEq D] (nodig vergaard : List K)
    (v g : List D) (b : Belangenafweging) (k : K) (hn : k ∈ nodig) (hv : k ∉ vergaard) :
    afdeling3_2_voldaan nodig vergaard v g b = false := by
  have : art3_2_nodigeKennis nodig vergaard = false := by
    simp only [art3_2_nodigeKennis, List.all_eq_false]
    exact ⟨k, hn, by simpa using hv⟩
  simp [afdeling3_2_voldaan, this]

end Wetgeving.Awb
