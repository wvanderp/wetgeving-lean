import Basis.Verwijzing
import Wetgeving.Rijk.RegelingWapensEnMunitie.H01.Aanwijzing

/-!
# Wet wapens en munitie, § 1: art. 1–3, wapens en hun categorieën

Bron: BWBR0008804, toestand 1 januari 2024 (`BWBR0008804_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0008804/2024-02-09>

De wet heeft paragrafen; `H01` is § 1, `H06` § 6 (met de verboden van § 3, 5 en 7).

Keuzes:
* Een voorwerp wordt beschreven met waarneembare kenmerken. De functie
  `art2_lid1_onderdelen` berekent daaruit onder welke onderdelen van art. 2 lid 1 het valt.
* De open normen van art. 2 ("kennelijke bedoeling", "redelijkerwijs kan worden aangenomen dat zij
  zijn bestemd om letsel … toe te brengen") zijn kenmerken met die naam.
* Categorie IV onder 6° (bij regeling aangewezen voorwerpen) is leeg: de Regeling wapens en
  munitie bevat geen aanwijzing daarvoor.
-/

namespace Wetgeving.WetWapensEnMunitie

open Wetgeving.RegelingWapensEnMunitie

/-- De vier categorieën van art. 2 lid 1. -/
inductive Categorie where
  | i | ii | iii | iv
  deriving DecidableEq, Repr

/-- Art. 1 onder 3°: een vuurwapen (projectielen of stoffen door een loop afschieten door een
scheikundige reactie), met de kenmerken die art. 2 gebruikt. -/
@[artikel "1"]
structure Vuurwapen where
  /-- In de vorm van een geweer, revolver of pistool. -/
  geweerRevolverPistool : Bool
  /-- II onder 2°. -/
  automatisch : Bool := false
  /-- II onder 3°: vervaardigd of gewijzigd om minder zichtbaar te dragen of sterker te zijn. -/
  verhuldOfVersterkt : Bool := false
  deriving DecidableEq, Repr

/-- De aard van een voorwerp, voor zover art. 2 lid 1 die onderscheidt. -/
inductive Aard where
  | mes (m : Mes)
  | boksbeugel
  /-- Een staaf: ploertendoder als hij aan art. 2 lid 1 onder g van de regeling voldoet. -/
  | staaf (verendOfUitschuifbaar verzwaardUiteinde : Bool)
  | wurgstok (verenigingsvechtsport nietVoorErnstigLetsel : Bool)
  | werpster
  | geluiddemper
  /-- Pijl of pijlpunt voor een boog, met snijdende delen kennelijk bedoeld voor ernstig letsel. -/
  | snijdendePijl
  | katapult
  | vuurwapen (v : Vuurwapen)
  /-- II onder 5°. -/
  | stroomstootwapen (medisch : Bool)
  /-- II onder 6°: bestemd voor het treffen van personen met giftige, verstikkende, weerloosmakende
  of traanverwekkende stoffen, zoals pepperspray. -/
  | spuitwapen (medisch : Bool)
  /-- II onder 7°: bestemd voor het treffen van personen of zaken door vuur of ontploffing. -/
  | brandOfOntploffing (civielErkend : Bool)
  /-- III onder 2°. -/
  | beroepsschiettoestel
  | werpmes
  /-- III onder 4°; `uitgezonderd` als aan a, b én c is voldaan. -/
  | alarmpistool (uitgezonderd : Bool)
  /-- IV onder 2°: degen, zwaard, sabel of bajonet. -/
  | degenZwaardSabelBajonet
  | wapenstok
  | luchtGasVeerdrukwapen
  | kruisboogOfHarpoen
  /-- Elk ander voorwerp (gereedschap, honkbalknuppel, gasfles …). -/
  | ander
  deriving DecidableEq, Repr

structure Voorwerp where
  aard : Aard
  /-- Uiterlijk gelijkend op een ander voorwerp dan een wapen (I onder 4°, II onder 4°). -/
  vermomd : Bool := false
  art3Rwm : Art3_Kenmerken := {}
  /-- IV onder 7° (open norm): gelet op de aard of de omstandigheden waaronder het wordt
  aangetroffen, kan redelijkerwijs worden aangenomen dat het bestemd is om letsel aan personen toe
  te brengen of te dreigen. -/
  bestemdVoorLetselOfDreigen : Bool := false
  /-- Lid 4: klaarblijkelijk speelgoed, niet geschikt voor ernstig letsel, bedreiging of
  afdreiging. -/
  onschuldigSpeelgoed : Bool := false
  deriving DecidableEq, Repr

def Voorwerp.mes? (v : Voorwerp) : Option Mes :=
  match v.aard with
  | .mes m => some m
  | _ => none

/-- Een blank wapen: een mes, werpmes, degen, zwaard, sabel of bajonet. -/
def Aard.blankWapen : Aard → Bool
  | .mes _ | .werpmes | .degenZwaardSabelBajonet => true
  | _ => false

/-- Art. 2 lid 1, categorie I onder 1° en 3° (messen) en 2°. -/
@[artikel "2" 1]
def mesOnderdelenI (m : Mes) : List Nat :=
  if art2_lid1_a_stiletto m || art2_lid1_b_valmes m || art2_lid1_c_vlindermes m then [1]
  else if art2_lid1_d_vilmes m || art2_lid1_e_ballistischMes m then [3]
  else if m.opvouwbaar && (decide (1 < m.snijkanten) || decide (280 < m.lengteOpenMm)) then [2]
  else []

/-- Art. 2 lid 1, categorie I: de onderdelen waaronder het voorwerp valt. -/
@[artikel "2" 1]
def art2_lid1_categorieI (v : Voorwerp) : List Nat :=
  (match v.aard with
    | .mes m => mesOnderdelenI m
    | .boksbeugel | .werpster | .geluiddemper => [3]
    | .staaf a b => if art2_lid1_g_ploertendoder a b then [3] else []
    | .wurgstok a b => if art2_lid2_wurgstok a b then [3] else []
    | .snijdendePijl => [5]
    | .katapult => [6]
    | _ => []) ++
  (if v.aard.blankWapen && v.vermomd then [4] else []) ++
  (if art3_aangewezen v.art3Rwm v.mes? then [7] else [])

/-- Art. 2 lid 1, categorie III. Een vuurwapen valt hierin als het de vorm van een geweer,
revolver of pistool heeft en niet onder II onder 2°, 3° of 6° valt. -/
@[artikel "2" 1]
def art2_lid1_categorieIII (v : Voorwerp) : List Nat :=
  match v.aard with
  | .vuurwapen w =>
      if w.geweerRevolverPistool && !w.automatisch && !w.verhuldOfVersterkt then [1] else []
  | .beroepsschiettoestel => [2]
  | .werpmes => [3]
  | .alarmpistool uitgezonderd => if uitgezonderd then [] else [4]
  | _ => []

/-- Art. 2 lid 1, categorie II. Onder 1° vallen vuurwapens "die niet onder een van de andere
categorieën vallen". -/
@[artikel "2" 1]
def art2_lid1_categorieII (v : Voorwerp) : List Nat :=
  match v.aard with
  | .vuurwapen w =>
      (if (art2_lid1_categorieIII v).isEmpty && (art2_lid1_categorieI v).isEmpty then [1] else []) ++
      (if w.automatisch then [2] else []) ++ (if w.verhuldOfVersterkt then [3] else []) ++
      (if v.vermomd then [4] else [])
  | .stroomstootwapen medisch => if medisch then [] else [5]
  | .spuitwapen medisch => if medisch then [] else [6]
  | .brandOfOntploffing civielErkend => if civielErkend then [] else [7]
  | _ => []

/-- Art. 2 lid 1, categorie IV. Onder 1° alleen wat niet onder categorie I valt; onder 7° alleen
wat onder geen andere categorie valt. -/
@[artikel "2" 1]
def art2_lid1_categorieIV (v : Voorwerp) : List Nat :=
  let eigen := match v.aard with
    | .mes m => if decide (1 < m.snijkanten) && (art2_lid1_categorieI v).isEmpty then [1] else []
    | .degenZwaardSabelBajonet => [2]
    | .wapenstok => [3]
    | .luchtGasVeerdrukwapen => if art3_aangewezen v.art3Rwm v.mes? then [] else [4]
    | .kruisboogOfHarpoen => [5]
    | _ => []
  if eigen.isEmpty && (art2_lid1_categorieI v).isEmpty && (art2_lid1_categorieII v).isEmpty &&
      (art2_lid1_categorieIII v).isEmpty && v.bestemdVoorLetselOfDreigen then [7]
  else eigen

/-- Art. 2 lid 1 en 4: valt het voorwerp in een categorie? Speelgoed (lid 4) is geen wapen,
"onverminderd" categorie I onder 7°. -/
@[artikel "2"]
def art2_inCategorie (v : Voorwerp) (c : Categorie) : Bool :=
  let o := match c with
    | .i => art2_lid1_categorieI v
    | .ii => art2_lid1_categorieII v
    | .iii => art2_lid1_categorieIII v
    | .iv => art2_lid1_categorieIV v
  if v.onschuldigSpeelgoed then c == .i && o.contains 7 else !o.isEmpty

/-- **Art. 2 lid 1**: het voorwerp is een wapen in de zin van de wet. -/
@[artikel "2"]
def art2_wapen (v : Voorwerp) : Bool :=
  [Categorie.i, .ii, .iii, .iv].any (art2_inCategorie v)

/-! ## Eigenschappen -/

/-- Een gewoon keukenmes (vast lemmet, één snijkant) is pas een wapen als het kennelijk bestemd
is voor letsel of dreigen: categorie IV onder 7°. -/
theorem art2_keukenmes (l : Nat) (b : Bool) :
    art2_wapen { aard := .mes { opening := .vast, opvouwbaar := false, lengteOpenMm := l },
                 bestemdVoorLetselOfDreigen := b } = b := by
  cases b <;> rfl

/-- Een zakmes van 28 cm of korter met één snijkant valt niet in categorie I; langer dan 28 cm
wel. -/
theorem art2_zakmes_28cm (l : Nat) :
    art2_inCategorie { aard := .mes { opening := .handmatig, opvouwbaar := true, lengteOpenMm := l } }
      .i = decide (280 < l) := by
  by_cases h : 280 < l <;>
    simp [art2_inCategorie, art2_lid1_categorieI, mesOnderdelenI, art2_lid1_a_stiletto,
      art2_lid1_b_valmes, art2_lid1_c_vlindermes, art2_lid1_d_vilmes, art2_lid1_e_ballistischMes,
      Aard.blankWapen, art3_aangewezen, Voorwerp.mes?, h]

/-- Een ander voorwerp met een bestemming voor letsel is altijd een wapen. -/
theorem art2_anderVoorwerp : art2_wapen { aard := .ander, bestemdVoorLetselOfDreigen := true } =
    true ∧ art2_wapen { aard := .ander } = false := ⟨rfl, rfl⟩

end Wetgeving.WetWapensEnMunitie
