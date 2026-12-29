import Wetgeving.Rijk.WetNormeringTopinkomens.H01.Reikwijdte
import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Advies

/-!
# Wet regels integriteit en vervolgfuncties bewindspersonen, art. 3 en 4: het draaideurverbod en het lobbyverbod

Bron: BWBR0051611, toestand 2026-02-20.
<https://wetten.overheid.nl/BWBR0051611/2026-02-20>

De namen "draaideurverbod" en "lobbyverbod" staan niet in de wet, wel in het formulier bij de Regeling vervolgfuncties bewindspersonen.
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

open AlgemeneTermijnenwet (einddag)
open Kalender (jarenLater)
open WetNormeringTopinkomens (Organisatie art1_2_lid1)

/-! ## Art. 3: niet terug naar het ministerie -/

/-- Art. 3 lid 1: het is verboden op dag `op` een dienstverband aan te gaan bij dit ministerie. -/
@[artikel "3" 1]
def art3_lid1_verboden (g : Gewezen) (op : Dag) (ministerie : Nat) : Bool :=
  binnenTweeJaar g.ontslag op && (g.voormalig ministerie || g.betrokkenBij.contains ministerie)

/-- Art. 3 lid 1 en 2: mag het, eventueel met een ontheffing van de Minister-President? -/
@[artikel "3" 1, artikel "3" 2]
def art3_toegestaan (g : Gewezen) (op : Dag) (ministerie : Nat) (ontheffing : Bool) : Bool :=
  !art3_lid1_verboden g op ministerie || ontheffing

/-- Zonder ontheffing is een ministerie alleen verboden terrein binnen twee jaar, en alleen als de persoon er werkte of er intensief bij was betrokken. -/
theorem art3_toegestaan_iff (g : Gewezen) (op : Dag) (m : Nat) : art3_toegestaan g op m false = false ↔
    binnenTweeJaar g.ontslag op = true ∧ (g.voormalig m = true ∨ m ∈ g.betrokkenBij) := by
  simp only [art3_toegestaan, art3_lid1_verboden, Bool.or_false, Bool.not_eq_false', Bool.and_eq_true, Bool.or_eq_true,
    List.contains_iff_mem]

/-- **Een ministerie dat iemand bijna twee jaar voor het laatste ontslag verliet, blijft bijna vier jaar gesloten.** Overstap van ministerie 2 naar 1 op
1 maart 2024, ontslag op 27 februari 2026: ministerie 2 is verboden tot en met 27 februari 2028. Was de overstap een week eerder, dan was het nooit
verboden geweest. -/
theorem art3_bijnaVierJaar :
    let g (weg : Datum) : Gewezen := { ontslag := Datum.nr ⟨2026, 2, 27⟩, werk := [⟨2, weg.nr⟩, ⟨1, Datum.nr ⟨2026, 2, 27⟩⟩] }
    art3_lid1_verboden (g ⟨2024, 3, 1⟩) (Datum.nr ⟨2028, 2, 27⟩) 2 = true ∧ art3_lid1_verboden (g ⟨2024, 3, 1⟩) (Datum.nr ⟨2028, 2, 28⟩) 2 = false ∧
      art3_lid1_verboden (g ⟨2024, 2, 23⟩) (Datum.nr ⟨2026, 3, 1⟩) 2 = false := by decide +kernel

/-- **Voor de ambten van art. 2 lid 2 is geen advies nodig, maar art. 3 kent die uitzondering niet.** Telt een benoeming tot minister als dienstverband, dan
heeft wie binnen twee jaar op het oude ministerie terugkeert, naar de letter een ontheffing nodig. Zie `BEVINDINGEN.md`. -/
theorem art3_ookVoorNieuweMinister (o op : Dag) (h : binnenTweeJaar o op = true) :
    art2_lid1_adviesNodig (.gewezen o) op { ambt := some .bewindspersoon } = false ∧
      art3_toegestaan { ontslag := o, werk := [], betrokkenBij := [1] } op 1 false = false := by
  constructor
  · simp [art2_lid1_adviesNodig, art2_lid2_uitgezonderd]
  · simp [art3_toegestaan, art3_lid1_verboden, h]

/-! ## Art. 4: geen zakelijk contact met ambtenaren -/

/-- Zakelijk contact met een ambtenaar van een ministerie, over een beleidsterrein. -/
@[artikel "4" 1]
structure Contact where
  ministerie : Nat
  terrein : Nat
  deriving DecidableEq, Repr

/-- Art. 4 lid 1 en 2: verboden contact. Bij het voormalige ministerie is elk zakelijk contact verboden, bij een ander alleen over de eigen terreinen.
`werkgever`: de rechtspersoon of instelling waarbij de persoon een dienstverband aanging, als die er is. -/
@[artikel "4" 1, artikel "4" 2]
def art4_lid1_verboden (g : Gewezen) (werkgever : Option Organisatie) (op : Dag) (c : Contact) : Bool :=
  binnenTweeJaar g.ontslag op && (g.voormalig c.ministerie || g.contactOver.contains (c.ministerie, c.terrein)) && !werkgever.any art1_2_lid1

/-- Art. 4 lid 3: met een ontheffing mag het, voor de contacten waarover zij gaat ("de reikwijdte", lid 4). -/
@[artikel "4" 3, artikel "4" 4]
def art4_toegestaan (g : Gewezen) (werkgever : Option Organisatie) (op : Dag) (c : Contact) (ontheffing : List Contact) : Bool :=
  !art4_lid1_verboden g werkgever op c || ontheffing.contains c

/-- **Bij het eigen ministerie is elk onderwerp verboden, bij een ander alleen wat de bewindspersoon er zelf deed.** -/
theorem art4_eigenMinisterieAlles (g : Gewezen) (op : Dag) (m t : Nat) (h : binnenTweeJaar g.ontslag op = true) :
    (g.voormalig m = true → art4_lid1_verboden g none op ⟨m, t⟩ = true) ∧
      (g.voormalig m = false → (m, t) ∉ g.contactOver → art4_lid1_verboden g none op ⟨m, t⟩ = false) := by
  constructor
  · intro hm; simp [art4_lid1_verboden, h, hm]
  · intro hm hc; simp [art4_lid1_verboden, h, hm, hc]

/-- **Wie voor een overheid gaat werken, mag met iedereen praten; wie voor een bedrijf of een vereniging gaat werken, niet.** Ook een privaatrechtelijke
instelling met een publieke taak valt buiten art. 1.2 van de Wet normering topinkomens. -/
theorem art4_lid2_overheid (g : Gewezen) (op : Dag) (c : Contact) (o : Organisatie) (h : art1_2_lid1 o = true) :
    art4_lid1_verboden g (some o) op c = false ∧ art4_lid1_verboden g (some .privaatrechtelijke) op c = art4_lid1_verboden g none op c := by
  constructor
  · simp only [art4_lid1_verboden, Option.any_some, h, Bool.not_true, Bool.and_false]
  · simp [art4_lid1_verboden, art1_2_lid1]

/-- **Wie met ontheffing terug mag naar het ministerie, heeft voor het contact daar geen tweede ontheffing nodig**: een ministerie valt zelf onder art. 1.2
van de Wet normering topinkomens. -/
theorem art3_ontheffing_geenArt4 (g : Gewezen) (op : Dag) (m : Nat) (c : Contact) :
    art3_toegestaan g op m true = true ∧ art4_toegestaan g (some (.ministerie m)) op c [] = true := by
  simp [art3_toegestaan, art4_toegestaan, art4_lid1_verboden, art1_2_lid1]

/-- Een ontheffing geldt niet verder dan haar reikwijdte. -/
theorem art4_reikwijdte (g : Gewezen) (w : Option Organisatie) (op : Dag) (c : Contact) (l : List Contact)
    (h : art4_lid1_verboden g w op c = true) : art4_toegestaan g w op c l = true ↔ c ∈ l := by
  simp [art4_toegestaan, h]

/-! ## De ontheffing: advies en bekendmaking -/

/-- Art. 3 lid 2 en 4 lid 3: de mededeling in de Staatscourant is er binnen twee weken "na verlening". Een weigering wordt niet medegedeeld. -/
@[artikel "3" 2, artikel "4" 3]
def ontheffing_mededelingUiterlijk (verleendOp : Option Dag) : Option Dag := verleendOp.bind (einddag · (.weken 2))

/-- Art. 3 lid 4 en 4 lid 5: deze leden van art. 2 gelden ook voor een advies over een ontheffing. -/
@[artikel "3" 4, artikel "4" 5]
def ontheffingsadvies_lidGeldt (lid : Nat) : Bool := decide (11 ≤ lid) && decide (lid ≤ 14)

/-- De beslistermijn voor een ontheffing. De wet noemt er geen. -/
@[artikel "3" 2, artikel "4" 3]
def ontheffing_beslisweken : Option Nat := none

/-- **Bij een advies over een ontheffing gelden de adviestermijn en het recht om te worden gehoord niet.** Lid 4, 6, 8 en 9 van art. 2 worden niet van
overeenkomstige toepassing verklaard, de geheimhouding van lid 12 wel. -/
theorem ontheffingsadvies_zonderTermijnOfHoren :
    [4, 6, 8, 9].all (fun l => !ontheffingsadvies_lidGeldt l) = true ∧ ontheffingsadvies_lidGeldt 11 = true ∧ ontheffingsadvies_lidGeldt 12 = true ∧
      ontheffingsadvies_lidGeldt 14 = true := by decide

/-- **Een advies over een ontheffing om te lobbyen kan geheim blijven terwijl de ontheffing in de Staatscourant staat.** Het advies wordt openbaar na het
aanvaarden van een dienstverband (art. 2 lid 11), maar voor zakelijk contact is geen nieuw dienstverband nodig. -/
theorem lobbyadvies_nooitOpenbaar (d : Dag) : ontheffingsadvies_lidGeldt 11 = true ∧ art2_lid11_adviesOpenbaarUiterlijk none = none ∧
    (ontheffing_mededelingUiterlijk (some d)).isSome = true ∧ ontheffing_mededelingUiterlijk none = none := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Alles samen -/

/-- Een gewezen bewindspersoon aanvaardt een functie. -/
@[artikel "2" 1, artikel "3" 1]
structure Overstap where
  persoon : Gewezen
  op : Dag
  functie : Functie := {}
  werkgever : Organisatie := .privaatrechtelijke
  /-- Het advies van het college, als het is gevraagd en gegeven. -/
  advies : Option Oordeel := none
  /-- Ontheffing van art. 3 lid 1. -/
  ontheffing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 3 lid 1: de overstap is volgens de wet. -/
@[artikel "2" 1, artikel "3" 1, artikel "3" 2]
def Overstap.volgensDeWet (s : Overstap) : Bool :=
  (!art2_lid1_adviesNodig (.gewezen s.persoon.ontslag) s.op s.functie || s.advies.isSome) &&
    match s.werkgever with
    | .ministerie m => !art1_dienstverband s.functie.tegenBetaling s.functie.opgedragenTaken || art3_toegestaan s.persoon s.op m s.ontheffing
    | _ => true

/-- **Het advies vragen moet, het opvolgen niet.** Of het advies gunstig of negatief is, maakt voor de wet geen verschil. -/
theorem advies_bindtNiet (s : Overstap) (a b : Oordeel) :
    ({ s with advies := some a } : Overstap).volgensDeWet = ({ s with advies := some b } : Overstap).volgensDeWet := rfl

/-- **Een gunstig advies opent de deur van het oude ministerie niet**: daarvoor is de ontheffing van de Minister-President nodig. -/
theorem advies_isGeenOntheffing (s : Overstap) (m : Nat) (a : Oordeel) (hw : s.werkgever = .ministerie m) (hf : s.functie = {}) (ho : s.ontheffing = false)
    (h : art3_lid1_verboden s.persoon s.op m = true) : ({ s with advies := some a } : Overstap).volgensDeWet = false := by
  simp [Overstap.volgensDeWet, hw, hf, ho, art3_toegestaan, h, art1_dienstverband]

/-- Na twee jaar is elke overstap vrij, zonder advies en zonder ontheffing. -/
theorem naTweeJaar_vrij (s : Overstap) (h : jarenLater s.persoon.ontslag 2 < s.op) : s.volgensDeWet = true := by
  have hb : binnenTweeJaar s.persoon.ontslag s.op = false := by simp [binnenTweeJaar, Nat.not_le.mpr h]
  unfold Overstap.volgensDeWet
  cases s.werkgever <;> simp [art2_lid1_adviesNodig, art3_toegestaan, art3_lid1_verboden, hb]

end Wetgeving.WetVervolgfunctiesBewindspersonen
