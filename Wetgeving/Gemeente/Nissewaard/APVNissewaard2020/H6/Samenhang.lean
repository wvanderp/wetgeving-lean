import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Gedragsnormen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Slotbepalingen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Strafbepaling

/-!
# APV Nissewaard, hoofdstuk 6: verbanden met de andere hoofdstukken

De ophouding van 2:75 en de gebiedsontzegging van 2:78 gaan uit van gedragingen die de APV elders verbiedt. Hier staat het bewijs dat
het dezelfde verboden zijn als waar art. 6:1 mee rekent. Geen ander bestand hangt hiervan af.
-/

namespace Wetgeving.APVNissewaard2020.H6

open Wetgeving.APVNissewaard2020

/-- Het artikel dat de gedraging verbiedt. -/
def ordeartikel : H2.Ordeovertreding → ArtId
  | .art2_1_lid1 _ => ⟨2, 1, .geen⟩
  | .art2_10 _ => ⟨2, 10, .geen⟩
  | .art2_11 _ => ⟨2, 11, .geen⟩
  | .art2_16 .. => ⟨2, 16, .geen⟩
  | .art2_23 .. => ⟨2, 23, .geen⟩
  | .art2_26 .. => ⟨2, 26, .geen⟩
  | .art2_31 .. => ⟨2, 31, .geen⟩
  | .art2_47 _ => ⟨2, 47, .geen⟩
  | .art2_48 _ => ⟨2, 48, .geen⟩
  | .art2_48a .. => ⟨2, 48, .a⟩
  | .art2_49 .. => ⟨2, 49, .geen⟩
  | .art2_50 _ => ⟨2, 50, .geen⟩
  | .art2_50a _ => ⟨2, 50, .a⟩
  | .art2_74 _ => ⟨2, 74, .geen⟩
  | .art2_74a _ => ⟨2, 74, .a⟩
  | .art4_8 .. => ⟨4, 8, .geen⟩
  | .art5_34 _ => ⟨5, 34, .geen⟩

/-- **Wie wordt opgehouden of weggestuurd om een overtreding van de APV, overtreedt een norm waar ook 6:1 naar kijkt**: hetzelfde artikel, met
dezelfde uitkomst. Lachgas (2:48a) heeft twee normen, een per lid. -/
theorem ordeovertreding_isGedragsnorm (o : H2.Ordeovertreding) (h : o.begaan) :
    ∃ v p, Gedragsnorm v p ∧ p ∧ v.art = ordeartikel o := by
  cases o with
  | art2_1_lid1 => exact ⟨_, _, .art2_1_lid1 _, h, rfl⟩
  | art2_10 => exact ⟨_, _, .art2_10_lid1 _, h, rfl⟩
  | art2_11 => exact ⟨_, _, .art2_11_lid1 _, h, rfl⟩
  | art2_16 a b _ => exact ⟨_, _, .art2_16 a b _, h, rfl⟩
  | art2_23 => exact ⟨_, _, .art2_23_lid1 _ _, h, rfl⟩
  | art2_26 => exact ⟨_, _, .art2_26 _ _ _, h, rfl⟩
  | art2_31 => exact ⟨_, _, .art2_31 _ _ _ _, h, rfl⟩
  | art2_47 => exact ⟨_, _, .art2_47 _, h, rfl⟩
  | art2_48 => exact ⟨_, _, .art2_48 _, h, rfl⟩
  | art2_48a b s =>
    have h' : (H2.art2_48a_lid1_verboden s || H2.art2_48a_lid2_verboden b s) = true := h
    rcases Bool.or_eq_true _ _ |>.mp h' with h1 | h2
    · exact ⟨_, _, .art2_48a_lid1 _, h1, rfl⟩
    · exact ⟨_, _, .art2_48a_lid2 _ _, h2, rfl⟩
  | art2_49 => exact ⟨_, _, .art2_49 _ _, h, rfl⟩
  | art2_50 => exact ⟨_, _, .art2_50 _, h, rfl⟩
  | art2_50a => exact ⟨_, _, .art2_50a _, h, rfl⟩
  | art2_74 => exact ⟨_, _, .art2_74 _, h, rfl⟩
  | art2_74a => exact ⟨_, _, .art2_74a _, h, rfl⟩
  | art4_8 => exact ⟨_, _, .art4_8 _ _ _, h, rfl⟩
  | art5_34 => exact ⟨_, _, .art5_34_lid1 _, h, rfl⟩

/-- **Een aanwijzing als toezichthouder die is verlopen of over iets anders gaat, geeft geen toezicht** (6:2 lid 2), ook al nam het college haar. -/
theorem art6_2_lid2_verlopenOfAndersonderwerp (o : Bestuursorgaan) (l : Wetgeving.Looptijd) (f : ArtId → Bool) (g : ArtId) (op : Wetgeving.Datum)
    (h : l.geldtOp op = false ∨ f g = false) : art6_2_lid2 { aanwijzing := some (.ander o l f) } g op = false := by
  rcases h with h | h <;> simp [art6_2_lid2, Aanwijzing.omvat, h]

/-- **Wie een voorschrift bij een omgevingsvergunning schendt, is niet via 6:1 strafbaar**, bijvoorbeeld bij een uitweg (2:12) of een kapvergunning
(4:11): 1:4 geldt daar niet (lid 3). -/
theorem art6_1_nietBijOmgevingsvergunning {P B : Type} (g : ArtId) (v : H1.Vergunning P B) (b n : H1.Voorschrift B → Prop) (r : Regime)
    (h : isOmgevingsvergunning v.grondslag v.planologisch = true) : ¬ art6_1_voorschriftGeschonden g v b n r := by
  intro ⟨_, _, _, ht, _⟩
  simp [H1.art1_4_vanToepassing, H1.geenOmgevingsvergunning, h] at ht

end Wetgeving.APVNissewaard2020.H6
