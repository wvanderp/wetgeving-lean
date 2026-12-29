import Basis.Looptijd
import Wetgeving.Rijk.RegelingAanwijzingConsumentenvuurwerk.H01.Aanwijzing

/-!
# Regeling aanwijzing consumentenvuurwerk: de aanwijzing tot 28 december 2026 en het overgangsrecht

Bron: Regeling van 7 december 2026, nr. IENW/BSK-2026/230601 (Stcrt. 2026, 43576), art. I–III.
<https://zoek.officielebekendmakingen.nl/stcrt-2026-43576.html>

Op 28 december 2026 werden fluitlading en whirllading verboden in batterijen enkelschotsbuizen, Romeinse kaarsen, enkelschotsbuizen
en mijnen. Verder veranderde er niets. De oude regel is daarom de nieuwe, waarbij die ladingen in die soorten niet meetellen.
Art. II laat oud vuurwerk voor twee groepen aangewezen "tot 1 februari 2027"; die dag zelf telt niet meer mee.
-/

namespace Wetgeving.RegelingAanwijzingConsumentenvuurwerk

/-- Het artikel zonder de ladingen die vóór 28 december 2026 nog mochten. -/
def Artikel.zonderVerbodenLading (a : Artikel) : Artikel :=
  if a.soort.fluitOfWhirlVerboden then { a with eenheden := a.eenheden.map ({ · with fluitlading := 0, whirllading := 0 }) } else a

def Geheel.zonderVerbodenLading : Geheel → Geheel
  | .los a => .los a.zonderVerbodenLading
  | .batterij c as => .batterij c (as.map Artikel.zonderVerbodenLading)
  | .combinatie c as => .combinatie c (as.map Artikel.zonderVerbodenLading)

def Samenstel.zonderVerbodenLading : Samenstel → Samenstel
  | .enkel g => .enkel g.zonderVerbodenLading
  | .samengesteld c gs a => .samengesteld c (gs.map Geheel.zonderVerbodenLading) a

/-- Art. 2 zoals het gold van 1 december 2025 tot en met 27 december 2026. -/
def aangewezenTot28December2026 (v : Vuurwerk) : Bool := art2_aangewezen { v with samenstel := v.samenstel.zonderVerbodenLading }

/-- Voor wie het vuurwerk is bestemd (art. II van de wijzigingsregeling). -/
inductive Bestemming where
  /-- Een houder van een ontheffing, voor de jaarwisseling 2026-2027. -/
  | ontheffinghouderJaarwisseling
  /-- Een houder van een toepassingsvergunning, voor een evenement of voorstelling; `gemeld`: de dag van de melding. -/
  | vergunninghouder (gemeld : Dag)
  | anders
  deriving DecidableEq, Repr

/-- Art. III: de dag waarop de wijziging in werking trad. -/
def wijziging2026 : Dag := Datum.nr ⟨2026, 12, 28⟩

/-- Art. II: valt de bestemming onder het overgangsrecht? De melding moet zijn gedaan "voordat deze regeling in werking trad". -/
def Bestemming.overgangsrecht : Bestemming → Bool
  | .ontheffinghouderJaarwisseling => true
  | .vergunninghouder gemeld => decide (gemeld < wijziging2026)
  | .anders => false

/-- Is het vuurwerk op dag `d` aangewezen? Tot 28 december 2026 geldt de oude regel, daarna de nieuwe, met het overgangsrecht van art. II
tot 1 februari 2027. -/
def aangewezenOp (v : Vuurwerk) (b : Bestemming) (d : Dag) : Bool :=
  if d < wijziging2026 then aangewezenTot28December2026 v
  else art2_aangewezen v || (b.overgangsrecht && aangewezenTot28December2026 v && decide (d < Datum.nr ⟨2027, 2, 1⟩))

/-! ## Eigenschappen -/

theorem Artikel.zonderVerbodenLading_gelijk (a : Artikel) (h : a.voldoetAanRij = true) : a.zonderVerbodenLading = a := by
  unfold Artikel.zonderVerbodenLading
  split
  · rename_i hs
    have hz (e : Eenheid) (he : e ∈ a.eenheden) : e.fluitlading = 0 ∧ e.whirllading = 0 := by
      constructor
      · refine Nat.eq_zero_of_not_pos fun hp => ?_
        have := (art2_fluitOfWhirl_verboden a e he hs (.inl hp)).1
        simp [h] at this
      · refine Nat.eq_zero_of_not_pos fun hp => ?_
        have := (art2_fluitOfWhirl_verboden a e he hs (.inr hp)).1
        simp [h] at this
    have hm : a.eenheden.map ({ · with fluitlading := 0, whirllading := 0 }) = a.eenheden := by
      conv => rhs; rw [← List.map_id a.eenheden]
      refine List.map_congr_left fun e he => ?_
      obtain ⟨h1, h2⟩ := hz e he
      cases e; simp_all
    rw [hm]
  · rfl

private theorem map_gelijk {α : Type} (f : α → α) (l : List α) (h : ∀ x ∈ l, f x = x) : l.map f = l := by
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left h

theorem Geheel.zonderVerbodenLading_gelijk (g : Geheel) (h : g.voldoetAanRij = true) : g.zonderVerbodenLading = g := by
  cases g with
  | los a =>
    simp only [Geheel.voldoetAanRij, Bool.and_eq_true] at h
    simp [Geheel.zonderVerbodenLading, a.zonderVerbodenLading_gelijk h.2]
  | batterij c as =>
    simp only [Geheel.voldoetAanRij, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Geheel.zonderVerbodenLading, map_gelijk _ as fun a ha => a.zonderVerbodenLading_gelijk (h.1.2 a ha)]
  | combinatie c as =>
    simp only [Geheel.voldoetAanRij, Bool.and_eq_true, List.all_eq_true] at h
    simp only [Geheel.zonderVerbodenLading, map_gelijk _ as fun a ha => a.zonderVerbodenLading_gelijk (h.1.2 a ha)]

/-- **De wijziging verbiedt alleen.** Wat nu is aangewezen, was het vóór 28 december 2026 ook al, en is het dus op elke dag en voor
iedereen. -/
theorem aangewezenOp_altijd (v : Vuurwerk) (h : art2_aangewezen v = true) (b : Bestemming) (d : Dag) : aangewezenOp v b d = true := by
  have hs : v.samenstel.zonderVerbodenLading = v.samenstel := by
    have h1 : art2_lid1_voldoetAanBijlage v = true := by
      simp only [art2_aangewezen, Bool.and_eq_true] at h; exact h.1
    unfold art2_lid1_voldoetAanBijlage at h1
    cases hv : v.samenstel with
    | enkel g => rw [hv] at h1; simp [Samenstel.zonderVerbodenLading, g.zonderVerbodenLading_gelijk h1]
    | samengesteld c gs a =>
      rw [hv] at h1
      simp only [Bool.and_eq_true, List.all_eq_true] at h1
      simp only [Samenstel.zonderVerbodenLading, map_gelijk _ gs fun g hg => g.zonderVerbodenLading_gelijk (h1.1.1.1.1.1.2 g hg)]
  have ho : aangewezenTot28December2026 v = true := by unfold aangewezenTot28December2026; rw [hs]; exact h
  unfold aangewezenOp
  split
  · exact ho
  · simp [h]

/-- Een batterij enkelschotsbuizen van 100 gram met in een compartiment één gram fluitlading. -/
def fluitbatterij : Vuurwerk := ⟨.enkel (.los {
  soort := .batterijEnkelschotsbuizen, categorie := .f2, gewicht := gram 100
  eenheden := [{ gewicht := gram 15, fluitlading := gram 1 }] }), {}⟩

/-- **Wie een ontheffing heeft, mag zijn fluitende batterij met oud en nieuw nog gebruiken.** Voor ieder ander is zij sinds 28 december 2026
geen consumentenvuurwerk meer, en vanaf 1 februari 2027 voor niemand. Een vergunninghouder moet zijn melding uiterlijk op 27 december hebben
gedaan. -/
theorem art_II_fluitbatterij : let dag (m j d : Nat) := Datum.nr ⟨j, m, d⟩
    aangewezenOp fluitbatterij .anders (dag 12 2026 27) = true ∧ aangewezenOp fluitbatterij .anders (dag 12 2026 28) = false ∧
    aangewezenOp fluitbatterij .ontheffinghouderJaarwisseling (dag 12 2026 31) = true ∧
    aangewezenOp fluitbatterij .ontheffinghouderJaarwisseling (dag 1 2027 31) = true ∧
    aangewezenOp fluitbatterij .ontheffinghouderJaarwisseling (dag 2 2027 1) = false ∧
    aangewezenOp fluitbatterij (.vergunninghouder (dag 12 2026 27)) (dag 1 2027 15) = true ∧
    aangewezenOp fluitbatterij (.vergunninghouder (dag 12 2026 28)) (dag 1 2027 15) = false := by decide +kernel

end Wetgeving.RegelingAanwijzingConsumentenvuurwerk
