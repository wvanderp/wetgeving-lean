import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard.H01.Begrippen

/-!
# Verordening Winkeltijden Nissewaard 2021, art. 2: algemene vrijstelling zon- en feestdagen

Art. 2 lid 1: "Voor de in artikel 2, eerste lid, aanhef en onder a en b, van de
Winkeltijdenwet vervatte verboden geldt, met uitzondering van het bepaalde in het tweede lid,
voor winkels een algemene vrijstelling op zon- en feestdagen tussen 09:00 uur tot 20:00 uur."

Art. 2 lid 2: "De algemene vrijstelling bedoeld in het eerste lid geldt niet voor 4 mei na
19.00 uur, Goede vrijdag na 19.00 uur en 24 december na 19.00 uur."

"tussen 09:00 uur tot 20:00 uur" mengt "tussen … en" en "van … tot". We lezen het halfopen
`[09:00, 20:00)`, zoals `Wetgeving.APVNissewaard2020.tussen`.
-/

namespace Wetgeving.WinkeltijdenNissewaard

open Wetgeving.Winkeltijdenwet (Feestdag Tijdstip Verbod art2_geldt art2_lid1_gesloten)

/-- Art. 2 lid 1: het tijdvak van de vrijstelling, 09:00 tot 20:00 uur. -/
@[artikel "2" 1]
def art2_lid1_tijdvak (t : Tijdstip) : Bool :=
  decide (9 * 60 ≤ t.minuut) && decide (t.minuut < 20 * 60)

/-- Art. 2 lid 1: de vrijstelling betreft de verboden onder a en b. -/
@[artikel "2" 1]
def art2_lid1_betreft : Verbod → Bool
  | .lid1a | .lid1b => true
  | _ => false

/-- Art. 2 lid 2: de uitgezonderde avonden (4 mei, Goede vrijdag en 24 december na 19.00 uur). -/
@[artikel "2" 2]
def art2_lid2_uitgezonderd (t : Tijdstip) : Bool :=
  decide (19 * 60 ≤ t.minuut) &&
    t.feestdagen.any fun f => f == .vierMei || f == .goedeVrijdag || f == .vierentwintigDecember

/-- Art. 2: de algemene vrijstelling van verbod `v` op tijdstip `t`, voor een winkel. -/
@[artikel "2"]
def art2_vrijgesteld (v : Verbod) (t : Tijdstip) : Bool :=
  art2_lid1_betreft v && (t.zondag || art1_feestdag t) && art2_lid1_tijdvak t &&
    !art2_lid2_uitgezonderd t

/-- Art. 2 met Wtw art. 2 lid 1: de winkel mag open zonder ontheffing. -/
@[artikel "2"]
def art2_magOpenZonderOntheffing (t : Tijdstip) : Bool :=
  !Winkeltijdenwet.art2_lid1_overtreding art2_vrijgesteld (fun _ _ => false) t

/-! ## Eigenschappen -/

/-- De vrijstelling geldt alleen op een zondag of feestdag, dus nooit binnen de grens van
Wtw art. 9 (een werkdag tussen 6 en 22 uur waarop de wet de winkel openlaat). -/
theorem art2_vrijgesteld_binnenArt9 (v : Verbod) (t : Tijdstip)
    (h : art2_vrijgesteld v t = true) : Winkeltijdenwet.art9_grens t = false := by
  have hzf : t.zondag = true ∨ Winkeltijdenwet.art2_lid1b t = true := by
    simp only [art2_vrijgesteld, Bool.and_eq_true, Bool.or_eq_true, art1_feestdag_eq_wet] at h
    exact h.1.1.2
  rcases hzf with hz | hb
  · simp [Winkeltijdenwet.art9_grens, Winkeltijdenwet.art9_buitenBereik, hz]
  · simp [Winkeltijdenwet.art9_grens, art2_lid1_gesloten, Winkeltijdenwet.art2_lid1_verboden,
      art2_geldt, hb]

/-- Op een gewone zondag mag een winkel zonder ontheffing open van 09:00 tot 20:00 uur. -/
theorem art2_gewoneZondag (m : Nat) :
    art2_magOpenZonderOntheffing { zondag := true, minuut := m } =
      (decide (9 * 60 ≤ m) && decide (m < 20 * 60)) := by
  simp [art2_magOpenZonderOntheffing, Winkeltijdenwet.art2_lid1_overtreding,
    Winkeltijdenwet.art2_lid1_verboden, art2_geldt, Winkeltijdenwet.art2_lid1a,
    Winkeltijdenwet.art2_lid1b, Winkeltijdenwet.art2_lid1c, art2_vrijgesteld, art2_lid1_betreft,
    art2_lid1_tijdvak, art2_lid2_uitgezonderd]

/-- Art. 2 lid 2 maakt de vrijstelling voor de drie "avondfeestdagen" leeg: die zijn pas
feestdag na 19.00 uur, en vanaf 19.00 uur geldt lid 2. Valt zo'n avond niet op een zondag of
een hele feestdag, dan geeft art. 2 daar nooit vrijstelling. Het noemen van deze dagen in
art. 1 en art. 2 lid 1 heeft dus geen effect. -/
theorem art2_avondfeestdag_geenVrijstelling (v : Verbod) (t : Tijdstip) (hz : t.zondag = false)
    (hf : ∀ f ∈ t.feestdagen, f.heleDag = false) : art2_vrijgesteld v t = false := by
  cases hfd : art1_feestdag t
  · simp [art2_vrijgesteld, hz, hfd]
  · simp only [art1_feestdag, List.any_eq_true, decide_eq_true_eq] at hfd
    obtain ⟨f, hmem, hle⟩ := hfd
    have hh := hf f hmem
    have hu : art2_lid2_uitgezonderd t = true := by
      simp only [art2_lid2_uitgezonderd, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      refine ⟨?_, f, hmem, ?_⟩ <;>
        cases f <;> simp_all [Feestdag.heleDag, Feestdag.vanaf, art1_feestdagVanaf]
    simp [art2_vrijgesteld, hu]

/-- Art. 1 onder c: "werkdagen" zijn maandag tot en met zaterdag, ook als er een feestdag op valt. Eerste Kerstdag op een woensdag is
dus een werkdag, al moet de winkel dan volgens de wet dicht en mag hij alleen door de vrijstelling van art. 2 open. -/
theorem art1_werkdag_ookOpFeestdag :
    let t : Tijdstip := { zondag := false, feestdagen := [.eersteKerstdag], minuut := 12 * 60 }
    art1_werkdag t = true ∧ art1_feestdag t = true ∧ art2_lid1_gesloten t = true ∧
      art2_magOpenZonderOntheffing t = true := by decide

/-! ## Voorbeelden -/

/-- Zondag 12.00 uur: open. Zondag 21.00 uur: dicht. -/
example : art2_magOpenZonderOntheffing { zondag := true, minuut := 12 * 60 } = true := by decide
example : art2_magOpenZonderOntheffing { zondag := true, minuut := 21 * 60 } = false := by decide

/-- Eerste Kerstdag op een woensdag, 19.30 uur: open; 08.00 uur: dicht. -/
example : art2_magOpenZonderOntheffing
    { zondag := false, feestdagen := [.eersteKerstdag], minuut := 19 * 60 + 30 } = true := by
  decide
example : art2_magOpenZonderOntheffing
    { zondag := false, feestdagen := [.eersteKerstdag], minuut := 8 * 60 } = false := by decide

/-- 24 december op een zondag: om 18.00 uur open, om 19.30 uur dicht (lid 2). -/
example : art2_magOpenZonderOntheffing
    { zondag := true, feestdagen := [.vierentwintigDecember], minuut := 18 * 60 } = true := by
  decide
example : art2_magOpenZonderOntheffing
    { zondag := true, feestdagen := [.vierentwintigDecember], minuut := 19 * 60 + 30 } = false := by
  decide

/-- 4 mei op Hemelvaartsdag: om 19.30 uur dicht, hoewel Hemelvaartsdag zelf tot 20.00 uur
vrijgesteld is. -/
example : art2_magOpenZonderOntheffing
    { zondag := false, feestdagen := [.hemelvaartsdag, .vierMei], minuut := 19 * 60 + 30 } =
      false := by decide
example : art2_magOpenZonderOntheffing
    { zondag := false, feestdagen := [.hemelvaartsdag], minuut := 19 * 60 + 30 } = true := by
  decide

/-- Gewone werkdag 21.30 uur: open (de wet verbiedt pas na 22 uur); 23.00 uur: dicht, en daar
helpt de vrijstelling niet. -/
example : art2_magOpenZonderOntheffing { zondag := false, minuut := 21 * 60 + 30 } = true := by
  decide
example : art2_magOpenZonderOntheffing { zondag := false, minuut := 23 * 60 } = false := by
  decide

end Wetgeving.WinkeltijdenNissewaard
