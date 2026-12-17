import ApvNissewaard.H5.Snuffelmarkten
import ApvNissewaard.H5.Collecteren
import wetgeving.Wegenverkeerswet1994.H02.Verkeersgedrag

/-!
# Hoofdstuk 5, afdeling 3 — Venten (art. 5:14 – 5:15)

Brontekst: `bron/tekst/H5.md`. Art. 5:16 is vervallen.

Verwijzingen gecontroleerd:
* 5:14 lid 2 onder b → art. 5:22: kwalificeer de markt los van de handeling van de handelaar.
* 5:14 lid 2 onder c → art. 5:17 (standplaats): bestaat en de uitzondering heeft wel effect
  (`art5_14_lid2c_standplaats_nodig`).
* 5:15 lid 3 onder a → artikel 5 Wegenverkeerswet 1994 (algemeen verbod gevaar/hinder op de
  weg veroorzaken): extern, niet geformaliseerd.
-/

namespace Apv.H5

open Apv

/-! ## APV 5:14 Definitie -/

/-- APV 5:14 lid 1: de kern van "venten": "het in de uitoefening van de ambulante handel te koop
aanbieden, verkopen of afleveren van goederen dan wel diensten aan te bieden op een openbare en
in de open lucht gelegen plaats of aan huis". -/
def art5_14_lid1_kern (a : Verkoopactiviteit) : Bool :=
  a.aanbieden && a.ambulanteHandel &&
    (decide (a.ligging = .openbaarOpenLucht) || decide (a.ligging = .aanHuis))

/-- APV 5:14 lid 1 en 2: is de activiteit venten? Uitgezonderd: winkelbezorging (lid 2 onder a),
Gemeentewet-markten en snuffelmarkten (lid 2 onder b), standplaatsen (lid 2 onder c). -/
def art5_14_venten (a : Verkoopactiviteit) : Bool :=
  art5_14_lid1_kern a && !a.winkelbezorging && !a.opGemeentewetMarkt &&
    !a.opSnuffelmarkt && !art5_17_standplaats a

/-- De standplaats-uitzondering (lid 2 onder c) heeft wél effect: een ambulante handelaar met
een kraam op een vaste openbare plek valt onder lid 1 én is een standplaats. -/
theorem art5_14_lid2c_standplaats_nodig :
    art5_14_lid1_kern art5_17_voorbeeldViskraam = true ∧
    art5_14_venten art5_17_voorbeeldViskraam = false := by decide

/-- Een ijscoman die met zijn kar door de straten trekt (geen vaste plaats) vent wel. -/
def art5_14_voorbeeldIjscoman : Verkoopactiviteit :=
  { art5_17_voorbeeldViskraam with vastePlaats := false }

example : art5_14_venten art5_14_voorbeeldIjscoman = true := by decide

/-! ## APV 5:15 Ventverbod -/

/-- APV 5:15 lid 1: "tussen 20.00 uur en 08.00 uur". Het interval loopt over middernacht:
`[20.00, 24.00) ∪ [00.00, 08.00)`. -/
def art5_15_lid1_verbodenTijd (t : Moment) : Prop :=
  tussenCyclisch (hm 20 0) (hm 8 0) t.minuut

instance : DecidablePred art5_15_lid1_verbodenTijd := fun t => by
  unfold art5_15_lid1_verbodenTijd; infer_instance

/-- Feiten bij APV 5:15. -/
structure Art5_15_Situatie where
  activiteit : Verkoopactiviteit
  moment : Moment
  /-- Lid 2: ontheffing van het college. -/
  ontheffing : Bool
  /-- Lid 3 onder a: situatie voorzien door art. 5 Wegenverkeerswet 1994. -/
  wvw5 : Bool
  /-- Lid 3 onder b: venten met gedrukte of geschreven stukken waarin gedachten en gevoelens
  worden geopenbaard. -/
  gedrukteStukken : Bool

/-- APV 5:15 lid 2. -/
def art5_15_lid2_ontheffingsorgaan : Bestuursorgaan := .college

/-- APV 5:15: overtreding van het ventverbod. -/
def art5_15_overtreding (s : Art5_15_Situatie) : Bool :=
  art5_14_venten s.activiteit && decide (art5_15_lid1_verbodenTijd s.moment) &&
    !s.ontheffing && !s.wvw5 && !s.gedrukteStukken

/-- APV 5:15 lid 3 onder a met art. 5 Wvw 1994: wie 's avonds op de rijbaan vent en daarmee het
verkeer kan hinderen, valt onder art. 5 en dus niet onder het ventverbod. -/
theorem art5_15_lid3a_art5 (s : Art5_15_Situatie) (g : Wetgeving.Wegenverkeerswet1994.Art5_Gedraging)
    (hs : s.wvw5 = Wetgeving.Wegenverkeerswet1994.art5_verboden g)
    (hg : Wetgeving.Wegenverkeerswet1994.art5_verboden g = true) :
    art5_15_overtreding s = false := by
  simp [art5_15_overtreding, hs, hg]

/-- Het ventverbod in gewone getallen: verboden precies buiten `[08.00, 20.00)`. -/
theorem art5_15_lid1_buiten_dagvenster (t : Moment) :
    art5_15_lid1_verbodenTijd t ↔ ¬ (480 ≤ t.minuut ∧ t.minuut < 1200) := by
  simp only [art5_15_lid1_verbodenTijd, tussenCyclisch, hm]
  simp only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceLeDiff, ite_false]
  omega

/-- Het letterlijk toepassen van het gewone `tussen` op "tussen 20.00 en 08.00 uur" zou het
verbod nooit laten gelden; de cyclische lezing is dus nodig. -/
theorem art5_15_gewoon_tussen_leeg (t : Moment) : ¬ tussen (hm 20 0) (hm 8 0) t.minuut :=
  tussen_leeg_als_omgekeerd (by decide) _

/-- Grenzen (halfopen lezing): om 20.00 uur geldt het verbod, om 08.00 uur niet meer, om
07.59 uur nog wel. -/
example : art5_15_lid1_verbodenTijd ⟨.maandag, hm 20 0, by decide⟩ := by decide
example : ¬ art5_15_lid1_verbodenTijd ⟨.maandag, hm 8 0, by decide⟩ := by decide
example : art5_15_lid1_verbodenTijd ⟨.maandag, hm 7 59, by decide⟩ := by decide
example : art5_15_lid1_verbodenTijd ⟨.zondag, hm 0 0, by decide⟩ := by decide

/-- De ijscoman om 21.00 uur zonder ontheffing overtreedt het verbod; met ontheffing niet. -/
example : art5_15_overtreding
    ⟨art5_14_voorbeeldIjscoman, ⟨.vrijdag, hm 21 0, by decide⟩, false, false, false⟩ = true := by
  decide
example : art5_15_overtreding
    ⟨art5_14_voorbeeldIjscoman, ⟨.vrijdag, hm 21 0, by decide⟩, true, false, false⟩ = false := by
  decide

/-! ## Samenhang venten (5:15) en collecteren (5:13) -/

/-- Tussen 20.00 en 21.00 uur (ma–za) laat 5:13 lid 4 onder a inzamelen toe, terwijl venten
dan al verboden is. Een inzameling waarbij goederen worden aangeboden (5:13 lid 2, bijv. loten
of kaarten verkopen voor een goed doel) kan, als zij ook "ambulante handel" is, onder beide
artikelen vallen. -/
theorem art5_13_art5_15_venster_overlap :
    ∃ t : Moment, art5_13_lid4a_toegestaneTijd t = true ∧ art5_15_lid1_verbodenTijd t :=
  ⟨⟨.maandag, hm 20 30, by decide⟩, by decide, by decide⟩

/-- Omgekeerd: binnen het collectevenster van 5:13 is venten alleen verboden in het uur
20.00–21.00. -/
theorem art5_13_art5_15_overlap_precies (t : Moment)
    (h13 : art5_13_lid4a_toegestaneTijd t = true) (h15 : art5_15_lid1_verbodenTijd t) :
    1200 ≤ t.minuut ∧ t.minuut < 1260 := by
  have hd : t.dag ≠ .zondag := by
    intro hz; rw [art5_13_lid4a_nooit_zondag t hz] at h13; cases h13
  rw [art5_13_lid4a_venster t hd] at h13
  rw [art5_15_lid1_buiten_dagvenster] at h15
  omega

end Apv.H5
