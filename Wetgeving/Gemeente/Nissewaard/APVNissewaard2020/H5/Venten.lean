import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Snuffelmarkten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Standplaatsen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Collecteren
import Wetgeving.Rijk.Wegenverkeerswet1994.H02.Verkeersgedrag

/-!
# Hoofdstuk 5, afdeling 3 — Venten (art. 5:14 – 5:15)

Brontekst: `bron/tekst/H5.md`. Art. 5:16 is vervallen.

Verwijzingen gecontroleerd:
* 5:14 lid 2 onder b → art. 5:22: `art5_22_snuffelmarkt` op de markt waar wordt gehandeld.
* 5:14 lid 2 onder c → art. 5:17 (standplaats): bestaat en de uitzondering heeft wel effect
  (`art5_14_lid2c_standplaats_nodig`).
* 5:15 lid 3 onder a → artikel 5 Wegenverkeerswet 1994 (algemeen verbod gevaar/hinder op de
  weg veroorzaken): `art5_verboden` beslist (`art5_15_wijkt_voor_wvw5`).
* 5:14 lid 2 onder a → winkel in de Winkeltijdenwet: `Winkeltijdenwet.bezorgingVanuitWinkel`.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-! ## APV 5:14 Definitie -/

/-- APV 5:14 lid 1: de kern van "venten": "het in de uitoefening van de ambulante handel te koop
aanbieden, verkopen of afleveren van goederen dan wel diensten aan te bieden op een openbare en
in de open lucht gelegen plaats of aan huis". -/
@[artikel "5:14" 1]
def art5_14_lid1_kern (a : Verkoopactiviteit) : Bool :=
  a.aanbieden && a.ambulanteHandel &&
    (decide (a.ligging = .openbaarOpenLucht) || decide (a.ligging = .aanHuis))

/-- APV 5:14 lid 1 en 2: is de activiteit venten? Uitgezonderd: winkelbezorging (lid 2 onder a),
Gemeentewet-markten en snuffelmarkten (lid 2 onder b), standplaatsen (lid 2 onder c). -/
@[artikel "5:14"]
def art5_14_venten (a : Verkoopactiviteit) : Bool :=
  art5_14_lid1_kern a && !a.winkelbezorging && !a.opGemeentewetMarkt &&
    !a.opSnuffelmarkt && !art5_17_standplaats a

/-- De standplaats-uitzondering (lid 2 onder c) heeft wél effect: een ambulante handelaar met
een kraam op een vaste openbare plek valt onder lid 1 én is een standplaats. -/
theorem art5_14_lid2c_standplaats_nodig :
    art5_14_lid1_kern art5_17_voorbeeldViskraam = true ∧
    art5_14_venten art5_17_voorbeeldViskraam = false := by decide

/-- Een ijscoman die met zijn kar door de straten trekt (geen vaste plaats) vent wel. -/
@[artikel "5:14"]
def art5_14_voorbeeldIjscoman : Verkoopactiviteit :=
  { art5_17_voorbeeldViskraam with vastePlaats := false }

example : art5_14_venten art5_14_voorbeeldIjscoman = true := by decide

/-- **Bevinding:** de uitzondering voor snuffelmarkten (lid 2 onder b) heeft geen effect. Wie in een
gebouw staat, valt al buiten lid 1: dat vraagt de open lucht of "aan huis". -/
theorem art5_14_lid2b_snuffelmarkt_overbodig (a : Verkoopactiviteit)
    (h : a.ligging = .publiekGebouw) : art5_14_lid1_kern a = false := by
  simp [art5_14_lid1_kern, h]

/-- Een visboer die op de Breedstraat rondloopt vent, behalve tijdens de weekmarkt op woensdag. -/
example :
    let a (t : Moment) : Verkoopactiviteit :=
      { art5_14_voorbeeldIjscoman with
        dag := t.datum
        gebeurtenis := some (marktZonderVermaak
          { collegemarkt := some (.weekmarkt .breedstraat t {}) }) }
    art5_14_venten (a (.op ⟨2024, 2, 7⟩ 12 0)) = false ∧
      art5_14_venten (a (.op ⟨2024, 2, 9⟩ 12 0)) = true := by
  decide +kernel

/-- Aan huis bezorgen vanuit een winkel is geen venten. Vanuit een magazijn dat niet voor het
publiek toegankelijk is (een webwinkel) wel, als het ambulante handel is. -/
example :
    let a (r : Wetgeving.Winkeltijdenwet.Ruimte) : Verkoopactiviteit :=
      { ambulanteHandel := true, ligging := .aanHuis, vastePlaats := false
        fysiekeMiddelen := false, dag := voorbeelddag, bezorging := some { herkomst := r } }
    art5_14_venten (a ⟨true, true, true⟩) = false ∧
      art5_14_venten (a ⟨false, true, true⟩) = true := by decide

/-! ## APV 5:15 Ventverbod -/

/-- APV 5:15 lid 1: "tussen 20.00 uur en 08.00 uur". Het interval loopt over middernacht:
`[20.00, 24.00) ∪ [00.00, 08.00)`. -/
@[artikel "5:15" 1]
def art5_15_lid1_verbodenTijd (t : Moment) : Prop :=
  tussenCyclisch (hm 20 0) (hm 8 0) t.minuut

instance : DecidablePred art5_15_lid1_verbodenTijd := fun t => by
  unfold art5_15_lid1_verbodenTijd; infer_instance

/-- Feiten bij APV 5:15. -/
@[artikel "5:15"]
structure Art5_15_Situatie where
  activiteit : Verkoopactiviteit
  moment : Moment
  /-- Lid 2: ontheffing van het college. -/
  ontheffing : Bool := false
  /-- Lid 3 onder a: de plek en het (mogelijke) gevaar of de (mogelijke) hinder voor het verkeer,
  voor art. 5 Wegenverkeerswet 1994. -/
  verkeer : Wetgeving.Wegenverkeerswet1994.Art5_Gedraging
  /-- Lid 3 onder b: venten met gedrukte of geschreven stukken waarin gedachten en gevoelens
  worden geopenbaard. -/
  gedrukteStukken : Bool := false

/-- APV 5:15 zwijgt over paragraaf 4.1.3.3 Awb. -/
@[artikel "5:15"]
def art5_15_fictie := fictieBijZwijgen

/-- APV 5:15 lid 2. -/
@[artikel "5:15" 2]
def art5_15_lid2_ontheffingsorgaan : Bestuursorgaan := .college

/-- APV 5:15: overtreding van het ventverbod. -/
@[artikel "5:15"]
def art5_15_overtreding (s : Art5_15_Situatie) : Bool :=
  art5_14_venten s.activiteit && decide (art5_15_lid1_verbodenTijd s.moment) &&
    !s.ontheffing && !Wetgeving.Wegenverkeerswet1994.art5_verboden s.verkeer && !s.gedrukteStukken

/-- APV 5:15 lid 3 onder a: het verbod geldt niet in situaties waarin art. 5 Wvw 1994 voorziet, dus
waarin het venten gevaar of hinder op de weg geeft of kan geven. -/
theorem art5_15_wijkt_voor_wvw5 (s : Art5_15_Situatie)
    (h : Wetgeving.Wegenverkeerswet1994.art5_verboden s.verkeer = true) :
    art5_15_overtreding s = false := by
  simp [art5_15_overtreding, h]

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
example : art5_15_lid1_verbodenTijd (.inPeilweek .maandag 20 0) := by decide
example : ¬ art5_15_lid1_verbodenTijd (.inPeilweek .maandag 8 0) := by decide
example : art5_15_lid1_verbodenTijd (.inPeilweek .maandag 7 59) := by decide
example : art5_15_lid1_verbodenTijd (.inPeilweek .zondag 0 0) := by decide

/-- De ijscoman op een plein, om 21.00 uur zonder ontheffing en zonder verkeer te hinderen. -/
@[artikel "5:15"]
def art5_15_voorbeeldIjscoman : Art5_15_Situatie :=
  { activiteit := art5_14_voorbeeldIjscoman, moment := .inPeilweek .vrijdag 21 0
    verkeer := { plaats := {} } }

/-- Hij overtreedt het verbod; met ontheffing niet. Staat hij op de rijbaan en kan hij het verkeer
hinderen, dan geldt niet de APV maar art. 5 Wvw 1994. -/
example :
    let s := art5_15_voorbeeldIjscoman
    let straat : Wetgeving.Wegenverkeerswet1994.Wegvak :=
      { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true }
    art5_15_overtreding s = true ∧
    art5_15_overtreding { s with ontheffing := true } = false ∧
    art5_15_overtreding { s with verkeer := { plaats := straat } } = true ∧
    art5_15_overtreding
      { s with verkeer := { plaats := straat, hinderVoorHetVerkeer := .mogelijk } } = false := by
  decide

/-! ## Samenhang venten (5:15) en collecteren (5:13) -/

/-- Tussen 20.00 en 21.00 uur (ma–za) laat 5:13 lid 4 onder a inzamelen toe, terwijl venten
dan al verboden is. Een inzameling waarbij goederen worden aangeboden (5:13 lid 2, bijv. loten
of kaarten verkopen voor een goed doel) kan, als zij ook "ambulante handel" is, onder beide
artikelen vallen. -/
theorem art5_13_art5_15_venster_overlap :
    ∃ t : Moment, art5_13_lid4a_toegestaneTijd t = true ∧ art5_15_lid1_verbodenTijd t :=
  ⟨(.inPeilweek .maandag 20 30), by decide, by decide⟩

/-- Omgekeerd: binnen het collectevenster van 5:13 is venten alleen verboden in het uur
20.00–21.00. -/
theorem art5_13_art5_15_overlap_precies (t : Moment)
    (h13 : art5_13_lid4a_toegestaneTijd t = true) (h15 : art5_15_lid1_verbodenTijd t) :
    1200 ≤ t.minuut ∧ t.minuut < 1260 := by
  have hd : t.weekdag ≠ .zondag := by
    intro hz; rw [art5_13_lid4a_nooit_zondag t hz] at h13; cases h13
  rw [art5_13_lid4a_venster t hd] at h13
  rw [art5_15_lid1_buiten_dagvenster] at h15
  omega

end Wetgeving.APVNissewaard2020.H5
