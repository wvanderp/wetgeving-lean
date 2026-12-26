import Wetgeving.Europa.Procedureverordening.H03.Duur
import Wetgeving.Europa.Procedureverordening.H05.Beroep
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Overgangsrecht2026

/-!
# Vreemdelingenwet 2000, art. 69, 80, 82 en 83ba–83bc: beroep in asielzaken

Bron: BWBR0011823, toestand 17 december 2026 (Stb. 2026, 127). <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

Voor een aanvraag van vóór 12 juni 2026 blijven de oude regels gelden over de beroepstermijn, de schorsende werking, de toetsing en de uitspraaktermijn (art.
IX lid 6 onder e–h van Stb. 2026, 127). Die oude regels staan hier niet.
-/

namespace Wetgeving.Vreemdelingenwet2000

open Procedureverordening (NietOntvankelijk Behandeling Termijn)

/-- De uitkomsten van een asielzaak waar art. 69, 80 en 82 naar kijken. -/
@[artikel "69" 2]
inductive Asielbesluit where
  /-- Art. 30: een andere lidstaat is verantwoordelijk. -/
  | nietInBehandeling
  /-- Art. 30a. -/
  | nietOntvankelijk (grond : NietOntvankelijk)
  /-- Art. 30b: kan alleen als zich een geval van art. 42 lid 1 of 3 van de verordening voordoet (lid 1), of na een intrekking (lid 2). -/
  | kennelijkOngegrond
  /-- Art. 30c lid 1 onder b: impliciet ingetrokken. -/
  | buitenBehandelingImpliciet
  /-- Art. 30c lid 1 onder a: door de vreemdeling zelf ingetrokken. -/
  | buitenBehandelingExpliciet
  /-- Art. 31. `versneld`: er deed zich wel een geval van art. 42 voor, maar de minister koos niet voor art. 30b. -/
  | ongegrond (versneld : Bool)
  /-- Art. 29a: wel subsidiaire bescherming, geen vluchtelingenstatus. -/
  | alleenSubsidiair
  /-- Art. 32. -/
  | ingetrokken
  /-- Art. 32 lid 6: afsluiting volgens art. 66 lid 6 van de verordening. -/
  | afgesloten
  deriving DecidableEq, Repr

/-- Art. 80: hiertegen kan geen beroep worden ingesteld. -/
@[artikel "80"]
def art80_geenBeroep (b : Asielbesluit) : Bool := b == .afgesloten || b == .buitenBehandelingExpliciet

/-- Art. 69 lid 2: de beroepstermijn in weken; `none`: geen beroep. Bij een expliciete intrekking is er wel een week voor het terugkeerbesluit dat erbij hoort
(lid 2 onder a 5°). -/
@[artikel "69" 2]
def art69_lid2_weken (b : Asielbesluit) : Option Nat :=
  if art80_geenBeroep b then none else match b with
    | .ongegrond _ | .alleenSubsidiair | .ingetrokken => some 2
    | _ => some 1

/-- Art. 69 lid 1: in andere vreemdelingenzaken vier weken voor bezwaar en beroep. -/
@[artikel "69" 1]
def art69_lid1_termijn : AlgemeneTermijnenwet.Termijnduur := .weken 4

/-- Art. 69 lid 1 wijkt af van de zes weken van art. 6:7 Awb. In asielzaken is het nog korter. -/
theorem art69_korterDanAwb (b : Asielbesluit) (n : Nat) (h : art69_lid2_weken b = some n) :
    art69_lid1_termijn = .weken 4 ∧ Awb.art6_7_termijn = .weken 6 ∧ n < 4 := by
  refine ⟨rfl, rfl, ?_⟩
  cases b <;> simp [art69_lid2_weken, art80_geenBeroep] at h <;> omega

/-- Hoe art. 67 en 68 van de verordening dit besluit noemen. `none`: zij noemen het niet; een Dublinbesluit staat in de Asiel- en migratiebeheerverordening. -/
def Asielbesluit.volgensVerordening (grensprocedure openbareOrde : Bool) : Asielbesluit → Option Procedureverordening.Beslissing
  | .nietOntvankelijk g => some (.nietOntvankelijk g grensprocedure)
  | .kennelijkOngegrond => some (.ongegrond true grensprocedure)
  | .buitenBehandelingImpliciet => some .implicietIngetrokken
  | .ongegrond versneld => some (.ongegrond versneld grensprocedure)
  | .ingetrokken => some (.intrekking openbareOrde)
  | .nietInBehandeling | .buitenBehandelingExpliciet | .alleenSubsidiair | .afgesloten => none

vereist AsielEnMigratiebeheerverordening art "43" voor Asielbesluit.volgensVerordening omdat "beroep tegen een overdrachtsbesluit"

/-- Bijna overal blijft art. 69 binnen de grenzen van art. 67 lid 7 van de verordening. -/
theorem art69_binnenVerordening (b : Asielbesluit) (g o : Bool) (v : Procedureverordening.Beslissing) (n : Nat)
    (hv : b.volgensVerordening g o = some v) (hn : art69_lid2_weken b = some n) (hb : b ≠ .ongegrond true) :
    Procedureverordening.art67_lid7_toegestaan v.korteBeroepstermijn n = true := by
  cases b with
  | ongegrond x => cases x <;> simp_all [Asielbesluit.volgensVerordening, art69_lid2_weken, art80_geenBeroep] <;> subst hv hn <;> rfl
  | _ => simp_all [Asielbesluit.volgensVerordening, art69_lid2_weken, art80_geenBeroep] <;> subst hv hn <;> rfl

/-- **In één geval is de Nederlandse termijn te lang.** Wijst de minister een versnelde zaak af als ongegrond (art. 31) en niet als *kennelijk* ongegrond
(art. 30b, een bevoegdheid), dan geeft art. 69 lid 2 onder b twee weken. De verordening staat dan hooguit tien dagen toe, omdat zich een geval van art. 42
voordoet (art. 67 lid 7 onder a). -/
theorem art69_versneldOngegrond_teLang (g o : Bool) :
    art69_lid2_weken (.ongegrond true) = some 2 ∧
    ((Asielbesluit.ongegrond true).volgensVerordening g o).map (·.korteBeroepstermijn) = some true ∧
    Procedureverordening.art67_lid7_toegestaan true 2 = false := ⟨rfl, rfl, rfl⟩

/-- Art. 82 lid 1 en 2 onder a: het besluit werkt nog niet zolang beroep openstaat of loopt, behalve in de gevallen van art. 68 lid 3 van de verordening. -/
@[artikel "82" 1, artikel "82" 2]
def art82_opgeschort (b : Procedureverordening.Beslissing) (nietBegeleideMinderjarige beroepOpen : Bool) : Bool :=
  beroepOpen && !b.zonderBlijfrecht nietBegeleideMinderjarige

/-- **Schorsing en blijfrecht vallen samen**: de wet schort het besluit op precies als de verordening zonder tussenkomst van de rechter een recht geeft om te
blijven. -/
theorem art82_volgtVerordening (b : Procedureverordening.Beslissing) (m o : Bool) :
    art82_opgeschort b m o = Procedureverordening.art68_magBlijven b m o false := by
  simp [art82_opgeschort, Procedureverordening.art68_magBlijven]

/-! ## De rechter -/

/-- Art. 83ba: de rechter doet binnen een maand uitspraak op een verzoek om de overdracht op te schorten. Wijst hij dat toe, dan streeft de rechtbank ernaar ook
de hoofdzaak binnen een maand te beslissen. Dit geeft de laatste dag voor beide. -/
@[artikel "83ba" 1, artikel "83ba" 2]
def art83ba_uiterlijk (verzoekOntvangen : Dag) (toegewezenOp : Option Dag) : Dag × Option Dag :=
  (Kalender.maandenLater verzoekOntvangen 1, toegewezenOp.map (Kalender.maandenLater · 1))

/-- Zonder toegewezen verzoek geldt de maand voor de hoofdzaak niet; dan blijft art. 83b van toepassing. -/
theorem art83ba_alleenNaToewijzing (d : Dag) : (art83ba_uiterlijk d none).2 = none := rfl

/-- Art. 83bb: een opname van het persoonlijk onderhoud en een schriftelijke weergave zijn allebei toegelaten als bewijs. -/
@[artikel "83bb"]
def art83bb_toegelaten (opname schriftelijkeWeergave : Bool) : Bool := opname || schriftelijkeWeergave

/-- De rechtbank mag een opname niet weigeren omdat er ook een verslag is, en andersom. -/
theorem art83bb_eenIsGenoeg (x : Bool) : art83bb_toegelaten true x = true ∧ art83bb_toegelaten x true = true := by cases x <;> exact ⟨rfl, rfl⟩

/-- Art. 83bc: hoe lang de rechtbank de minister na vernietiging ten hoogste geeft voor een nieuw besluit. -/
@[artikel "83bc"]
def art83bc_hoogstens : Behandeling → Termijn
  | .ontvankelijkheid | .laatNaTerugkeerbesluit => .weken 6
  | .versneld => .weken 10
  | .gewoon => .maanden 5

/-- Het dictum na vernietiging, met de termijn van art. 83bc in dagen. -/
@[artikel "83bc"]
def art83bc_dictum (b : Behandeling) (uitspraak : Dag) (termijn : Nat) : Option Awb.Dictum :=
  if uitspraak + termijn ≤ (art83bc_hoogstens b).laatsteDag uitspraak then
    some { uitspraak := .gegrond, vernietigd := true, daarna := .opdracht false (some termijn), lid3NietMogelijk := true }
  else none

/-- Een opdracht binnen art. 83bc is er een die art. 8:72 Awb toestaat. -/
theorem art83bc_volgensAwb (b : Behandeling) (u : Dag) (t : Nat) (d : Awb.Dictum) (h : art83bc_dictum b u t = some d) : d.mogelijk = true := by
  unfold art83bc_dictum at h
  split at h
  · cases h; rfl
  · cases h

/-- Hoeveel dagen een termijn ten minste en ten hoogste duurt, het weekend aan het einde niet meegerekend. Een maand heeft 28 tot 31 dagen. Bij werkdagen is
de bovengrens niet te geven zonder kalender. -/
def dagenTussen : Termijn → Nat × Option Nat
  | .dagen n => (n, some n)
  | .weken n => (weken n, some (weken n))
  | .maanden n => (28 * n, some (31 * n))
  | .werkdagen n => (n, none)

/-- Art. 35 lid 8 van de verordening: de termijn na een vernietiging moet korter zijn dan die voor de eerste beslissing. Voor drie van de vier behandelingen is dat
zo, ongeacht de maand. -/
theorem art83bc_korterDanArt35 (b : Behandeling) (h : b ≠ .laatNaTerugkeerbesluit) :
    (dagenTussen (art83bc_hoogstens b)).2.any (· < (dagenTussen b.termijn).1) = true := by
  cases b <;> first | rfl | exact absurd rfl h

set_option maxRecDepth 8000 in
/-- **Bij een laat verzoek na een terugkeerbesluit is de tweede termijn langer dan de eerste.** Daarvoor geldt niet twee maanden maar tien werkdagen (art. 35 lid 1,
tweede alinea). Art. 83bc onder a noemt heel lid 1 en geeft zes weken. Vanaf 1 oktober 2026 gerekend is dat 12 november tegen 15 oktober. Art. 35 lid 8 eist het
omgekeerde. De rechtbank kan het oplossen door korter te geven: zes weken is een maximum. -/
theorem art83bc_laatVerzoek_langer :
    Kalender.datumVan ((art83bc_hoogstens .laatNaTerugkeerbesluit).laatsteDag (Datum.nr ⟨2026, 10, 1⟩)) = ⟨2026, 11, 12⟩ ∧
    Kalender.datumVan (Procedureverordening.art35_uiterlijk .laatNaTerugkeerbesluit (Datum.nr ⟨2026, 10, 1⟩)) = ⟨2026, 10, 15⟩ := by decide

end Wetgeving.Vreemdelingenwet2000
