import ApvNissewaard.Basis.Besluit
import ApvNissewaard.H1.Definities
import ApvNissewaard.H1.Vergunning
import wetgeving.AlgemeneWetBestuursrecht
import wetgeving.Gemeentewet.H08.AlgemeneBepalingen

/-!
# Hoofdstuk 1 — Algemene bepalingen

Brontekst: `bron/tekst/H1.md`.

* 1:1 Definities: `H1/Definities.lean`.
* 1:2 Beslistermijn en 1:8 Weigeringsgronden: dit bestand (de aanvraag).
* 1:3 is vervallen; hieruit volgt geen regel.
* 1:4 t/m 1:7: `H1/Vergunning.lean` (de verleende vergunning).
* Samenhang tussen de artikelen: onderaan dit bestand.

Dit bestand importeert de andere H1-bestanden, zodat `import ApvNissewaard.H1.Algemeen`
het hele hoofdstuk binnenhaalt.
-/

namespace Apv.H1

open Wetgeving

open Apv

/-! ## APV 1:2 Beslistermijn -/

/-- APV 1:2 lid 3: het artikel geldt niet voor een aanvraag om een omgevingsvergunning. -/
def art1_2_vanToepassing (a : Aanvraag) : Bool :=
  geenOmgevingsvergunning a.soort

/-- Verdaging van de beslistermijn (APV 1:2 lid 2): ten hoogste acht weken. -/
structure Verdaging where
  dagen : Nat
  maximaal : dagen ≤ weken 8

def geenVerdaging : Verdaging := ⟨0, by decide⟩

/-- APV 1:2 lid 1 + 2: de uiterste beslisdatum, of `none` als het artikel niet geldt (lid 3).
De APV-termijn is acht weken na ontvangst, plus een eventuele verdaging.
Zie `art1_2_uitersteBeslisdatumMetOpschorting` voor toepassing van Awb 4:15. -/
def art1_2_uitersteBeslisdatum (a : Aanvraag) (v : Verdaging := geenVerdaging) : Option Dag :=
  if art1_2_vanToepassing a then some (a.ontvangen + weken 8 + v.dagen) else none

/-- APV 1:2 lid 1 en 2: het bevoegde orgaan beslist binnen de toepasselijke APV-termijn.
Welk orgaan bevoegd is, volgt uit het vergunningstelsel voor de aangevraagde activiteit. -/
def art1_2_tijdigBesluit (a : Aanvraag) (v : Verdaging) (bevoegd beslisser : Bestuursorgaan)
    (beslisdatum : Dag) : Prop :=
  beslisser = bevoegd ∧ a.ontvangen ≤ beslisdatum ∧
    ∃ uiterste, art1_2_uitersteBeslisdatum a v = some uiterste ∧ beslisdatum ≤ uiterste

/-- APV 1:2 en Awb 4:15: de uiterste beslisdatum, voor zover die op de peildag
is bereikt. De aanroeper kan de einddag volgens de Algemene termijnenwet corrigeren. -/
def art1_2_uitersteBeslisdatumMetOpschorting (a : Aanvraag) (v : Verdaging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag)
    (corrigeerEinddag : Dag → Dag := id) : Option Dag := do
  let zonderOpschorting ← art1_2_uitersteBeslisdatum a v
  let einddag ← Awb.art4_15_einddag a.ontvangen (zonderOpschorting - a.ontvangen)
    opschortingen peildag
  let uiterste := corrigeerEinddag einddag
  if uiterste ≤ peildag then some uiterste else none

/-- APV 1:2 en Awb 4:15, 4:20a en 4:20b: de uitkomst als het bijzondere
APV-artikel § 4.1.3.3 van toepassing verklaart en er geen tijdig bekendgemaakt besluit is. -/
def art1_2_beschikkingVanRechtswege (a : Aanvraag) (v : Verdaging)
    (opschortingen : List Awb.Opschorting) (fictieVanToepassing : Bool)
    (peildag : Dag) (bekendgemaakt : Option Dag)
    (corrigeerEinddag : Dag → Dag := id) : Option Awb.BeschikkingVanRechtswege := do
  let uiterste ← art1_2_uitersteBeslisdatumMetOpschorting a v opschortingen peildag corrigeerEinddag
  Awb.art4_20b_beschikking fictieVanToepassing uiterste peildag bekendgemaakt

/-- Gevolg van APV 1:2: zonder opschorting en kalendercorrectie bedraagt de berekende
APV-termijn hoogstens 16 weken na ontvangst. -/
theorem art1_2_hoogstens_zestien_weken (a : Aanvraag) (v : Verdaging) (d : Dag)
    (h : art1_2_uitersteBeslisdatum a v = some d) : d ≤ a.ontvangen + weken 16 := by
  unfold art1_2_uitersteBeslisdatum at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have := v.maximaal
    simp only [weken] at *
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by omega) _
  · cases h

/-- Art. 145 Gemeentewet: de Algemene termijnenwet geldt voor de termijn van APV 1:2 lid 1 en
voor een verdaging van ten hoogste acht weken (lid 2); de APV bepaalt niet anders. Interpretatie:
de beslistermijn en de verdaging zijn elk een termijn van ten hoogste twaalf weken in de zin van
art. 4 onder a Atw. Telt men ze op (zestien weken), dan valt de verlengde termijn buiten de Atw. -/
theorem art1_2_atw (v : Verdaging) :
    Wetgeving.Gemeentewet.art145_atwVanToepassing false (.weken 8) .overig = true ∧
    Wetgeving.Gemeentewet.art145_atwVanToepassing false (.dagen v.dagen) .overig = true ∧
    Wetgeving.Gemeentewet.art145_atwVanToepassing false (.weken 16) .overig = false := by
  have := v.maximaal
  simp only [weken] at this
  refine ⟨by decide, ?_, by decide⟩
  simp [Wetgeving.Gemeentewet.art145_atwVanToepassing, Wetgeving.AlgemeneTermijnenwet.art4_uitgesloten,
    Wetgeving.AlgemeneTermijnenwet.art4_a_uitgeslotenDuur]
  omega

/-- Gevolg van APV 1:2 lid 3: voor een omgevingsvergunning geeft het artikel geen termijn. -/
theorem art1_2_niet_voor_omgevingsvergunning (a : Aanvraag) (v : Verdaging)
    (h : a.soort = .omgevingsvergunning) : art1_2_uitersteBeslisdatum a v = none := by
  simp [art1_2_uitersteBeslisdatum, art1_2_vanToepassing, geenOmgevingsvergunning, h]

/-! ## APV 1:8 Weigeringsgronden -/

/-- APV 1:8 lid 1: de belangen waarin "in ieder geval" geweigerd kan worden. -/
inductive Belang where
  | openbareOrde
  | openbareVeiligheid
  | volksgezondheid
  | milieu
  deriving DecidableEq, Repr

/-- Feiten die de APV niet zelf bepaalt (open normen). Het bestuursorgaan stelt ze vast,
en uiteindelijk de rechter. In Lean zijn het parameters, geen definities. -/
structure Art1_8_Oordeel where
  /-- Weigeren dient het genoemde belang (lid 1). -/
  weigeringDient : Belang → Prop
  /-- Een behoorlijke behandeling van de aanvraag is nog mogelijk (lid 2). -/
  behoorlijkeBehandelingMogelijk : Prop
  /-- De korte tijd sinds indiening verhindert een behoorlijke behandeling (lid 2). -/
  teLateIndieningIsOorzaak : Prop

/-- APV 1:8 lid 2: de indieningsdatum telt. Zonder aparte datum gebruiken we de
ontvangstdatum als indieningsdatum; zie de bevindingen. -/
def art1_8_indieningsdatum (a : Aanvraag) : Dag := a.ingediend.getD a.ontvangen

/-- Waarom een vergunning of ontheffing op grond van APV 1:8 geweigerd mag worden. -/
inductive Art1_8_Grond (a : Aanvraag) (o : Art1_8_Oordeel) : Prop where
  /-- Lid 1: weigeren in het belang van een van de genoemde belangen. -/
  | belang (b : Belang) (h : o.weigeringDient b) : Art1_8_Grond a o
  /-- Lid 2: ingediend minder dan drie weken vóór de beoogde datum **en** daardoor is
  behoorlijke behandeling niet mogelijk. -/
  | teLaat (d : Dag) (hd : a.beoogdeDatum = some d)
      (hlaat : art1_8_indieningsdatum a + weken 3 > d)
      (h : ¬ o.behoorlijkeBehandelingMogelijk) (hoorzaak : o.teLateIndieningIsOorzaak) :
      Art1_8_Grond a o

/-- Te laat indienen alleen is geen weigeringsgrond: als behoorlijke behandeling mogelijk is
en weigeren geen enkel belang dient, geeft 1:8 geen grond. -/
theorem art1_8_te_laat_alleen_onvoldoende (a : Aanvraag) (o : Art1_8_Oordeel)
    (hBeh : o.behoorlijkeBehandelingMogelijk) (hGeen : ∀ b, ¬ o.weigeringDient b) :
    ¬ Art1_8_Grond a o := by
  intro g
  cases g with
  | belang b h => exact hGeen b h
  | teLaat _ _ _ h _ => exact h hBeh

/-- APV 1:8 lid 2: een beletsel door een andere oorzaak levert deze weigeringsgrond niet op. -/
theorem art1_8_lid2_oorzaak_nodig (a : Aanvraag) (o : Art1_8_Oordeel)
    (hOorzaak : ¬ o.teLateIndieningIsOorzaak) (hGeen : ∀ b, ¬ o.weigeringDient b) :
    ¬ Art1_8_Grond a o := by
  intro g
  cases g with
  | belang b h => exact hGeen b h
  | teLaat _ _ _ _ h => exact hOorzaak h

/-
Let op: "in ieder geval" in lid 1 betekent dat de lijst niet uitputtend is. Bijzondere
artikelen (zoals 2:28b) voegen eigen gronden toe. `Art1_8_Grond` geeft daarom de
gronden van 1:8 zelf, niet alle gronden van de APV.
-/

/-! ## Samenhang tussen de artikelen van hoofdstuk 1 -/

/-- Voorbeeld APV 1:2: aanvraag ontvangen op dag 10, geen verdaging: uiterlijk dag 66 beslissen. -/
example : art1_2_uitersteBeslisdatum ⟨.vergunning, 10, none, none⟩ = some 66 := by decide

/-- APV 1:2 lid 3, 1:4 lid 3, 1:5 lid 2 en 1:6 lid 2 maken dezelfde uitzondering voor de
omgevingsvergunning (in iets andere bewoording: "aanvraag om een omgevingsvergunning" tegenover
"omgevingsvergunning"). Voor een vergunning met dezelfde soort als de aanvraag vallen ze samen. -/
theorem art1_2_uitzondering_als_art1_4_5_6 {P B : Type} (a : Aanvraag) (v : Vergunning P B)
    (h : v.soort = a.soort) :
    art1_2_vanToepassing a = art1_4_vanToepassing v ∧
    art1_4_vanToepassing v = art1_6_vanToepassing v ∧
    (art1_4_vanToepassing v = true ↔ (art1_5_persoonlijk v).isSome) := by
  refine ⟨?_, rfl, ?_⟩
  · simp [art1_2_vanToepassing, art1_4_vanToepassing, geenOmgevingsvergunning, h]
  · simp only [art1_4_vanToepassing, art1_5_persoonlijk]
    split <;> simp_all

/-- APV 1:8 kent **geen** uitzondering voor de omgevingsvergunning (anders dan 1:2, 1:4, 1:5 en
1:6). Letterlijk gelezen geeft 1:8 dus ook een weigeringsgrond voor een omgevingsvergunning.
Zie bevinding 7 in `BEVINDINGEN_H1.md`. -/
theorem art1_8_geen_uitzondering_omgevingsvergunning (a : Aanvraag) (o : Art1_8_Oordeel)
    (_ : a.soort = .omgevingsvergunning) (h : o.weigeringDient .openbareOrde) :
    Art1_8_Grond a o :=
  .belang .openbareOrde h

/-- APV 1:2 en 1:8 lid 2: wie zijn aanvraag op tijd indient (drie weken of meer vóór de beoogde
datum), zodat 1:8 lid 2 geen weigeringsgrond geeft, kan toch pas ná de beoogde datum een besluit
krijgen: de beslistermijn van 1:2 is acht weken (plus verdaging). Zie bevinding 6. -/
theorem art1_8_lid2_op_tijd_maar_besluit_na_activiteit :
    ∃ (a : Aanvraag) (d b : Dag), a.beoogdeDatum = some d ∧ art1_8_indieningsdatum a + weken 3 ≤ d ∧
      art1_2_uitersteBeslisdatum a = some b ∧ d < b :=
  ⟨⟨.vergunning, 0, some 21, none⟩, 21, 56, rfl, by decide, by decide, by decide⟩

/-- APV 1:8 lid 2 is nooit van toepassing als de aanvraag op tijd is (drie weken of meer vóór de
beoogde datum). -/
theorem art1_8_lid2_niet_bij_tijdige_aanvraag (a : Aanvraag) (o : Art1_8_Oordeel) (d : Dag)
    (hd : a.beoogdeDatum = some d) (hop : art1_8_indieningsdatum a + weken 3 ≤ d)
    (hGeen : ∀ b, ¬ o.weigeringDient b) : ¬ Art1_8_Grond a o := by
  intro g
  cases g with
  | belang b h => exact hGeen b h
  | teLaat d' hd' hlaat _ _ =>
    rw [hd] at hd'
    have hdd : d = d' := Option.some.inj hd'
    subst hdd
    exact absurd hop (Nat.not_le_of_gt hlaat)

/-- Bij latere ontvangst blijven de termijnen van 1:2 en 1:8 op hun eigen datum gebaseerd. -/
example :
    let a : Aanvraag := ⟨.vergunning, 2, some 21, some 0⟩
    art1_8_indieningsdatum a + weken 3 = 21 ∧ art1_2_uitersteBeslisdatum a = some 58 := by
  decide

end Apv.H1
