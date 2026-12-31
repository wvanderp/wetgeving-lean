import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Definities
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Vergunning
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Regeling
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Dienstenwet.H05.Fictie
import Wetgeving.Rijk.Vreemdelingenbesluit2000.H08.Aanspraken

/-!
# Hoofdstuk 1 — Algemene bepalingen

Brontekst: `bron/tekst/H1.md`.

* 1:1 Definities: `H1/Definities.lean`.
* 1:2 Beslistermijn en 1:8 Weigeringsgronden: dit bestand (de aanvraag).
* 1:3 is vervallen; hieruit volgt geen regel.
* 1:4 t/m 1:7: `H1/Vergunning.lean` (de verleende vergunning).
* Samenhang tussen de artikelen: onderaan dit bestand.

Dit bestand importeert de andere H1-bestanden, zodat `import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen`
het hele hoofdstuk binnenhaalt.
-/

namespace Wetgeving.APVNissewaard2020.H1

open Wetgeving

open Wetgeving.APVNissewaard2020

/-! ## APV 1:2 Beslistermijn -/

/-- APV 1:2 lid 3: het artikel geldt niet voor een aanvraag om een omgevingsvergunning. -/
@[artikel "1:2" 3]
def art1_2_vanToepassing (a : Aanvraag) : Bool :=
  geenOmgevingsvergunning a.grondslag a.planologisch

/-- Verdaging van de beslistermijn (APV 1:2 lid 2): ten hoogste acht weken. -/
structure Verdaging where
  dagen : Nat
  maximaal : dagen ≤ weken 8

def geenVerdaging : Verdaging := ⟨0, by decide⟩

/-- APV 1:2 lid 1 en 2: de laatste dag van de termijn vóór toepassing van de Algemene
termijnenwet, of `none` als het artikel niet geldt (lid 3): acht weken na ontvangst, plus een
eventuele verdaging. -/
@[artikel "1:2"]
def art1_2_nominaleEinddag (a : Aanvraag) (v : Verdaging := geenVerdaging) : Option Dag :=
  if art1_2_vanToepassing a then some (a.ontvangen + weken 8 + v.dagen) else none

/-- APV 1:2 lid 1 en 2 met art. 145 Gemeentewet en art. 1 Algemene termijnenwet: de uiterste
beslisdatum. Eindigt de termijn op een zaterdag, zondag of feestdag, dan loopt hij door tot en met
de eerstvolgende werkdag. Zie `art1_2_uitersteBeslisdatumMetOpschorting` voor Awb 4:15. -/
@[artikel "1:2"]
def art1_2_uitersteBeslisdatum (a : Aanvraag) (v : Verdaging := geenVerdaging) : Option Dag :=
  (art1_2_nominaleEinddag a v).map AlgemeneTermijnenwet.verschuif

/-- APV 1:2 lid 1 en 2: het bevoegde orgaan beslist binnen de toepasselijke APV-termijn.
Welk orgaan bevoegd is, volgt uit het vergunningstelsel voor de aangevraagde activiteit. -/
@[artikel "1:2"]
def art1_2_tijdigBesluit (a : Aanvraag) (v : Verdaging) (bevoegd beslisser : Bestuursorgaan)
    (beslisdatum : Dag) : Prop :=
  beslisser = bevoegd ∧ a.ontvangen ≤ beslisdatum ∧
    ∃ uiterste, art1_2_uitersteBeslisdatum a v = some uiterste ∧ beslisdatum ≤ uiterste

/-- **Beslissen kan vanaf de dag van ontvangst tot en met de laatste dag van de termijn, en alleen door het bevoegde orgaan.** Op een aanvraag van
maandag 8 januari 2024 is dat tot en met maandag 4 maart. -/
theorem art1_2_tijdig_vanEersteTotLaatsteDag :
    let a : Aanvraag := { soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, ontvangen := (⟨2024, 1, 8⟩ : Datum).nr }
    let op (o : Bestuursorgaan) (d : Datum) := art1_2_tijdigBesluit a geenVerdaging .burgemeester o d.nr
    op .burgemeester ⟨2024, 1, 8⟩ ∧ op .burgemeester ⟨2024, 3, 4⟩ ∧ ¬ op .burgemeester ⟨2024, 3, 5⟩ ∧
    ¬ op .burgemeester ⟨2024, 1, 7⟩ ∧ ¬ op .college ⟨2024, 1, 8⟩ := by
  have h : ∀ (o : Option Dag) (d : Dag), (∃ u, o = some u ∧ d ≤ u) ↔ o.any (fun u => decide (d ≤ u)) = true := by
    intro o d; cases o <;> simp
  simp only [art1_2_tijdigBesluit, h]
  decide +kernel

/-- APV 1:2 en Awb 4:15: de uiterste beslisdatum, voor zover die op de peildag
is bereikt. De opschorting verlengt de termijn; daarna volgt de Algemene termijnenwet. -/
@[artikel "1:2"]
def art1_2_uitersteBeslisdatumMetOpschorting (a : Aanvraag) (v : Verdaging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag) : Option Dag := do
  let zonderOpschorting ← art1_2_nominaleEinddag a v
  let einddag ← Awb.art4_15_einddag a.ontvangen (zonderOpschorting - a.ontvangen)
    opschortingen peildag
  let uiterste := AlgemeneTermijnenwet.verschuif einddag
  if uiterste ≤ peildag then some uiterste else none

/-- Wat beslist of § 4.1.3.3 Awb (beschikking van rechtswege) geldt: de tekst van het bijzondere
APV-artikel en, als dat zwijgt, of het om een vergunning voor een dienst gaat (art. 28
Dienstenwet). -/
structure LexSilentio where
  artikel : Dienstenwet.Regeling
  /-- De kenmerken van de aangevraagde activiteit; standaard geen economische dienst. -/
  activiteit : Dienstenrichtlijn.Activiteit := ⟨false, false, false, none⟩
  besluit : Dienstenwet.Besluitsoort := .anders
  /-- Art. 28 lid 2 Dienstenwet: de vergunning geeft uitvoering aan een EU-verordening. -/
  uitvoeringEuVerordening : Bool := false
  deriving DecidableEq, Repr

/-- Awb 4:20a lid 1 en art. 28 Dienstenwet: geldt § 4.1.3.3 Awb? -/
def LexSilentio.geldt (l : LexSilentio) : Bool :=
  Dienstenwet.art28_fictieVanToepassing
    (Dienstenwet.art2_dienstenvergunning l.activiteit l.besluit) l.uitvoeringEuVerordening l.artikel

/-- APV 1:2 en Awb 4:15, 4:20a en 4:20b: de beschikking van rechtswege als § 4.1.3.3 geldt en er
geen tijdig bekendgemaakt besluit is. -/
@[artikel "1:2"]
def art1_2_beschikkingVanRechtswege (a : Aanvraag) (v : Verdaging)
    (opschortingen : List Awb.Opschorting) (fictie : LexSilentio)
    (peildag : Dag) (bekendgemaakt : Option Dag) : Option Awb.BeschikkingVanRechtswege := do
  let uiterste ← art1_2_uitersteBeslisdatumMetOpschorting a v opschortingen peildag
  Awb.art4_20b_beschikking fictie.geldt uiterste peildag bekendgemaakt

/-- De Dienstenwet beslist als het APV-artikel zwijgt: een standplaats (dienst tegen vergoeding)
wordt bij stilzitten van rechtswege vergund, een niet-economische activiteit niet. Bepaalt het
artikel dat § 4.1.3.3 niet geldt, dan helpt ook een dienst niet. -/
example :
    let a : Aanvraag :=
      { soort := .vergunning, grondslag := ⟨5, 18, .geen⟩, ontvangen := (⟨2024, 1, 8⟩ : Datum).nr }
    let dienst : LexSilentio :=
      { artikel := .zwijgt, activiteit := ⟨true, false, true, none⟩,
        besluit := .toegangTotOfUitoefeningVanDienst }
    let na := (⟨2024, 4, 1⟩ : Datum).nr
    (art1_2_beschikkingVanRechtswege a geenVerdaging [] dienst na none).isSome = true ∧
    art1_2_beschikkingVanRechtswege a geenVerdaging [] { artikel := .zwijgt } na none = none ∧
    art1_2_beschikkingVanRechtswege a geenVerdaging [] { dienst with artikel := .nietVanToepassing }
      na none = none := by decide +kernel

/-- Gevolg van APV 1:2: zonder opschorting eindigt de termijn vóór kalendercorrectie hoogstens
16 weken na ontvangst. -/
theorem art1_2_hoogstens_zestien_weken (a : Aanvraag) (v : Verdaging) (d : Dag)
    (h : art1_2_nominaleEinddag a v = some d) : d ≤ a.ontvangen + weken 16 := by
  unfold art1_2_nominaleEinddag at h
  split at h
  · simp only [Option.some.injEq] at h
    subst h
    have := v.maximaal
    simp only [weken] at *
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (by omega) _
  · cases h

/-- De Algemene termijnenwet verkort de beslistermijn nooit, en elke overgeslagen dag is een
zaterdag, zondag, feestdag of gelijkgestelde dag. -/
theorem art1_2_atw_verlengt_alleen (a : Aanvraag) (v : Verdaging) (n d : Dag)
    (hn : art1_2_nominaleEinddag a v = some n) (hd : art1_2_uitersteBeslisdatum a v = some d) :
    n ≤ d ∧ ∀ x : Dag, n ≤ x → x < d → AlgemeneTermijnenwet.teltMee x = false := by
  simp only [art1_2_uitersteBeslisdatum, hn, Option.map_some, Option.some.injEq] at hd
  subst hd
  exact AlgemeneTermijnenwet.eersteVanaf_grens _ _ n

/-- Een aanvraag van zaterdag 3 februari 2024: acht weken later is zaterdag 30 maart, gevolgd door
Pasen, dus beslist het orgaan uiterlijk op dinsdag 2 april. Bij ontvangst op vrijdag 9 februari
2024 is het gewoon vrijdag 5 april. -/
example :
    (art1_2_uitersteBeslisdatum
        { soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, ontvangen := (⟨2024, 2, 3⟩ : Datum).nr } =
      some (⟨2024, 4, 2⟩ : Datum).nr) ∧
    (art1_2_uitersteBeslisdatum
        { soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, ontvangen := (⟨2024, 2, 9⟩ : Datum).nr } =
      some (⟨2024, 4, 5⟩ : Datum).nr) := by decide +kernel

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
    (h : isOmgevingsvergunning a.grondslag a.planologisch = true) : art1_2_uitersteBeslisdatum a v = none := by
  simp [art1_2_uitersteBeslisdatum, art1_2_nominaleEinddag, art1_2_vanToepassing,
    geenOmgevingsvergunning, h]

/-- 1:2 lid 3: op een aanvraag voor een evenement (2:25) wordt binnen acht weken beslist; voor een uitweg
(2:12), een omgevingsvergunning, geeft 1:2 geen termijn. -/
example :
    let a : Aanvraag :=
      { soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, ontvangen := (⟨2024, 1, 8⟩ : Datum).nr }
    art1_2_uitersteBeslisdatum a = some (⟨2024, 3, 4⟩ : Datum).nr ∧
    art1_2_uitersteBeslisdatum { a with grondslag := ⟨2, 12, .geen⟩ } = none := by decide +kernel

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
@[artikel "1:8"]
structure Art1_8_Oordeel where
  /-- Weigeren dient het genoemde belang (lid 1). -/
  weigeringDient : Belang → Prop
  /-- Een behoorlijke behandeling van de aanvraag is nog mogelijk (lid 2). -/
  behoorlijkeBehandelingMogelijk : Prop
  /-- De korte tijd sinds indiening verhindert een behoorlijke behandeling (lid 2). -/
  teLateIndieningIsOorzaak : Prop

/-- APV 1:8 lid 2: de indieningsdatum telt. Zonder aparte datum gebruiken we de
ontvangstdatum als indieningsdatum; zie de bevindingen. -/
@[artikel "1:8" 2]
def art1_8_indieningsdatum (a : Aanvraag) : Dag := a.ingediend.getD a.ontvangen

/-- Waarom een vergunning of ontheffing op grond van APV 1:8 geweigerd mag worden. -/
@[artikel "1:8"]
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

/-- Naast 1:8 (dat met "in ieder geval" niet uitputtend is) werkt art. 8.3 lid 2
Vreemdelingenbesluit 2000: een aanvrager die in strijd met de Vreemdelingenwet verblijft, heeft
geen aanspraak op de daar genoemde vergunningen, zoals die voor een standplaats, ook als 1:8 zelf
geen grond geeft. De APV noemt dit bij 1:8 niet (bevinding 25). -/
theorem art1_8_niet_uitputtend_vreemdelingenbesluit :
    ∃ (a : Aanvraag) (o : Art1_8_Oordeel) (v : Vreemdelingenwet2000.Verblijf) (dag : Dag),
      ¬ Art1_8_Grond a o ∧
        Vreemdelingenbesluit2000.art8_3_lid2_geenAanspraak v dag .standplaats = true :=
  ⟨{ soort := .vergunning, grondslag := ⟨5, 18, .geen⟩, ontvangen := 0 },
    ⟨fun _ => False, True, False⟩, { status := .andere }, 0,
    art1_8_te_laat_alleen_onvoldoende _ _ trivial (fun _ h => h), by decide⟩

/-
Let op: "in ieder geval" in lid 1 betekent dat de lijst niet uitputtend is. Bijzondere
artikelen (zoals 2:28b) voegen eigen gronden toe. `Art1_8_Grond` geeft daarom de
gronden van 1:8 zelf, niet alle gronden van de APV.
-/

/-! ## Samenhang tussen de artikelen van hoofdstuk 1 -/

/-- APV 1:2 lid 3, 1:4 lid 3, 1:5 lid 2 en 1:6 lid 2 maken dezelfde uitzondering voor de
omgevingsvergunning (in iets andere bewoording: "aanvraag om een omgevingsvergunning" tegenover
"omgevingsvergunning"). Voor een vergunning met dezelfde grondslag als de aanvraag vallen ze samen, buiten
hoofdstuk 3 (daar sluit APV 3:1 onder meer 1:5 uit). -/
theorem art1_2_uitzondering_als_art1_4_5_6 {P B : Type} (a : Aanvraag) (v : Vergunning P B)
    (h : v.grondslag = a.grondslag) (hp : v.planologisch = a.planologisch) (h3 : v.grondslag.hoofdstuk ≠ 3) :
    art1_2_vanToepassing a = art1_4_vanToepassing v ∧
    art1_4_vanToepassing v = art1_6_vanToepassing v ∧
    (art1_4_vanToepassing v = true ↔ (art1_5_persoonlijk v).isSome) := by
  refine ⟨?_, rfl, ?_⟩
  · simp [art1_2_vanToepassing, art1_4_vanToepassing, geenOmgevingsvergunning, h, hp]
  · simp only [art1_4_vanToepassing, art1_5_persoonlijk, art1_5_vanToepassing]
    by_cases hg : geenOmgevingsvergunning v.grondslag v.planologisch = true <;> simp [hg, h3]

/-- APV 1:8 kent **geen** uitzondering voor de omgevingsvergunning (anders dan 1:2, 1:4, 1:5 en
1:6). Letterlijk gelezen geeft 1:8 dus ook een weigeringsgrond voor een omgevingsvergunning.
Zie bevinding 7 in `BEVINDINGEN_H1.md`. -/
theorem art1_8_geen_uitzondering_omgevingsvergunning (a : Aanvraag) (o : Art1_8_Oordeel)
    (_ : isOmgevingsvergunning a.grondslag a.planologisch = true) (h : o.weigeringDient .openbareOrde) :
    Art1_8_Grond a o :=
  .belang .openbareOrde h

/-- APV 1:2 en 1:8 lid 2: wie zijn aanvraag op tijd indient (drie weken of meer vóór de beoogde
datum), zodat 1:8 lid 2 geen weigeringsgrond geeft, kan toch pas ná de beoogde datum een besluit
krijgen: de beslistermijn van 1:2 is acht weken (plus verdaging). Zie bevinding 6. -/
theorem art1_8_lid2_op_tijd_maar_besluit_na_activiteit :
    ∃ (a : Aanvraag) (d b : Dag), a.beoogdeDatum = some d ∧ art1_8_indieningsdatum a + weken 3 ≤ d ∧
      art1_2_uitersteBeslisdatum a = some b ∧ d < b :=
  ⟨{ soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, ontvangen := 0,
      beoogdeDatum := some 21 }, 21, 56, rfl, by decide, by decide +kernel, by decide⟩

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
    let a : Aanvraag :=
      { soort := .vergunning, grondslag := ⟨2, 25, .geen⟩, ontvangen := 2, beoogdeDatum := some 21
        ingediend := some 0 }
    art1_8_indieningsdatum a + weken 3 = 21 ∧ art1_2_uitersteBeslisdatum a = some 58 := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H1
