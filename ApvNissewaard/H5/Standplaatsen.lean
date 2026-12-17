import ApvNissewaard.H5.Gemeenschappelijk
import ApvNissewaard.H1.Algemeen

/-!
# Hoofdstuk 5, afdeling 4 — Standplaatsen (art. 5:17 – 5:20)

Brontekst: `bron/tekst/H5.md`. Art. 5:18a en 5:21 zijn vervallen.

Verwijzingen gecontroleerd:
* 5:17 lid 2 onder b → art. 2:24 (definitie evenement): bestaat en definieert "evenement". ✓
* 5:18 lid 4 → art. 1:8 (weigeringsgronden): bestaat, en spreekt over "vergunning of
  ontheffing". ✓
* 5:20 lid 1 → art. 5:18 lid 1 (vergunningplicht): bestaat. ✓
* 5:20 lid 2 → art. 5:18 lid 4 onder a (welstand): bestaat en is inderdaad een weigeringsgrond. ✓
-/

namespace Apv.H5

open Apv

/-! ## APV 5:17 Definitie -/

/-- APV 5:17 lid 1 en 2: is de activiteit een standplaats? "vanaf een vaste plaats op een
openbare en in de openlucht gelegen plaats te koop aanbieden, verkopen of afleveren van goederen
dan wel diensten, gebruikmakend van fysieke middelen", maar niet op een markt in de zin van de
Gemeentewet (lid 2 onder a) of op een evenement (lid 2 onder b). -/
def art5_17_standplaats (a : Verkoopactiviteit) : Bool :=
  a.aanbieden && a.vastePlaats && decide (a.ligging = .openbaarOpenLucht) && a.fysiekeMiddelen &&
    !a.opGemeentewetMarkt && !a.opEvenement

/-! ## APV 5:18 Standplaatsvergunning en weigeringsgronden -/

/-- APV 5:18 leden 1, 2 en 5. Het college verleent vergunningen, stelt het formulier
vast en kan nadere regels over standplaatsen stellen. -/
def art5_18_bevoegdOrgaan : Bestuursorgaan := .college

/-- APV 5:18 lid 2. Het dossier bevat een aanvraag op het voor deze aanvraag vastgestelde formulier. -/
def art5_18_lid2_aanvraagOpFormulier {Formulier : Type} [DecidableEq Formulier]
    (vastgesteld : Formulier) (ingediend : Option Formulier) : Bool :=
  ingediend == some vastgesteld

/-- APV 5:20 lid 1. Zowel de beperkingengebiedactiviteit als de toepasselijke regel
voor de betrokken weg of het betrokken waterstaatswerk moet vaststaan. -/
def art5_20_lid1_uitgezonderd (activiteitWegOfWaterstaatswerk regelsOmgevingswet
    regelsProvincialeOmgevingsverordening : Bool) : Bool :=
  activiteitWegOfWaterstaatswerk && (regelsOmgevingswet || regelsProvincialeOmgevingsverordening)

/-- APV 5:18 lid 1 (met 5:20 lid 1): verboden zonder vergunning een standplaats in te nemen of
te hebben, tenzij het om een beperkingengebiedactiviteit gaat. -/
def art5_18_lid1_overtreding (a : Verkoopactiviteit) (neemtInOfHeeft vergunning : Bool)
    (beperkingengebied : Bool) : Bool :=
  neemtInOfHeeft && art5_17_standplaats a && !vergunning && !beperkingengebied

/-- De feiten waarop de beslissing over een standplaatsvergunning rust. Het college beoordeelt
welstand en de noodzaak van de beperking wegens een dwingende reden van algemeen belang. -/
structure Art5_18_Feiten where
  /-- Lid 3: strijd met een geldend bestemmingsplan, beheersverordening, exploitatieplan of
  voorbereidingsbesluit. -/
  strijdOudeRuimtelijkePlannen : Bool
  /-- Lid 6: strijd met het omgevingsplan. -/
  strijdOmgevingsplan : Bool
  /-- Lid 4 onder a: voldoet niet aan redelijke eisen van welstand (open norm). -/
  welstandOnvoldoende : Bool
  /-- Lid 4 onder b: kwantitatieve of territoriale beperking noodzakelijk wegens een dwingende
  reden van algemeen belang (open norm). -/
  beperkingNoodzakelijk : Bool
  /-- 5:20 lid 2: de standplaats is een bouwwerk. -/
  bouwwerk : Bool
  deriving DecidableEq, Repr

/-- APV 5:18 lid 3 en lid 6: de **dwingende** weigeringsgronden ("wordt geweigerd",
"weigert"). -/
def art5_18_moetWeigeren (f : Art5_18_Feiten) : Bool :=
  f.strijdOudeRuimtelijkePlannen || f.strijdOmgevingsplan

/-- APV 5:18 lid 4 onder a, met de afbakening van 5:20 lid 2: welstand is geen grond bij een
bouwwerk. -/
def art5_18_lid4a_grond (f : Art5_18_Feiten) : Bool :=
  f.welstandOnvoldoende && !f.bouwwerk

/-- APV 5:18 leden 3, 4 en 6, met 1:8. -/
def art5_18_magWeigeren (f : Art5_18_Feiten) (a : Aanvraag) (o : H1.Art1_8_Oordeel) : Prop :=
  art5_18_moetWeigeren f = true ∨ art5_18_lid4a_grond f = true ∨ f.beperkingNoodzakelijk = true ∨
    H1.Art1_8_Grond a o

/-- Wat geweigerd moet worden, mag ook geweigerd worden. -/
theorem art5_18_moet_dan_mag (f : Art5_18_Feiten) (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (h : art5_18_moetWeigeren f = true) : art5_18_magWeigeren f a o :=
  Or.inl h

/-- Zonder enige grond mag niet geweigerd worden (binnen 5:18 en 1:8). -/
theorem art5_18_geen_grond_geen_weigering (f : Art5_18_Feiten) (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (h1 : f.strijdOudeRuimtelijkePlannen = false) (h2 : f.strijdOmgevingsplan = false)
    (h3 : f.welstandOnvoldoende = false) (h4 : f.beperkingNoodzakelijk = false)
    (h5 : ¬ H1.Art1_8_Grond a o) : ¬ art5_18_magWeigeren f a o := by
  simp [art5_18_magWeigeren, art5_18_moetWeigeren, art5_18_lid4a_grond, h1, h2, h3, h4, h5]

/-! ## APV 5:19 Toestemming rechthebbende -/

/-- APV 5:19. De standplaats wordt of is op het betrokken perceel ingenomen. -/
def art5_19_overtreding {Persoon Perceel : Type} [DecidableEq Persoon] [DecidableEq Perceel]
    (a : Verkoopactiviteit) (rechten : List (H1.Zeggenschap Persoon Perceel))
    (persoon : Persoon) (perceel : Perceel) (vergunning staatToe : Bool) : Bool :=
  decide (H1.art1_1_rechthebbende rechten persoon perceel) &&
    staatToe && art5_17_standplaats a && !vergunning

/-! ## APV 5:20 Afbakeningsbepalingen -/

/-- APV 5:20 lid 1: art. 5:18 lid 1 geldt niet bij beperkingengebiedactiviteiten. -/
theorem art5_20_lid1_beperkingengebied (a : Verkoopactiviteit) (v : Bool) :
    art5_18_lid1_overtreding a true v true = false := by
  simp [art5_18_lid1_overtreding]

/-- APV 5:20 lid 2: bij een bouwwerk is gebrekkige welstand alleen geen weigeringsgrond. -/
theorem art5_20_lid2_welstand_niet_bij_bouwwerk (f : Art5_18_Feiten) (hb : f.bouwwerk = true) :
    art5_18_lid4a_grond f = false := by
  simp [art5_18_lid4a_grond, hb]

/-- Een voorbeeld-viskraam op het marktplein buiten de markttijden. -/
def art5_17_voorbeeldViskraam : Verkoopactiviteit :=
  { aanbieden := true, ambulanteHandel := true, ligging := .openbaarOpenLucht,
    vastePlaats := true, fysiekeMiddelen := true, isMarkt := false,
    hoofdzakelijkTweedehands := false, opGemeentewetMarkt := false, opEvenement := false,
    winkelbezorging := false }

example : art5_17_standplaats art5_17_voorbeeldViskraam = true := by decide

/-- Asymmetrie 5:19 / 5:20 lid 1: bij een beperkingengebiedactiviteit is er voor de
standplaatshouder geen vergunningplicht (5:18 lid 1 is uitgezonderd), maar de rechthebbende die
het toestaat overtreedt 5:19 wel, want 5:20 lid 1 noemt 5:19 niet. -/
theorem art5_19_asymmetrie_beperkingengebied :
    art5_18_lid1_overtreding art5_17_voorbeeldViskraam true false true = false ∧
    art5_19_overtreding art5_17_voorbeeldViskraam H1.voorbeeldPand 1 () false true = true := by decide

/-- Een standplaats ligt altijd in de open lucht, dus nooit in een gebouw. -/
theorem art5_17_niet_in_gebouw (a : Verkoopactiviteit) (h : art5_17_standplaats a = true) :
    a.ligging ≠ .publiekGebouw := by
  simp only [art5_17_standplaats, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1.1.2]; decide

end Apv.H5
