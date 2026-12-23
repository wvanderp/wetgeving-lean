import Rechtspraak.RechtbankDenHaag.ConsulaireBijstandGazaRb2026.Vonnis
import Wetgeving.Internationaal.IVRK.H01.Rechten

/-!
# Hof Den Haag 23 december 2026: volgt het gebod uit de motivering?

Bron: [bericht van het gerechtshof](https://www.rechtspraak.nl/organisatie-en-contact/organisatie/gerechtshoven/gerechtshof-den-haag/nieuws/2026/12/de-staat-moet-consulaire-bijstand-verlenen-aan-6-jarige-jongetje-uit-gaza-voor-medische-behandeling-in-nederland)
van 23 december 2026. **Dit is niet de uitspraak zelf.** De schriftelijke uitwerking volgt nog. Wat hier open
staat, kan daarin zijn beantwoord; werk dan alleen `vaststellingen` bij.
-/

namespace Rechtspraak.ConsulaireBijstandGazaHof2026

open Wetgeving ConsulaireBijstandGazaRb2026

/-- Wat het hof volgens zijn bericht vaststelt over eiser sub 138.

* spoed: "dringend een operatie nodig", het gebod geldt "per direct";
* onevenredig: "een zeer groot belang bij de medische behandeling, en dit belang weegt zwaarder dan het belang
  van de Staat", zodat de Staat de bijstand "in redelijkheid … niet mag weigeren".

Over rechtsmacht zegt het bericht niets; de eisers betwistten bij de rechtbank niet dat die ontbreekt (vonnis,
rov. 5.9). -/
def vaststellingen : Vaststellingen where
  spoedeisend := some true
  rechtsmacht := some false
  onevenredig := some true

/-- Met alleen het bericht is de motivering onvolledig: de afweging alleen draagt het gebod niet. -/
theorem gebod_onvolledig : draagkracht vaststellingen.aanvullingen gebod = .onvolledig := by decide

/-- Wat er precies ontbreekt: een van deze drie stappen. -/
theorem ontbrekendeStap (o : Oordelen) (h : vaststellingen.strookt o) :
    gebod o = true ↔
      o.wettelijkeAanspraak = true ∨ o.lezing = .altijdAfwegen ∨
      (o.verantwoordelijk = true ∧ o.mensenrechten = true) := by
  obtain ⟨h1, h2, -, -, -, -, -, h8⟩ := h
  have hs : o.spoedeisend = true := (Vaststelling.strookt_some _ _).1 h1
  have hr : o.rechtsmacht = false := (Vaststelling.strookt_some _ _).1 h2
  have ho : o.onevenredig = true := (Vaststelling.strookt_some _ _).1 h8
  rw [gebod_iff o hs ho]
  simp [hr]

/-- Stap A: het hof neemt voor dit kind een bijzondere verantwoordelijkheid aan ("in ieder geval" in HR 2020,
rov. 3.10.2) en acht zijn recht op leven in geding. Dan draagt de motivering het gebod. -/
theorem stapA_draagt :
    draagkracht { vaststellingen with verantwoordelijk := some true, mensenrechten := some true }.aanvullingen
      gebod = .draagt := by decide

/-- Stap B: het hof toetst de weigering rechtstreeks aan art. 3:1 lid 2 en 3:4 Awb. Ook dan draagt zij. -/
theorem stapB_draagt :
    draagkracht { vaststellingen with lezing := some .altijdAfwegen }.aanvullingen gebod = .draagt := by decide

/-- Stap C: er is toch een wettelijke aanspraak op bijstand. Rechtbank (rov. 5.4 en 5.6) en Afdeling (rov. 6.3 en
7.3) vonden die niet. -/
theorem stapC_draagt :
    draagkracht { vaststellingen with wettelijkeAanspraak := some true }.aanvullingen gebod = .draagt := by decide

/-- Het hof moet op een rechtspunt van het vonnis zijn afgeweken. Met de rechtsopvatting van de rechtbank
(rov. 5.4, 5.11 en 5.12) volgt het gebod nooit, hoe zwaar het belang van het kind ook weegt. -/
theorem afwijkingVanVonnis (o : Oordelen) (hg : gebod o = true) :
    ¬ ConsulaireBijstandGazaRb2026.vaststellingen.strookt o := fun hr => by
  simp [afwijzing_zonderAfweging o hr] at hg

/-- Zonder rechtsmacht kan het gebod niet rechtstreeks op art. 2 of 3 EVRM of op het IVRK steunen. Die
verdragen tellen alleen mee als gewicht in de afweging (HR 2020, rov. 3.13.2). -/
theorem nietRechtstreeksOpVerdrag (f : EVRM.Recht → Bool) (k : IVRK.Recht → Bool) :
    EVRM.schendtJegens false f = false ∧ IVRK.schendtJegens (IVRK.art1_kind 6) false k = false :=
  ⟨rfl, rfl⟩

/-- De beslissing "loopt op geen enkele wijze vooruit" op de andere eisers: bij dezelfde rechtsopvatting valt de
uitkomst anders uit als de weigering voor hen niet onevenredig is. -/
theorem anderen_open (o : Oordelen) (hr : o.rechtsmacht = false) (hw : o.wettelijkeAanspraak = false)
    (ha : o.afgewogen = true) : gebod { o with onevenredig := false } = false := by
  obtain ⟨s, r, w, l, v, m, a, n⟩ := o
  cases hr; cases hw; cases ha
  cases s <;> cases l <;> cases v <;> cases m <;> rfl

end Rechtspraak.ConsulaireBijstandGazaHof2026
