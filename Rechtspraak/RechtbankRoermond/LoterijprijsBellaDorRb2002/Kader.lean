import Basis.Motivering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.WetOpDeKansspelen.Titel7.Speelschuld

/-!
# Het juridische kader: moet de organisator de prijs betalen?

De keten uit rov. 4.1–4.18 als functie van de oordelen die de rechter moet geven.
-/

namespace Rechtspraak.LoterijprijsBellaDorRb2002

open Wetgeving BurgerlijkWetboek WetOpDeKansspelen

/-- De oordelen waarvan de uitkomst afhangt. -/
structure Oordelen where
  /-- De antwoordcoupon is op tijd ontvangen. -/
  couponOpTijd : Bool
  /-- Er is een vergunning op grond van de Wet op de kansspelen. -/
  vergunning : Bool
  /-- Uitleg van art. 7A:1825 BW: een loterij is een spel of weddenschap. -/
  loterijIsSpel : Bool
  /-- De deelnemer betaalt om mee te doen. -/
  metInleg : Bool
  /-- Uitleg van art. 3:40 lid 3 BW: het verbod van art. 1 tast de geldigheid aan als er inleg is. -/
  verbodRaaktInlegspel : Bool
  /-- Dezelfde vraag voor een gratis spel. -/
  verbodRaaktGratisSpel : Bool
  /-- De kleine letters laten de hoogte van de prijs aan de organisator over, en binden de deelnemer. -/
  kleineLettersBinden : Bool
  deriving DecidableEq, Repr

/-- Rov. 4.8: een kansspel in de zin van de Wet op de kansspelen, door een bedrijf aan het publiek aangeboden. -/
@[overweging "4.8"]
def spel : Gelegenheid where
  prijzenOfPremies := true
  kansbepaling := true
  overwegendeInvloed := false

/-- Rov. 4.9–4.16: de overeenkomst, met strijd met art. 1 van de Wet op de kansspelen als mogelijk gebrek (art. 3:40 leden 2 en 3 BW). -/
@[overweging "4.9", overweging "4.11", overweging "4.16"]
def overeenkomst (o : Oordelen) : Rechtshandeling where
  zijdigheid := .meerzijdig
  gebreken :=
    if art1_lid1_a_verboden spel o.vergunning then
      [.wetsstrijd { tastGeldigheidNietAan := !(if o.metInleg then o.verbodRaaktInlegspel else o.verbodRaaktGratisSpel) }]
    else []

/-- Rov. 4.6 en 4.7: staat art. 7A:1825 BW de vordering toe? -/
@[overweging "4.6", overweging "4.7"]
def vorderingToegestaan (o : Oordelen) : Bool :=
  art39_prijsOpeisbaar o.vergunning { uitSpelOfWeddenschap := o.loterijIsSpel }

/-- Rov. 4.18: de vordering is toewijsbaar als geen enkel verweer slaagt. -/
@[overweging "4.18"]
def toewijsbaar (o : Oordelen) : Bool :=
  o.couponOpTijd && vorderingToegestaan o && (overeenkomst o).geldigheid == .geldig && !o.kleineLettersBinden

/-- Wat een uitspraak over elk punt vaststelt; `none`: niets. -/
structure Vaststellingen where
  couponOpTijd : Vaststelling := none
  vergunning : Vaststelling := none
  loterijIsSpel : Vaststelling := none
  metInleg : Vaststelling := none
  verbodRaaktInlegspel : Vaststelling := none
  verbodRaaktGratisSpel : Vaststelling := none
  kleineLettersBinden : Vaststelling := none

/-- Alle volledige oordelen die passen bij wat is vastgesteld. -/
def Vaststellingen.aanvullingen (v : Vaststellingen) : List Oordelen :=
  v.couponOpTijd.opties.flatMap fun couponOpTijd =>
  v.vergunning.opties.flatMap fun vergunning =>
  v.loterijIsSpel.opties.flatMap fun loterijIsSpel =>
  v.metInleg.opties.flatMap fun metInleg =>
  v.verbodRaaktInlegspel.opties.flatMap fun verbodRaaktInlegspel =>
  v.verbodRaaktGratisSpel.opties.flatMap fun verbodRaaktGratisSpel =>
  v.kleineLettersBinden.opties.map fun kleineLettersBinden =>
    { couponOpTijd, vergunning, loterijIsSpel, metInleg, verbodRaaktInlegspel, verbodRaaktGratisSpel, kleineLettersBinden }

/-- **Zonder vergunning wint de deelnemer alleen als vier dingen meezitten:** de coupon was op tijd, een loterij is geen spel van art. 7A:1825,
het verbod laat dit soort overeenkomst in stand, en de kleine letters binden niet. -/
theorem toewijsbaar_zonderVergunning (o : Oordelen) (h : o.vergunning = false) :
    toewijsbaar o = true ↔ o.couponOpTijd = true ∧ o.loterijIsSpel = false ∧
      (if o.metInleg then o.verbodRaaktInlegspel else o.verbodRaaktGratisSpel) = false ∧ o.kleineLettersBinden = false := by
  obtain ⟨a, b, c, d, e, f, g⟩ := o
  cases h
  revert a c d e f g; decide

end Rechtspraak.LoterijprijsBellaDorRb2002
