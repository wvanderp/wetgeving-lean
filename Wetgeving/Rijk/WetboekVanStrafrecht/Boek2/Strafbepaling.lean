import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.BijkomendeStraffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Begrippen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval

/-!
# Wetboek van Strafrecht: hoe een strafbepaling is vastgelegd

Bron: BWBR0001854, toestand 1 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

Een strafbepaling in Boek 2 en 3 heeft hier twee delen:

* `artN` (of `artN_lidM`): een `Strafbepaling`, de plaats in de wet met de bedreigde straf;
* `artN_vervuld`: zijn de bestanddelen vervuld, of `artN_toepasselijk`: welke bepaling van het artikel geldt.

De maxima in dagen en euro's (`Strafbepaling.maxima`), de verjaring (`Strafbepaling.verjaring`) en de vraag of
voorbereiding strafbaar is (`Strafbepaling.voorbereidingStrafbaar`) volgen uit Boek 1.

Bestanddelen zijn invoer. Wederrechtelijkheid staat alleen apart waar het artikel haar noemt; de strafuitsluitingsgronden
van Boek 1, titel III, gelden overal en staan in `Strafuitsluiting`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Een plaats in de wet waar een straf op een feit is gesteld. -/
structure Strafbepaling where
  plaats : Wetsplaats
  straf : Strafbedreiging
  deriving DecidableEq, Repr

/-- Maak een strafbepaling uit artikel, lid (0: geen leden), straf en onderdeel (0: geen). -/
def strafbaar (artikel : Artikelnr) (lid : Nat) (straf : Strafbedreiging) (onderdeel : Nat := 0) : Strafbepaling :=
  ⟨⟨artikel, lid, onderdeel⟩, straf⟩

/-- De strafbepaling, als aan haar voorwaarde is voldaan. -/
def Strafbepaling.als (b : Strafbepaling) (vervuld : Bool) : Option Strafbepaling := if vervuld then some b else none

/-- Dezelfde plaats met een andere straf, voor bepalingen die een straf verhogen. -/
def Strafbepaling.wijzig (b : Strafbepaling) (f : Strafbedreiging → Strafbedreiging) : Strafbepaling :=
  { b with straf := f b.straf }

/-- "Kan met een derde worden verhoogd", als de grond daarvoor er is. -/
def Strafbepaling.derdeHogerAls (b : Strafbepaling) (grond : Bool) : Strafbepaling :=
  if grond then b.wijzig (·.derdeHoger) else b

/-- De maxima naar Boek 1, voor een misdrijf. -/
def Strafbepaling.maxima (b : Strafbepaling) : Strafmaxima := b.straf.maxima .misdrijf

/-- De langste gevangenisstraf in dagen; 0 als er geen op staat. -/
def Strafbepaling.gevangenis (b : Strafbepaling) : Nat := b.maxima.gevangenisstraf.getD 0

/-- De verjaringstermijn van het misdrijf in jaren (art. 70), voor een volwassen dader. `none`: het verjaart niet. -/
def Strafbepaling.verjaring (b : Strafbepaling) (minderjarigSlachtoffer : Bool := false) : Option Nat :=
  ({ artikel := b.plaats.artikel, lid := b.plaats.lid, maxima := b.maxima
     minderjarigSlachtoffer := minderjarigSlachtoffer } : Verjaringsfeit).termijn

/-- Is voorbereiding van het misdrijf strafbaar naar de zwaarte van de straf (art. 46 lid 1)? -/
def Strafbepaling.voorbereidingStrafbaar (b : Strafbepaling) : Bool := b.straf.jarenOfMeer 8

/-- Een terroristisch misdrijf, of een misdrijf dat zo'n misdrijf voorbereidt of vergemakkelijkt (art. 83 en 83b). -/
def Wetsplaats.terroristischOfVoorbereidend (p : Wetsplaats) (o : Oogmerk) : Bool :=
  terroristischMisdrijf p o || art83b_voorbereidend p

/-- Wat een titel naast de hoofdstraf mogelijk maakt. -/
structure Bijkomend where
  /-- De rechten van art. 28 lid 1 waarvan de rechter kan ontzetten. -/
  rechten : List Recht := []
  /-- Ook ontzetting van het beroep waarin het misdrijf is begaan. -/
  beroep : Bool := false
  /-- De rechter kan openbaarmaking van de uitspraak gelasten. -/
  openbaarmaking : Bool := false
  deriving DecidableEq, Repr

/-- De rechten van art. 28 lid 1 onder 1° tot en met 2°. -/
def rechten1tot2 : List Recht := [.ambten, .gewapendeMacht]
/-- De rechten van art. 28 lid 1 onder 1° tot en met 3°. -/
def rechten1tot3 : List Recht := rechten1tot2 ++ [.kiesrecht]
/-- De rechten van art. 28 lid 1 onder 1° tot en met 4°. -/
def rechten1tot4 : List Recht := rechten1tot3 ++ [.raadsmanOfBewindvoerder]

/-- De rechten van art. 28 lid 1 onder 1°, 2° en 4°. -/
def rechten1_2_4 : List Recht := rechten1tot2 ++ [.raadsmanOfBewindvoerder]

/-- Het gevolg van geweld of een ander misdrijf. -/
inductive Letselgevolg where
  | geen | letsel | zwaarLetsel | dood
  deriving DecidableEq, Repr

/-- De eerste bepaling waarvan de voorwaarde is vervuld; de ladder staat van zwaar naar licht. -/
def hoogsteTrede (l : List (Bool × Strafbepaling)) : Option Strafbepaling := (l.find? (·.1)).map (·.2)

end Wetgeving.WetboekVanStrafrecht
