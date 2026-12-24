import Basis.Verwijzing

/-!
# Wetboek van Strafvordering, Boek 2, titel VI: de mededeling van het vonnis (art. 366–366b)

Los van de andere modules, zodat ook het Wetboek van Strafrecht (art. 77y) hem kan gebruiken.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Of de verdachte van de zitting wist (art. 366 lid 2, ook art. 408 lid 1 en 432 lid 1). -/
@[artikel "366" 2]
structure Zittingsbekendheid where
  /-- a: dagvaarding of oproeping in persoon betekend. -/
  inPersoonBetekend : Bool := false
  /-- b: hij was op de (nadere) zitting. -/
  aanwezig : Bool := false
  /-- c: anderszins vooraf bekend. -/
  anderszinsBekend : Bool := false
  deriving DecidableEq, Repr

@[artikel "366" 2]
def Zittingsbekendheid.bekend (z : Zittingsbekendheid) : Bool := z.inPersoonBetekend || z.aanwezig || z.anderszinsBekend

/-- Art. 366 lid 1 en 2: moet de mededeling worden betekend? Alleen bij een veroordeling, ontslag of formele uitspraak buiten zijn aanwezigheid, en als
hij niet van de zitting wist. Met naam, feit, plaats, tijd (lid 3) en zo nodig een vertaling (lid 4). Vrijspraak (art. 352 lid 1) staat er niet bij. -/
@[artikel "366" 1, artikel "366" 2, artikel "366" 3, artikel "366" 4]
def art366_betekenen (vrijspraak bijUitspraakAanwezig : Bool) (z : Zittingsbekendheid) : Bool := !vrijspraak && !bijUitspraakAanwezig && !z.bekend

/-- **Wie buiten zijn weten wordt vrijgesproken, hoort dat niet van de officier.** -/
theorem art366_vrijspraak (a : Bool) (z : Zittingsbekendheid) : art366_betekenen true a z = false := rfl

/-- Hoe de mededeling over voorwaarden, taakstraf of vrijheidsbeperking de verdachte bereikt (art. 366a). -/
@[artikel "366a" 1, artikel "366a" 2, artikel "366a" 3]
inductive Voorwaardenmededeling where
  /-- Lid 1: na de uitspraak in persoon uitgereikt. -/
  | uitgereikt
  /-- Lid 2: toegezonden, omdat geen mededeling van art. 366 nodig is. -/
  | toegezonden
  /-- Lid 3: in persoon betekend. -/
  | betekend
  deriving DecidableEq, Repr

/-- Art. 366a: welke weg? Geldt bij art. 14a, 38v, 38z en 77x, en (lid 4) bij de taakstraf (art. 22c en 77m Sr). -/
@[artikel "366a" 1, artikel "366a" 2, artikel "366a" 3, artikel "366a" 4]
def art366a_wijze (uitgereiktOpZitting mededeling366Nodig : Bool) : Voorwaardenmededeling :=
  if uitgereiktOpZitting then .uitgereikt else if !mededeling366Nodig then .toegezonden else .betekend

/-- De proeftijd loopt bij betekening vanaf de betekening, anders vanaf de uitspraak (art. 14b lid 2 en 77y lid 2 Sr). -/
@[artikel "366a" 1, artikel "366a" 2, artikel "366a" 3]
def Voorwaardenmededeling.teltVanaf (m : Voorwaardenmededeling) (uitspraak : Nat) (betekening : Nat) : Nat :=
  match m with
  | .uitgereikt | .toegezonden => uitspraak
  | .betekend => betekening

/-- Art. 366b: de gevoegde benadeelde partij krijgt gratis een afschrift en voert zelf uit; ook als de schadevergoedingsmaatregel na gijzeling
onbetaald blijft en de staat niet uitkeerde aan een slachtoffer dat geen rechtspersoon is. -/
@[artikel "366b" 1, artikel "366b" 2]
def art366b_afschrift (gevoegd : Bool) (maatregelNaGijzelingOnbetaald nietUitgekeerd rechtspersoon : Bool) : Bool :=
  gevoegd || (maatregelNaGijzelingOnbetaald && nietUitgekeerd && !rechtspersoon)

end Wetgeving.WetboekVanStrafvordering
