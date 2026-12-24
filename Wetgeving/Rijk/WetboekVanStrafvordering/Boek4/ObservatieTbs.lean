import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel IIB: terbeschikkingstelling en psychiatrisch ziekenhuis (art. 509f–509i bis)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 509f: een psychiatrisch ziekenhuis is een accommodatie van de Wet verplichte ggz of de Wet zorg en dwang. -/
@[artikel "509f"]
def art509f_psychiatrischZiekenhuis (accommodatieWvggz accommodatieWzd : Bool) : Bool := accommodatieWvggz || accommodatieWzd

/-- Een bevel tot observatie van een ter beschikking gestelde (art. 509g); de duur in dagen. -/
@[artikel "509g" 1, artikel "509g" 2, artikel "509g" 4]
structure Observatiebevel509g where
  /-- Lid 1: de rechter overweegt art. 6:6:10 lid 1 onder e of art. 37b Sr. -/
  overwogen : Bool
  gemotiveerd : Bool
  deskundigenoordeel : Bool
  gehoord : Bool
  duur : Nat
  deriving DecidableEq, Repr

/-- Art. 509g lid 1, 2 en 4: hoogstens zeven weken; het verblijf telt als verpleging als die volgt. -/
@[artikel "509g" 1, artikel "509g" 2, artikel "509g" 4]
def Observatiebevel509g.toegestaan (b : Observatiebevel509g) : Bool :=
  b.overwogen && b.gemotiveerd && b.deskundigenoordeel && b.gehoord && decide (b.duur ≤ weken 7)

/-- Art. 509g lid 3: is hij onvindbaar of in het buitenland, dan staat de termijn van de terbeschikkingstelling stil. -/
@[artikel "509g" 3]
def art509g_termijnLoopt (metOogOpVerpleging onvindbaarOfBuitenland : Bool) : Bool := !(metOogOpVerpleging && onvindbaarOfBuitenland)

/-- Art. 509h: aanhouden kan als observatie, hervatting of alsnog verpleging is bevolen; daarna onverwijld naar de instelling. -/
@[artikel "509h" 1, artikel "509h" 2]
def art509h_aanhouden (observatie proefverlofBeeindigd hervatting alsnogVerpleging : Bool) : Bool :=
  observatie || proefverlofBeeindigd || hervatting || alsnogVerpleging

/-- Art. 509i bis: een onherroepelijke terbeschikkingstelling met voorwaarden wordt in persoon betekend. -/
@[artikel "509i bis"]
def art509iBis_betekenen (metVerpleging onherroepelijk : Bool) : Bool := !metVerpleging && onherroepelijk

end Wetgeving.WetboekVanStrafvordering
