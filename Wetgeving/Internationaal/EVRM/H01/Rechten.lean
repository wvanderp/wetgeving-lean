import Basis.Verwijzing

/-!
# EVRM, art. 1–3: rechtsmacht, recht op leven, verbod van foltering

Bron: BWBV0001000, toestand 1 augustus 2021 (`BWBV0001000_2021-08-01_0.xml`), Nederlandse vertaling, geldend
op 9 februari 2024. <https://wetten.overheid.nl/BWBV0001000/2024-02-09>. De Engelse en de Franse tekst zijn
authentiek.
-/

namespace Wetgeving.EVRM

/-- De uitgewerkte rechten uit de Eerste Titel. -/
@[artikel "2", artikel "3"]
inductive Recht where
  /-- Art. 2: recht op leven. -/
  | leven
  /-- Art. 3: verbod van foltering en van onmenselijke of vernederende behandeling of bestraffing. -/
  | verbodOnmenselijkeBehandeling
  deriving DecidableEq, Repr

/-- Art. 1: de staten verzekeren de rechten aan "een ieder die ressorteert onder haar rechtsmacht". Alleen
wie daaronder valt, kan zich tegenover de staat rechtstreeks op het verdrag beroepen. -/
@[artikel "1"]
def art1_verzekerd (rechtsmacht : Bool) : Bool := rechtsmacht

/-- De staat schendt het verdrag jegens deze persoon: hij valt onder de rechtsmacht en een van de rechten is
niet verzekerd (open norm). -/
@[artikel "1"]
def schendtJegens (rechtsmacht : Bool) (nietVerzekerd : Recht → Bool) : Bool :=
  art1_verzekerd rechtsmacht && (nietVerzekerd .leven || nietVerzekerd .verbodOnmenselijkeBehandeling)

/-- Buiten de rechtsmacht schendt de staat het verdrag niet, hoe ernstig de situatie ook is. -/
theorem art1_buitenRechtsmacht (f : Recht → Bool) : schendtJegens false f = false := rfl

end Wetgeving.EVRM
