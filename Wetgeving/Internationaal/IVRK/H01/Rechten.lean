import Basis.Verwijzing

/-!
# Verdrag inzake de rechten van het kind, art. 1–3 en 6

Bron: BWBV0002508, toestand 18 november 2002 (`BWBV0002508_2002-11-18_0.xml`), Nederlandse vertaling, geldend
op 9 februari 2024. <https://wetten.overheid.nl/BWBV0002508/2024-02-09>
-/

namespace Wetgeving.IVRK

/-- Art. 1: een kind is ieder mens jonger dan achttien jaar, tenzij het toepasselijke recht de
meerderjarigheid eerder laat ingaan. -/
@[artikel "1"]
def art1_kind (leeftijd : Nat) (eerderMeerderjarig : Bool := false) : Bool :=
  decide (leeftijd < 18) && !eerderMeerderjarig

/-- Art. 2 lid 1: de staten waarborgen de rechten "voor ieder kind onder hun rechtsbevoegdheid". -/
@[artikel "2" 1]
def art2_lid1_gewaarborgd (kind rechtsbevoegdheid : Bool) : Bool := kind && rechtsbevoegdheid

/-- De uitgewerkte rechten. -/
@[artikel "3" 1, artikel "6"]
inductive Recht where
  /-- Art. 3 lid 1: de belangen van het kind vormen de eerste overweging. -/
  | belangenEersteOverweging
  /-- Art. 6 lid 1: het inherente recht op leven. -/
  | leven
  /-- Art. 6 lid 2: overleven en ontwikkeling, in de ruimst mogelijke mate. -/
  | overlevenEnOntwikkeling
  deriving DecidableEq, Repr

/-- De staat schendt het verdrag jegens dit kind (de laatste invoer is een open norm). -/
@[artikel "2" 1]
def schendtJegens (kind rechtsbevoegdheid : Bool) (nietGewaarborgd : Recht → Bool) : Bool :=
  art2_lid1_gewaarborgd kind rechtsbevoegdheid &&
    (nietGewaarborgd .belangenEersteOverweging || nietGewaarborgd .leven ||
      nietGewaarborgd .overlevenEnOntwikkeling)

end Wetgeving.IVRK
