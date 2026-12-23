import Basis.Verwijzing

/-!
# Vreemdelingenwet 2000, art. 72: wat met een beschikking gelijkstaat

Bron: BWBR0011823, toestand 1 januari 2024 (`BWBR0011823_2024-01-01_0.xml`), geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0011823/2024-02-09>

Lid 1 (de afdeling geldt niet voor asiel) en lid 4 (kennisgevingen van art. 62a en 62b) staan er niet in.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Art. 72 lid 3: een handeling van een bestuursorgaan "ten aanzien van een vreemdeling als zodanig" staat
gelijk met een beschikking. Volgens de wetsgeschiedenis (Kamerstukken II 1998/99, 26 732, nr. 3, p. 71)
gaat het om handelingen ter uitvoering van deze wet; dat is hier de betekenis van "als zodanig". -/
@[artikel "72" 3]
def art72_lid3_gelijkgesteld (doorBestuursorgaan jegensVreemdeling terUitvoeringVanDezeWet : Prop) : Prop :=
  doorBestuursorgaan ∧ jegensVreemdeling ∧ terUitvoeringVanDezeWet

end Wetgeving.Vreemdelingenwet2000
