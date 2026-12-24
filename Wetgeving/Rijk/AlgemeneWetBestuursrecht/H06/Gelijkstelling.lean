import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen

/-!
# Awb, art. 6:2 en 8:1: waartegen beroep bij de bestuursrechter openstaat

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

De uitzonderingen van art. 8:3 tot en met 8:6 staan in `H08/Bevoegdheid.lean`.
-/

namespace Wetgeving.Awb

/-- Wat iemand aan de rechter voorlegt. -/
inductive Aangevochten where
  /-- Een beslissing of handeling, met de feiten van art. 1:3. -/
  | handeling (f : Besluitfeiten)
  /-- Art. 6:2 onder a: de schriftelijke weigering een besluit te nemen. -/
  | schriftelijkeWeigeringBesluit
  /-- Art. 6:2 onder b: het niet tijdig nemen van een besluit. -/
  | nietTijdigBesluit

/-- Art. 6:2: met een besluit gelijkgesteld. -/
@[artikel "6:2"]
def art6_2_gelijkgesteld : Aangevochten → Prop
  | .handeling _ => False
  | .schriftelijkeWeigeringBesluit | .nietTijdigBesluit => True

/-- Er ligt een besluit (art. 1:3) of iets dat daarmee gelijkstaat (art. 6:2). -/
@[artikel "8:1"]
def isBesluitOfGelijkgesteld (a : Aangevochten) : Prop :=
  art6_2_gelijkgesteld a ∨ ∃ f, a = .handeling f ∧ art1_3_besluit f

/-- Art. 8:1: "Een belanghebbende kan tegen een besluit beroep instellen bij de bestuursrechter." -/
@[artikel "8:1"]
def art8_1_beroepMogelijk (belanghebbende : Prop) (a : Aangevochten) : Prop :=
  belanghebbende ∧ isBesluitOfGelijkgesteld a

/-- Een handeling zonder publiekrechtelijke rechtshandeling opent de weg naar de bestuursrechter niet. -/
theorem geenBeroep_zonderRechtshandeling (b : Prop) (f : Besluitfeiten)
    (h : ¬ f.publiekrechtelijkeRechtshandeling) : ¬ art8_1_beroepMogelijk b (.handeling f) := by
  rintro ⟨_, h' | ⟨g, hg, hb⟩⟩
  · exact h'
  · cases hg; exact h hb.2.2

end Wetgeving.Awb
