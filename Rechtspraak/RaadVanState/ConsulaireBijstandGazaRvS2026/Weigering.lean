import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Belangenafweging
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Gelijkstelling
import Wetgeving.Rijk.Grondwet.H06.Rechtspraak
import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Rechtsmiddelen
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Bevoegdheid

/-!
# ABRvS 9 september 2026: de weigering van consulaire bijstand is geen besluit

Bron: [ECLI:NL:RVS:2026:5234](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2026:5234), gevolgd in
[ECLI:NL:RVS:2026:5359](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2026:5359). De feiten hieronder
zijn de vaststellingen van de Afdeling; de gevolgen berekent de wet.
-/

namespace Rechtspraak.ConsulaireBijstandGazaRvS2026

open Wetgeving Awb

/-- Rov. 6.2 en 6.3: de weigering per e-mail komt van de minister, maar is geen publiekrechtelijke
rechtshandeling: een specifieke grondslag ontbreekt en de minister heeft de taak niet welbewust en ondubbelzinnig
aan zich getrokken. -/
@[overweging "6.2", overweging "6.3"]
def weigering : Besluitfeiten where
  doorBestuursorgaan := True
  schriftelijk := True
  publiekrechtelijkeRechtshandeling := False
  algemeneStrekking := False

/-- Rov. 7.3: de Vw 2000 regelt niet hoe iemand bij de vertegenwoordiging komt. De weigering is dus geen
handeling ter uitvoering van die wet. -/
@[overweging "7.3"]
def terUitvoeringVanVw2000 : Prop := False

/-- Rov. 6.3: geen besluit. -/
theorem geenBesluit : ¬ art1_3_besluit weigering := fun h => h.2.2

/-- Rov. 7.3: ook geen gelijkgestelde handeling (art. 72 lid 3 Vw 2000). -/
theorem geenVreemdelingrechtelijkeHandeling (b v : Prop) :
    ¬ Vreemdelingenwet2000.art72_lid3_gelijkgesteld b v terUitvoeringVanVw2000 := fun h => h.2.2

/-- Rov. 9: de bestuursrechter is niet bevoegd over de weigering te oordelen. -/
theorem nietNaarBestuursrechter (belanghebbende : Prop) :
    ¬ art8_1_beroepMogelijk belanghebbende (.handeling weigering) :=
  geenBeroep_zonderRechtshandeling _ _ id

/-- Rov. 6.5 en 9: wie stelt dat de weigering onrechtmatig is, kan naar de burgerlijke rechter (art. 112 lid 1
Grondwet en art. 42 Wet RO). De wettelijke uitzondering waar het om gaat, is de weg naar de bestuursrechter. -/
theorem welNaarBurgerlijkeRechter (belanghebbende geschilOverBurgerlijkRecht : Prop)
    (h : geschilOverBurgerlijkRecht) :
    WetOpDeRechterlijkeOrganisatie.art42_rechtbank
      (Grondwet.art112_lid1_rechterlijkeMacht geschilOverBurgerlijkRecht False)
      (art8_1_beroepMogelijk belanghebbende (.handeling weigering)) :=
  ⟨.inl h, nietNaarBestuursrechter _⟩

/-- Juist omdat de weigering geen besluit is, werkt art. 3:4 Awb door via art. 3:1 lid 2, tenzij de aard van de
handeling zich verzet. De Afdeling kwam aan dit punt niet toe (rov. 8). -/
theorem afweging_overeenkomstig (aardVerzetZich : Prop) (h : ¬ aardVerzetZich) :
    art3_1_lid2_overeenkomstig weigering aardVerzetZich := ⟨trivial, geenBesluit, h⟩

end Rechtspraak.ConsulaireBijstandGazaRvS2026
