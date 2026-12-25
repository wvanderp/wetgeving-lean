import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Reikwijdte
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H02.Verkeer
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Advisering
import Wetgeving.Rijk.Grondwet.H01.Proces
import Wetgeving.Rijk.Grondwet.H04.Colleges

/-!
# De Algemene wet bestuursrecht en de Grondwet

De Raad van State wordt gehoord omdat de Grondwet dat eist (art. 73 lid 1); de Awb laat dat twee keer met rust. Voor bijstand
gaat de Awb juist verder dan de Grondwet.
-/

namespace Wetgeving.Awb

/-- **Ook voor een Europese verplichting moet de Raad van State worden gehoord.** Art. 1:7 lid 1 schrapt andere adviesplichten als een
besluit alleen een bindend EU-besluit uitvoert, maar lid 2 zondert de Raad van State uit. Dat moest ook: art. 73 lid 1 Grondwet laat bij
een algemene maatregel van bestuur alleen een uitzondering toe die in de wet staat. -/
theorem art1_7_grondwet73 (u : EuUitvoering) (h : u.vrijgesteld = true) :
    art1_7_voorschriftGeldt .advies u = false ∧ art1_7_voorschriftGeldt .raadVanState u = true ∧
    Grondwet.art73_lid1_moetHoren .geen .algemeneMaatregelVanBestuur = true := by
  simp [art1_7_voorschriftGeldt, h, Grondwet.art73_lid1_moetHoren, Grondwet.bijDeWet]

/-- **De adviesregels van afdeling 3.3 gelden nooit voor de Raad van State**, ook niet waar art. 73 lid 1 Grondwet zijn advies verplicht
stelt, zoals bij een wetsvoorstel. De termijn van art. 3:6 bindt de Raad dus niet. -/
theorem art3_5_grondwet73 (r : Art3_5_Raadgever) (h : r.horenRaadVanState = true) :
    afdeling3_3_geldt .wetsvoorstel r = false ∧ Grondwet.art73_lid1_moetHoren .geen .voorstelVanWet = true := by
  simp [afdeling3_3_geldt, h, Grondwet.art73_lid1_moetHoren, Grondwet.bijDeWet]

/-- **In bezwaar komt het recht op bijstand uit de Awb, niet uit de Grondwet.** Art. 18 lid 1 Grondwet noemt alleen de rechter en het
administratief beroep. Art. 2:1 lid 2 geldt voor elk verkeer met een bestuursorgaan; wie alleen bijstaat, hoeft geen machtiging te
tonen. -/
theorem art2_1_grondwet18 (h : Hulppersoon) (hb : h.rol = .bijstand) (verlangd overgelegd : Bool) :
    Grondwet.art18_lid1_bijstand .bezwaar = false ∧ art2_1_kanOptreden h false verlangd overgelegd = true := by
  simp [Grondwet.art18_lid1_bijstand, art2_1_kanOptreden, art2_1_lid3_machtigingInOrde, hb]

end Wetgeving.Awb
