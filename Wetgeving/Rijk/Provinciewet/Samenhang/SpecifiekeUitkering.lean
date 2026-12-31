import Wetgeving.Rijk.Gemeentewet.Samenhang.SpecifiekeUitkering
import Wetgeving.Rijk.Provinciewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Provinciewet.H14.Controle

/-! # Provinciewet en Financiële-verhoudingswet: plannen en controle bij specifieke uitkeringen (art. 108 lid 4 en 217 lid 3) -/

namespace Wetgeving.Provinciewet

/-- **Ook een provincie hoeft bij een tijdelijke uitkering geen plan voor een vijfde jaar te maken**; na vier jaar is de maatregel van bestuur waarop de uitkering berust vervallen. -/
theorem art108_lid4_evenLangAlsUitkering (w : Bool) :
    let i := Datum.nr ⟨2027, 1, 1⟩
    FinancieleVerhoudingswet.art17_lid4_verval i none = some (Kalender.jarenLater i 4) ∧
    art108_toegestaan .plan .gevraagdBijUitkering 4 w true = true ∧ art108_toegestaan .plan .gevraagdBijUitkering 5 w true = false := by
  refine ⟨by decide +kernel, ?_, ?_⟩ <;> cases w <;> decide

/-- Een fout met een specifieke uitkering telt bij een provincie net zo als bij een gemeente. -/
theorem art217_lid3_foutMetUitkering (v : Gemeentewet.Accountantsverklaring) (b : FinancieleVerhoudingswet.Bijdrage) (a : FinancieleVerhoudingswet.Aard) (nu : Dag)
    (r : FinancieleVerhoudingswet.Regelwijze) (h : FinancieleVerhoudingswet.art15a_specifiekeUitkering b = true) (h2 : FinancieleVerhoudingswet.art17_magZo a nu r = true) :
    verklaringGoedkeurend (v.metBijdrage b a nu r false) = false := by
  simp [verklaringGoedkeurend, Gemeentewet.Accountantsverklaring.metBijdrage, h, h2]

end Wetgeving.Provinciewet
