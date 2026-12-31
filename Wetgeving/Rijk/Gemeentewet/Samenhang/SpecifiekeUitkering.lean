import Wetgeving.Rijk.FinancieleVerhoudingswet.H02.SpecifiekeUitkeringen
import Wetgeving.Rijk.Gemeentewet.H08.Verhouding
import Wetgeving.Rijk.Gemeentewet.H14.Controle

/-!
# Gemeentewet en Financiële-verhoudingswet: plannen en controle bij specifieke uitkeringen

Art. 110 lid 4 en 213 lid 3 onder b Gemeentewet verwijzen naar de specifieke uitkering van art. 17 Financiële-verhoudingswet.
-/

namespace Wetgeving.Gemeentewet

/-- **Een plan bij een tijdelijke uitkering kan zo lang worden gevraagd als de uitkering zonder wet kan bestaan: vier jaar.** Een vijfde jaar kan het Rijk niet vragen, en dan is
ook de maatregel van bestuur vervallen. Het voorbeeld begint op 1 januari 2027. -/
theorem art110_lid4_evenLangAlsUitkering (w : Bool) (nu : Dag) :
    let i := Datum.nr ⟨2027, 1, 1⟩
    FinancieleVerhoudingswet.art17_magZo { tijdelijk := true } nu .amvb = true ∧
    FinancieleVerhoudingswet.art17_lid4_verval i none = some (Kalender.jarenLater i 4) ∧
    art110_toegestaan .plan .gevraagdBijUitkering 4 w true = true ∧ art110_toegestaan .plan .gevraagdBijUitkering 5 w true = false := by
  refine ⟨rfl, by decide +kernel, ?_, ?_⟩ <;> cases w <;> decide

/-- Art. 213 lid 3 onder b: de verklaring, als bij deze bijdrage baten, lasten of balansmutaties al dan niet rechtmatig tot stand kwamen. Het onderdeel gaat alleen over specifieke
uitkeringen "als bedoeld in artikel 17". -/
@[artikel "213" 3]
def Accountantsverklaring.metBijdrage (v : Accountantsverklaring) (b : FinancieleVerhoudingswet.Bijdrage) (a : FinancieleVerhoudingswet.Aard) (nu : Dag)
    (r : FinancieleVerhoudingswet.Regelwijze) (rechtmatig : Bool) : Accountantsverklaring :=
  let telt := FinancieleVerhoudingswet.art15a_specifiekeUitkering b && FinancieleVerhoudingswet.art17_magZo a nu r
  { v with specifiekeUitkeringenRechtmatig := v.specifiekeUitkeringenRechtmatig && (rechtmatig || !telt) }

/-- **Een fout met een specifieke uitkering kost de gemeente haar goedkeurende verklaring; dezelfde fout met een subsidie die iedereen kan krijgen niet**, althans niet op grond van onderdeel b. -/
theorem art213_lid3_foutMetUitkering (v : Accountantsverklaring) (nu : Dag) :
    (v.metBijdrage {} {} nu .krachtensWet false).goedkeurend = false ∧
    (v.metBijdrage { zoalsIederAnder := true } {} nu .krachtensWet false).goedkeurend = v.goedkeurend := by
  simp [Accountantsverklaring.metBijdrage, Accountantsverklaring.goedkeurend, FinancieleVerhoudingswet.art15a_specifiekeUitkering, FinancieleVerhoudingswet.art17_magZo]

end Wetgeving.Gemeentewet
