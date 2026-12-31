import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Uitvoering

/-!
# Een onderbewindstelling in het handelsregister (art. 11 lid 2)
-/

namespace Wetgeving.WetEconomischeDelicten

/-- Art. 11 lid 2 "met toepassing van het krachtens de Handelsregisterwet 2007 bepaalde". **Interpretatie:** staat de onderneming volgens art. 5 van die wet niet in het register,
dan valt er niets in te schrijven en volstaan de Staatscourant en een nieuwsblad. -/
@[artikel "11" 2]
def art11_lid2_inOrde (o : Art11_Openbaarmaking) (e : Handelsregisterwet2007.Eigenaar) (inNederland vestiging nederlandsePv : Bool) : Bool :=
  if Handelsregisterwet2007.art5_inschrijfplicht e inNederland vestiging nederlandsePv then o.volledig else { o with handelsregister := true }.volledig

/-- **Een bewind over een Nederlandse zaak hoort altijd in het handelsregister**, van wie de zaak ook is. Alleen bij een buitenlandse rechtspersoon zonder vestiging hier valt dat weg, en
dan nog blijven Staatscourant en nieuwsblad nodig. -/
theorem art11_lid2_handelsregister (o : Art11_Openbaarmaking) (e : Handelsregisterwet2007.Eigenaar) (p : Bool) :
    (Handelsregisterwet2007.art5_inschrijfplicht e true true p = true ∧ art11_lid2_inOrde o e true true p = o.volledig) ∧
      Handelsregisterwet2007.art5_inschrijfplicht .buitenlandseRechtspersoon false false p = false ∧
      art11_lid2_inOrde o .buitenlandseRechtspersoon false false p = (o.staatscourant && decide (1 ≤ o.nieuwsbladen)) := by
  refine ⟨⟨by cases e <;> rfl, by cases e <;> rfl⟩, rfl, ?_⟩
  simp [art11_lid2_inOrde, Handelsregisterwet2007.art5_inschrijfplicht, Art11_Openbaarmaking.volledig]

end Wetgeving.WetEconomischeDelicten
