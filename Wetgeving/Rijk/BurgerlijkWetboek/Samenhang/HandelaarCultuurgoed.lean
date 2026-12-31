import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen

/-!
# Samenhang: de handelaar in cultuurgoederen (art. 3:87a lid 2 van het Burgerlijk Wetboek en art. 437 van het Wetboek van Strafrecht)

Art. 3:87a lid 2 geldt voor "een handelaar als bedoeld in artikel 437 van het Wetboek van Strafrecht". Beide artikelen vragen een register en de identiteit van de verkoper. De eisen lopen verder uiteen.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetboekVanStrafrecht (Art437_Aanwijzing Art437_Gedraging art437_lid1_handelaar art437_strafbaar)

/-- De overtredingen van art. 437 lid 1 die in een gebrekkige controle zitten: geen register (a) en geen identiteit (b). Een verklaring van bevoegdheid en het raadplegen van diefstalregisters vraagt art. 437 niet. -/
def Handelaarscontrole.overtredingen (c : Handelaarscontrole) : List Art437_Gedraging :=
  (if c.registerBijgehouden then [] else [.a_geenAantekening]) ++ (if c.identiteitVerkoper then [] else [.b_verwervenZonderIdentificatie])

/-- **Wie als handelaar zijn register of de identiteit van de verkoper verwaarloost, is strafbaar en krijgt ook geen vergoeding als het cultuurgoed volgens art. 3:86b wordt opgeëist**, hoe zorgvuldig de rechter hem verder ook vindt. Tegenover een EER-staat (art. 3:86a) geldt art. 3:87a lid 2 niet en kan hij de vergoeding houden. -/
theorem art3_87a_strafbaarEnOnzorgvuldig {P : Type} (amvb : Art437_Aanwijzing P) (p : P) (c : Handelaarscontrole) (g : Art437_Gedraging)
    (h : art437_lid1_handelaar amvb p) (hg : g ∈ c.overtredingen) :
    art437_strafbaar amvb p p False g True ∧ (∀ b m, Cultuurgoedzaak.vergoeding { eiser := .unesco true, zorgvuldigheid := { oordeelRechter := true, handelaar := some c }, billijk := b, minimum := m } = 0) ∧
    ∀ b m, Cultuurgoedzaak.vergoeding { eiser := .eerStaat true true, zorgvuldigheid := { oordeelRechter := true, handelaar := some c }, billijk := b, minimum := m } = max b m := by
  have hz : art3_87a_zorgvuldig { oordeelRechter := true, handelaar := some c } (.unesco true) = false := by
    cases hr : c.registerBijgehouden <;> cases hi : c.identiteitVerkoper <;> simp_all [Handelaarscontrole.overtredingen, art3_87a_zorgvuldig, Handelaarscontrole.volledig]
  exact ⟨⟨Or.inl h, trivial⟩, fun _ _ => by simp [Cultuurgoedzaak.vergoeding, hz], fun _ _ => rfl⟩

/-- **Andersom niet: een handelaar kan zich aan art. 437 houden en toch onzorgvuldig zijn**, bijvoorbeeld omdat hij de registers van gestolen kunst niet raadpleegde. -/
theorem art3_87a_strenger : let c : Handelaarscontrole := ⟨true, true, true, false⟩
    c.overtredingen = [] ∧ art3_87a_zorgvuldig { oordeelRechter := true, handelaar := some c } (.unesco true) = false := by decide

end Wetgeving.BurgerlijkWetboek
