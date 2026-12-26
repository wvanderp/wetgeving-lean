import Wetgeving.Rijk.Waterschapswet.H04.Vergoeding
import Wetgeving.Rijk.Waterschapswet.H06a.Ombudsman
import Wetgeving.Rijk.Waterschapswet.H08.Secretaris
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Commissies
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Treffen
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vergadering

/-!
# Waterschappen in een gemeenschappelijke regeling

Doen er alleen waterschappen mee (hoofdstuk III), dan komen de regels over vergaderen en vergoeden uit hun reglementen. Wat die reglementen zeggen, stelt de provincie vast; zij staan niet in Lean. Wat de Waterschapswet zelf regelt, rekent hier mee.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- De organen van art. 10 Waterschapswet onder hun gedeelde naam. -/
@[artikel "50" 1]
def Orgaan.vanWaterschap (o : Waterschapswet.Orgaan) : Orgaan := .vanGemeente o.alsGemeente

/-- Algemeen bestuur, dagelijks bestuur en voorzitter kunnen elk een regeling treffen, en geen twee vallen samen. -/
theorem Orgaan.vanWaterschap_volledig (o : Orgaan) : (Waterschapswet.art10_organen.filter (vanWaterschap · == o)).length = 1 ∧ vanWaterschap .algemeenBestuur = .vertegenwoordiging := by cases o <;> decide

/-- **Hoe waterschappen samen vergaderen, bepalen niet zij maar hun provincies**: art. 50a verwijst naar de reglementen, en een reglement stellen provinciale staten vast (art. 2 Waterschapswet). Met een gemeente of provincie erbij geldt een wet. -/
theorem bron_reglementen (h : Hoofdstuk) (v m : Bool) : (h.bron = .reglementen ↔ h = .waterschappen) ∧ Waterschapswet.art2_bevoegdGenomen .anderen v m = false ∧ Waterschapswet.art2_bevoegdGenomen .provincialeStaten v m = v := by
  refine ⟨by cases h <;> decide, ?_, ?_⟩ <;> cases v <;> cases m <;> rfl

/-- **Ook de ombudsman van een waterschap kan over een samenwerkingsverband gaan** (art. 50a lid 1 onder a): als de regeling hem aanwijst, en alleen als het waterschap er een heeft. -/
theorem ombudsman_waterschap (k : Waterschapswet.Klachtinstantie) : ombudsmanVan true = k.volgensAwb ↔ k ≠ .nationaleOmbudsman := by cases k <;> decide

/-- **Een waterschapsbestuurder krijgt in de gemeenschappelijke adviescommissie een vergoeding per vergadering**, maar geen andere extra's dan art. 32a lid 3 Waterschapswet toelaat (art. 50a lid 1 onder f). Een dagelijks bestuurder krijgt van zijn
eigen waterschap bezoldiging, geen vergoeding. -/
theorem adviescommissie_waterschap (g : Bool) : vergoedingAdviescommissieRaden true = [.vergaderingEnReis] ∧ Waterschapswet.art32a_recht false = [.werkEnKosten] ∧ Waterschapswet.art32a_recht true = [] ∧
    Waterschapswet.art32a_lid3_toegestaan (.vergoeding false) = false ∧ Waterschapswet.art32a_lid3_toegestaan (.anderVoordeel false true g) = g := by cases g <;> decide

end Wetgeving.WetGemeenschappelijkeRegelingen
