import Wetgeving.Rijk.Omgevingswet.H02.Waterschap
import Wetgeving.Rijk.Waterschapswet.H11.DagelijksBestuurEnVoorzitter
import Wetgeving.Waterschap.HollandseDelta.WaterschapsverordeningHollandseDelta.H02.Waterstaatswerken
import Wetgeving.Waterschap.HollandseDelta.WaterschapsverordeningHollandseDelta.H05.Wegen

/-!
# Waarop de waterschapsverordening steunt

De keur van vroeger rustte op art. 78 Waterschapswet: een eigen verordening. De waterschapsverordening rust volgens haar toelichting op art. 2.5 Omgevingswet: een wet die van het algemeen bestuur één verordening vordert. Voor de Waterschapswet is dat
medebewind (art. 56 lid 2). De onderhoudsplichten staan niet in de verordening, maar in de legger van art. 78 lid 2 Waterschapswet.
-/

namespace Wetgeving.WaterschapsverordeningHollandseDelta

/-- De bevoegdheid voor deze verordening, in de termen van art. 56 Waterschapswet: gevorderd bij wet (art. 2.5 Omgevingswet). -/
def grondslag : Waterschapswet.Bevoegdheidsbron := .gevorderd .wet

/-- **De verordening is medebewind, geen eigen regel van het waterschap.** Het algemeen bestuur moet haar vaststellen; het kan dat niet aan het dagelijks bestuur overlaten (art. 83 Waterschapswet). -/
theorem grondslag_medebewind : grondslag.soort = some .medebewind ∧ Waterschapswet.art78_magVerordenen true grondslag false = true ∧ Omgevingswet.art2_5_waterschapsverordening (Waterschapswet.art77_bevoegd none == .algemeenBestuur) true true = true ∧
    Waterschapswet.BevoegdheidAB.verordening.overdraagbaar false = false := by decide

/-- **Laat het algemeen bestuur de verordening liggen, dan voorziet het dagelijks bestuur**, en daarna de provincie. Bij een eigen keur zou niemand ingrijpen. -/
theorem grondslag_verzuim (s t : Bool) : (Waterschapswet.Verzuim.mk (grondslag.soort == some .medebewind) true false s t).voorziener = some (.orgaan .dagelijksBestuur) ∧ (Waterschapswet.Verzuim.mk false true false s t).voorziener = none := by cases s <;> cases t <;> decide

/-- De taak van het waterschap waar een hoofdstuk van de verordening bij hoort: hoofdstuk 2 bij waterstaatswerken, hoofdstuk 5 bij wegen. -/
def taakVanHoofdstuk : Nat → Option Waterschapswet.Taak
  | 2 => some .watersysteembeheer
  | 5 => some .wegenbeheer
  | _ => none

/-- **Hoofdstuk 5 over wegen kan alleen bestaan omdat dit waterschap wegen beheert.** Dat is geen kerntaak: de provincie draagt haar op (art. 1 lid 2 en 2 Waterschapswet, art. 2.17 lid 1 onder b Omgevingswet). Zonder die taak heeft het waterschap over wegen
niets te zeggen; de regels over water blijven dan staan. -/
theorem wegen_alleenMetTaak (o : Bool) : (taakVanHoofdstuk 5).map (·.kerntaak) = some false ∧ (taakVanHoofdstuk 2).map (·.kerntaak) = some true ∧ (taakVanHoofdstuk 5).map (·.regelingMag false o) = some true ∧ (Omgevingswet.Waterschapstaak.wegen false).bijWaterschap false false = false ∧
    (Waterschapswet.Bevoegdheidsbron.taak .wegenbeheer false).bevoegd = false := by cases o <;> decide

/-- **Wie zonder de nodige vergunning een werk in het beperkingengebied maakt, krijgt een last van het dagelijks bestuur** (art. 61 lid 2 Waterschapswet), en bij direct gevaar voor de dijk van de voorzitter (lid 3). -/
theorem handhaving (f : Art1_3_Feiten) (hb : f.binnenBeperkingengebied = true) (hw : f.beheerWaterschap = false) (ha : f.activiteit = .werk) : art2_128_vergunningplicht f = true ∧ Waterschapswet.bestuursdwangDoor false false = .orgaan .dagelijksBestuur ∧
    Waterschapswet.bestuursdwangDoor false (Waterschapswet.Noodsituatie.mk true true true true true).magIngrijpen = .orgaan .voorzitter := ⟨by simp [art2_128_vergunningplicht, hb, hw, ha], by decide, by decide⟩

/-- **De twee beperkingengebieden vallen niet samen**: graven in het gebied van een dijk is een activiteit bij een waterstaatswerk en niet bij een weg, tenzij daar ook een weg ligt. Beide gebieden wijst het waterschap zelf aan. -/
theorem gebieden_gescheiden {L : Type} (dijk weg : L → Bool) (p : L) : Omgevingswet.art1_1_beperkingengebiedactiviteitBij [art1_3_gebied dijk, art1_5_gebied weg] .waterstaatswerk p = dijk p ∧
    Omgevingswet.art1_1_beperkingengebiedactiviteitBij [art1_3_gebied dijk, art1_5_gebied weg] .weg p = weg p ∧ (art1_3_gebied dijk).aangewezenDoor = .waterschap ∧ (art1_5_gebied weg).aangewezenDoor = .waterschap := by
  simp [Omgevingswet.art1_1_beperkingengebiedactiviteitBij, Omgevingswet.Gebied.beperkingengebied, art1_3_gebied, art1_5_gebied]

end Wetgeving.WaterschapsverordeningHollandseDelta
