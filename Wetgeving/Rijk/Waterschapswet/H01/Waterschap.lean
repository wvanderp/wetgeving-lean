import Wetgeving.Rijk.Omgevingswet.H02.Waterschap

/-!
# Waterschapswet, art. 1, 2 en 10: het waterschap, zijn taken en zijn organen

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Art. 10 lid 1: de organen van het waterschapsbestuur. Het reglement kan ze anders noemen, zoals "verenigde vergadering" of "dijkgraaf". -/
@[artikel "10" 1]
inductive Orgaan where
  | algemeenBestuur | dagelijksBestuur | voorzitter
  deriving DecidableEq, Repr

/-- Art. 10 lid 1: de drie organen, in de volgorde van de wet. -/
@[artikel "10" 1]
def art10_organen : List Orgaan := [.algemeenBestuur, .dagelijksBestuur, .voorzitter]

/-- Art. 10 lid 2: van welke organen is de voorzitter voorzitter? Van beide besturen. -/
@[artikel "10" 2]
def art10_lid2_zitVoor : Orgaan → Bool
  | .algemeenBestuur | .dagelijksBestuur => true
  | .voorzitter => false

/-- Elk orgaan staat er één keer in, en elk bestuur met een vergadering heeft dezelfde voorzitter. -/
theorem art10_volledig (o : Orgaan) : art10_organen.count o = 1 ∧ (art10_lid2_zitVoor o = true ↔ o ≠ .voorzitter) := by cases o <;> decide

/-- De taken van een waterschap (art. 1 lid 2 en 3). -/
@[artikel "1" 2, artikel "1" 3]
inductive Taak where
  /-- Lid 2: het beheer van watersystemen. -/
  | watersysteembeheer
  /-- Lid 3: het voorkomen van schade door muskus- en beverratten. -/
  | muskusEnBeverratten
  /-- Lid 2: zuivering van stedelijk afvalwater uit het vuilwaterriool (art. 2.17 Omgevingswet). -/
  | zuivering
  /-- Lid 2: zuivering van stedelijk afvalwater uit een ander passend systeem dat door of namens het waterschap wordt beheerd (art. 2.16 lid 3 Omgevingswet). -/
  | zuiveringAnderSysteem
  /-- Lid 2, tweede volzin: het beheer van wegen. -/
  | wegenbeheer
  /-- Lid 2, tweede volzin: een andere "waterstaatsaangelegenheid", zoals vaarwegen. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 1 lid 2: de taak van art. 2.17 Omgevingswet waarop zij rust; `none`: die wet draagt haar niet op. -/
@[artikel "1" 2, artikel "1" 3]
def Taak.volgensOmgevingswet : Taak → Option Omgevingswet.Waterschapstaak
  | .watersysteembeheer | .muskusEnBeverratten => some (.watersystemen true)
  | .zuivering => some .zuivering
  | .wegenbeheer => some (.wegen true)
  /- Een ander passend systeem noemt art. 2.17 niet; art. 2.16 lid 3 laat het toe. -/
  | .zuiveringAnderSysteem | .andere => none

/-- Art. 1 lid 2, eerste volzin, en lid 3: hoort de taak bij elk waterschap? De bestrijding van ratten is deel van het watersysteembeheer. -/
@[artikel "1" 2, artikel "1" 3]
def Taak.kerntaak : Taak → Bool
  | .watersysteembeheer | .muskusEnBeverratten | .zuivering | .zuiveringAnderSysteem => true
  | .wegenbeheer | .andere => false

/-- Art. 1 lid 2 en 2 lid 2: mag het reglement deze taak zo regelen? Een kerntaak weglaten kan alleen als zij niet te verenigen is met een goede organisatie van de waterstaatkundige verzorging; een andere taak is vrij. -/
@[artikel "1" 2, artikel "2" 2]
def Taak.regelingMag (t : Taak) (opgedragen onverenigbaarMetGoedeOrganisatie : Bool) : Bool := opgedragen || !t.kerntaak || onverenigbaarMetGoedeOrganisatie

/-- **Provinciale staten kunnen een waterschap wegen laten beheren, maar hoeven dat niet; het waterbeheer en de zuivering moeten zij het geven.** -/
theorem taak_keuze (o : Bool) : Taak.wegenbeheer.regelingMag false o = true ∧ Taak.watersysteembeheer.regelingMag false o = o ∧ Taak.muskusEnBeverratten.regelingMag false o = o ∧
    Taak.zuivering.regelingMag false o = o ∧ Taak.zuiveringAnderSysteem.regelingMag false o = o ∧ (∀ t : Taak, t.regelingMag true o = true) := by
  cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, fun t => by cases t <;> rfl⟩

/-- **Neemt een gemeente de zuivering over, dan staat zij nog wel in art. 1 als taak van het waterschap.** Art. 2.17 lid 3 Omgevingswet laat dat toe bij gezamenlijk besluit. Het waterbeheer en de wegen kunnen zo niet naar de gemeente. Een ander systeem dan
het riool rust op art. 2.16 lid 3 van die wet. -/
theorem taak_omgevingswet (g d : Bool) : (Taak.zuivering.volgensOmgevingswet.map (·.bijWaterschap g d)) = some (!(g && d)) ∧ (Taak.watersysteembeheer.volgensOmgevingswet.map (·.bijWaterschap g d)) = some true ∧
    (Taak.wegenbeheer.volgensOmgevingswet.map (·.bijWaterschap g d)) = some true ∧ Taak.zuivering.kerntaak = true ∧ Taak.zuiveringAnderSysteem.volgensOmgevingswet = none ∧ (Omgevingswet.Afvoer.anderSysteem true).toegestaan = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1 lid 1: is het lichaam een waterschap? Een openbaar lichaam met de waterstaatkundige verzorging van een bepaald gebied als doel. -/
@[artikel "1" 1]
def art1_isWaterschap (openbaarLichaam waterstaatkundigeVerzorging bepaaldGebied : Bool) : Bool := openbaarLichaam && waterstaatkundigeVerzorging && bepaaldGebied

theorem art1_elkeEis (a b c : Bool) : art1_isWaterschap a b c = true ↔ a = true ∧ b = true ∧ c = true := by simp [art1_isWaterschap, and_assoc]

end Wetgeving.Waterschapswet
