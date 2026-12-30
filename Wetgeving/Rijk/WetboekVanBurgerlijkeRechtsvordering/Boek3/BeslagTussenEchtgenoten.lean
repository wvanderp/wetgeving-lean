import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, Boek 3: bewarende maatregelen tussen echtgenoten

Bron: BWBR0001827. Art. 768. <https://wetten.overheid.nl/BWBR0001827>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Wat een echtgenoot kan vragen om de gemeenschap veilig te stellen (art. 768 lid 1). -/
@[artikel "768" 1]
inductive Bewaarmaatregel where
  | verzegeling
  | boedelbeschrijving
  | waardering
  | conservatoirBeslag
  deriving DecidableEq, Repr

/-- Een verzoek om verlof (art. 768). Geregistreerde partners en wie dat of getrouwd was, tellen mee. -/
@[artikel "768" 1, artikel "768" 3]
structure Verlofverzoek where
  maatregel : Bewaarmaatregel
  /-- Zij zijn of waren gehuwd of geregistreerd in een gemeenschap van goederen. -/
  inGemeenschap : Bool
  /-- Lid 3: er is gegronde vrees dat de ander goederen wegmaakt, en de verzoeker toont dat aan. -/
  vreesVoorVerduistering : Bool := false
  deriving DecidableEq, Repr

/-- Art. 768 lid 1 en 3: kan de voorzieningenrechter verlof geven? Alleen voor beslag moet de vrees voor verduistering vaststaan. -/
@[artikel "768" 1, artikel "768" 3]
def Verlofverzoek.kan (v : Verlofverzoek) : Bool :=
  v.inGemeenschap && (v.maatregel != .conservatoirBeslag || v.vreesVoorVerduistering)

/-- Welke voorzieningenrechter bevoegd is (art. 768 lid 2). -/
@[artikel "768" 2]
inductive Verlofrechter where
  /-- Die van art. 700. -/
  | waarHetGoedIs
  /-- Die van de rechtbank waar het verzoek tot opheffing, scheiding of ontbinding loopt of het laatst liep. -/
  | waarHetVerzoekLoopt
  deriving DecidableEq, Repr

/-- Art. 768 lid 2: loopt er al een verzoek tot opheffing, scheiding of ontbinding, dan is die rechtbank bevoegd. -/
@[artikel "768" 2]
def art768_lid2_rechter (verzoekGedaan : Bool) : Verlofrechter := if verzoekGedaan then .waarHetVerzoekLoopt else .waarHetGoedIs

/-- **Verzegelen en opschrijven kan altijd, beslag alleen bij vrees voor verduistering.** Zonder gemeenschap kan niets van dit alles. -/
theorem art768_beslag (m : Bewaarmaatregel) (vrees : Bool) :
    ({ maatregel := .conservatoirBeslag, inGemeenschap := true, vreesVoorVerduistering := vrees } : Verlofverzoek).kan = vrees ∧
    ({ maatregel := .verzegeling, inGemeenschap := true } : Verlofverzoek).kan = true ∧
    ({ maatregel := m, inGemeenschap := false, vreesVoorVerduistering := vrees } : Verlofverzoek).kan = false := by
  cases m <;> cases vrees <;> decide

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
