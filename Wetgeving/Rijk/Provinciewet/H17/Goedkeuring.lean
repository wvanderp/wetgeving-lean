import Wetgeving.Rijk.Gemeentewet.H16.Goedkeuring
import Wetgeving.Rijk.Provinciewet.H01.Begripsbepalingen

/-!
# Provinciewet, hoofdstuk XVII: goedkeuring (art. 253 en 259)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 253 lid 1: kan een beslissing van het provinciebestuur op deze grondslag goedkeuring nodig hebben? "slechts … in bij de wet bepaalde gevallen": een lagere regeling, ook krachtens de wet, is niet genoeg. -/
@[artikel "253" 1]
def art253_grondslagGeldig (g : Grondwet.Grondslag) : Bool := Grondwet.bijDeWet g

/-- **Art. 253 is strenger dan de Grondwet en de Awb**: die laten goedkeuring ook krachtens de wet toe. Voor een gemeente kan ook een provinciale verordening krachtens de wet goedkeuring eisen. -/
theorem art253_strenger : art253_grondslagGeldig .wet = true ∧ art253_grondslagGeldig .krachtensWet = false ∧ Grondwet.art132_lid3_goedkeuringVereist .krachtensWet = true ∧ Awb.art10_26_goedkeuringsplichtGeldig true = true ∧
    (Gemeentewet.Goedkeuringsgrondslag.provincialeVerordening true).geldig = true := by decide

/-- Art. 253 lid 2: zonder vereiste goedkeuring werkt een besluit niet, en een andere beslissing, zoals een privaatrechtelijke, ook niet: afdeling 10.2.1 Awb geldt dan overeenkomstig. -/
@[artikel "253" 2]
def art253_lid2_kanWerken (_ : Gemeentewet.GoedTeKeuren) (goedkeuringVereist goedgekeurd : Bool) : Bool := Awb.art10_25_kanInWerkingTreden goedkeuringVereist goedgekeurd

/-- Art. 259 lid 1: een beslissing die goedkeuring bij koninklijk besluit nodig heeft, gaat naar de minister wie het aangaat. -/
@[artikel "259" 1]
def art259_lid1_toezendenAan : Minister := .wieHetAangaat

/-- Art. 259 lid 2 en 3: is het onthouden van goedkeuring in orde? De gronden kloppen, de voordracht is mede van de minister van BZK, en er is overleg geboden waarop de motivering ingaat (art. 10:30 Awb). Over het horen van de Raad van State zegt
lid 3 alleen dat art. 27d van die wet overeenkomstig geldt. -/
@[artikel "259" 2, artikel "259" 3]
def art259_onthoudingInOrde (o : Gemeentewet.Goedkeuringsonthouding) : Bool :=
  o.gronden.toegestaan && o.voordrachtMedeDoorBzk && Awb.Goedkeuringsbesluit.toegestaan o.overleg.isSome o.motiveringNoemtOverleg .onthouden

vereist WetOpDeRaadVanState art "27d" voor art259_onthoudingInOrde omdat "van overeenkomstige toepassing; of de Raad van State daarmee moet worden gehoord"

/-- Een voorbeeld waarbij de Raad van State niet is gehoord en het overleg pas daarna kwam. -/
def zonderRaadVanState : Gemeentewet.Goedkeuringsonthouding := ⟨{ strijdMetRecht := true, wettelijkeGrond := false }, true, false, some 20, 10, true⟩

/-- **Voor een gemeente schrijft de wet uit dat de Raad van State vooraf wordt gehoord, voor een provincie is die zin er niet.** Onthouding van goedkeuring voldoet dan aan art. 259 waar zij aan art. 266 Gemeentewet niet voldoet. De andere eisen tellen in
beide wetten. -/
theorem art259_raadVanState (m : Bool) : art259_onthoudingInOrde zonderRaadVanState = true ∧ zonderRaadVanState.inOrde = false ∧ art259_onthoudingInOrde { zonderRaadVanState with voordrachtMedeDoorBzk := false } = false ∧
    art259_onthoudingInOrde { zonderRaadVanState with overleg := none } = false ∧ art259_onthoudingInOrde { zonderRaadVanState with motiveringNoemtOverleg := m } = m ∧
    art259_onthoudingInOrde { zonderRaadVanState with gronden := { strijdMetRecht := false, wettelijkeGrond := false } } = false := by cases m <;> decide

end Wetgeving.Provinciewet
