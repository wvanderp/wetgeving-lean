import Basis.Verwijzing

/-!
# Wet onafhankelijke risicobeoordeling NVWA, art. 2 en 3: de taken en hun scheiding van de handhaving

Bron: BWBR0019795, toestand 2021-07-01.
<https://wetten.overheid.nl/BWBR0019795/2021-07-01>
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-- Waarover een risicobeoordeling gaat (art. 2 lid 1 onder a). -/
@[artikel "2" 1]
inductive Gebied where
  | voedingEnVoedsel
  | andereConsumentenproducten
  /-- Iets waarover deze wet niet gaat. -/
  | overig
  deriving DecidableEq, Repr

/-- Werk van de autoriteit, voor zover art. 2 en 3 het onderscheiden. -/
@[artikel "2" 1, artikel "3"]
inductive Werk where
  /-- Art. 2 lid 1 onder a. -/
  | risicobeoordeling (gebied : Gebied)
  /-- Art. 2 lid 1 onder b: wetenschappelijk onderzoek verrichten of laten verrichten. -/
  | onderzoek (tenBehoeveVanRisicobeoordeling : Bool)
  /-- Art. 2 lid 1 onder c. `aanleiding`: naar aanleiding van een risicobeoordeling of van onderzoek als bedoeld onder b. -/
  | advies (gevraagd aanleiding : Bool)
  /-- Art. 3: taken in het kader van de uitvoering. -/
  | uitvoering
  /-- Art. 3: toezicht op de naleving. -/
  | toezicht
  /-- Art. 3: een bestuurlijke boete opleggen. -/
  | boete
  /-- Art. 3: opsporing. -/
  | opsporing
  deriving DecidableEq, Repr

/-- Art. 2 lid 1: de wet "heeft uitsluitend betrekking op" deze taken. -/
@[artikel "2" 1]
def art2_lid1_taak : Werk → Bool
  | .risicobeoordeling g => g != .overig
  | .onderzoek tenBehoeve => tenBehoeve
  | .advies _ aanleiding => aanleiding
  | .uitvoering | .toezicht | .boete | .opsporing => false

/-- Een advies valt onder de waarborgen, ook als niemand erom vroeg. -/
theorem art2_lid1_ongevraagdAdvies (gevraagd aanleiding : Bool) :
    art2_lid1_taak (.advies gevraagd aanleiding) = aanleiding := rfl

/-- Art. 2 lid 2: deze taken worden uitgevoerd door de beoordelingseenheid, een "afzonderlijke eenheid binnen de autoriteit" (art. 1 onder d). -/
@[artikel "1", artikel "2" 2]
def art2_lid2_inOrde (w : Werk) (doorBeoordelingseenheid : Bool) : Bool := !art2_lid1_taak w || doorBeoordelingseenheid

/-- Een ander deel van de autoriteit mag geen risicobeoordeling over voedsel maken, maar wel toezicht houden. -/
theorem art2_lid2_buitenDeEenheid : art2_lid2_inOrde (.risicobeoordeling .voedingEnVoedsel) false = false ∧
    art2_lid2_inOrde (.risicobeoordeling .andereConsumentenproducten) false = false ∧ art2_lid2_inOrde .toezicht false = true := by decide

/-- Van welke minister het beleidsterrein is (art. 3). -/
@[artikel "3"]
inductive Beleidsterrein where
  | onzeMinister
  | volksgezondheidWelzijnSport
  | andereMinister
  deriving DecidableEq, Repr

/-- Art. 3: het werk dat een beoordelaar niet mag doen: uitvoering, toezicht, boeteoplegging en opsporing op het terrein van een van de twee
ministers. -/
@[artikel "3"]
def art3_uitgesloten (w : Werk) (t : Beleidsterrein) : Bool :=
  (w == .uitvoering || w == .toezicht || w == .boete || w == .opsporing) && t != .andereMinister

/-- Art. 3: het takenpakket van een ambtenaar is toegestaan. Wie een taak van art. 2 heeft, heeft daarnaast geen uitgesloten werk. -/
@[artikel "3"]
def art3_pakketToegestaan (pakket : List (Werk × Beleidsterrein)) : Bool :=
  !pakket.any (fun x => art2_lid1_taak x.1) || pakket.all fun x => !art3_uitgesloten x.1 x.2

/-- **Wie het risico beoordeelt, handhaaft niet.** -/
theorem art3_scheiding (pakket : List (Werk × Beleidsterrein)) (h : art3_pakketToegestaan pakket = true)
    (x y : Werk × Beleidsterrein) (hx : x ∈ pakket) (hy : y ∈ pakket) (taak : art2_lid1_taak x.1 = true) :
    art3_uitgesloten y.1 y.2 = false := by
  simp only [art3_pakketToegestaan, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at h
  rcases h with h | h
  · have : pakket.any (fun x => art2_lid1_taak x.1) = true := List.any_eq_true.2 ⟨x, hx, taak⟩
    rw [h] at this
    cases this
  · exact h y hy

/-- Elk van de vier soorten werk is uitgesloten, op beide terreinen. **Op het terrein van een derde minister geldt het verbod niet.** Naar de letter
mag een beoordelaar daar dus wel toezicht houden. -/
theorem art3_reikwijdte (g : Gebied) (hg : g ≠ .overig) (w : Werk) (hw : w ∈ [Werk.uitvoering, .toezicht, .boete, .opsporing]) :
    art3_pakketToegestaan [(.risicobeoordeling g, .onzeMinister), (w, .onzeMinister)] = false ∧
      art3_pakketToegestaan [(.risicobeoordeling g, .onzeMinister), (w, .volksgezondheidWelzijnSport)] = false ∧
      art3_pakketToegestaan [(.risicobeoordeling g, .onzeMinister), (w, .andereMinister)] = true := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> cases g <;> first | exact absurd rfl hg | decide

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
