import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Kalender

/-!
# Comptabiliteitswet 2016, hoofdstuk 10: evaluatie, overgangsrecht en Caribisch Nederland (art. 10.1–10.3 en 10.5–10.7)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Art. 10.7: de dag van inwerkingtreding, bij koninklijk besluit bepaald: 1 januari 2018 (zo vermeldt de officiële bron). -/
@[artikel "10.7"]
def inwerkingtreding : Datum := ⟨2018, 1, 1⟩

/-- Art. 10.1: het verslag over de effecten van de wet: binnen vijf jaar. -/
@[artikel "10.1"]
def evaluatieUiterlijk : Dag := Kalender.jarenLater inwerkingtreding.nr 5

/-- Zaken uit de tijd van de Comptabiliteitswet 2001 (art. 10.2 lid 1). -/
@[artikel "10.2" 1, artikel "10.2" 2]
inductive OudeZaak where
  /-- a: een begroting met wat erbij hoort, ook de wijzigingen, het jaarverslag en de rapporten. -/
  | begroting
  /-- b: een aanwijzing als agentschap. -/
  | agentschap
  /-- c: een aanwijzing om bij de schatkist te bankieren of geld uit te zetten. -/
  | schatkistbankieren
  /-- d. -/
  | rechtshandeling
  /-- e: een toegepaste bevoegdheid van de Rekenkamer. -/
  | rekenkamer
  deriving DecidableEq, Repr

/-- Art. 10.2 lid 1 en 10.6: geldt de ingetrokken Comptabiliteitswet 2001 nog? Als de indiening, het besluit of de handeling van vóór de inwerkingtreding is. -/
@[artikel "10.2" 1, artikel "10.6"]
def oudeWetGeldt (_ : OudeZaak) (verricht : Datum) : Bool := decide (verricht.nr < inwerkingtreding.nr)

/-- Art. 10.2 lid 2: geldt deze wet? Lid 2 zondert alleen a, d en e uit, niet b en c. -/
@[artikel "10.2" 2]
def nieuweWetGeldt (z : OudeZaak) (verricht : Datum) : Bool := decide (inwerkingtreding.nr ≤ verricht.nr) || z == .agentschap || z == .schatkistbankieren

/-- Art. 10.3: op welke artikelen van deze wet een oud besluit mede berust. -/
@[artikel "10.3"]
def medeOp : OudeZaak → List String
  | .agentschap => ["2.20"]
  | .schatkistbankieren => ["5.2", "5.3", "5.4", "5.7"]
  | _ => []

/-- **Een oud agentschap leeft onder twee wetten tegelijk.** De aanwijzingen uit lid 1 onder b en c vallen onder het oude recht én onder het nieuwe, en juist die twee krijgen in art. 10.3 een nieuwe grondslag. Voor de rest geldt altijd precies één wet. -/
theorem overgang_tweeWetten (z : OudeZaak) (d : Datum) (h : d.nr < inwerkingtreding.nr) : oudeWetGeldt z d = true ∧ (nieuweWetGeldt z d = true ↔ medeOp z ≠ []) := by
  have h' : ¬ inwerkingtreding.nr ≤ d.nr := Nat.not_le.2 h
  refine ⟨decide_eq_true h, ?_⟩
  cases z <;> simp [nieuweWetGeldt, medeOp, h']

/-- Art. 10.3: een oud agentschap steunt voortaan mede op art. 2.20, een oude bankaanwijzing op art. 5.2, 5.3, 5.4 en 5.7. Het verbod op speculeren (art. 5.8) staat er niet bij: dat geldt rechtstreeks. -/
theorem medeOp_artikelen : medeOp .agentschap = ["2.20"] ∧ medeOp .schatkistbankieren = ["5.2", "5.3", "5.4", "5.7"] ∧ (medeOp .schatkistbankieren).contains "5.8" = false := by decide

/-- Na de inwerkingtreding geldt voor alles alleen de nieuwe wet. -/
theorem overgang_nieuw (z : OudeZaak) (d : Datum) (h : inwerkingtreding.nr ≤ d.nr) : oudeWetGeldt z d = false ∧ nieuweWetGeldt z d = true := by
  have h' : ¬ d.nr < inwerkingtreding.nr := Nat.not_lt.2 h
  exact ⟨decide_eq_false h', by simp [nieuweWetGeldt, h]⟩

/-- **De Comptabiliteitswet 2016 geldt pas voor begroting 2019.** Die voor 2018 was op Prinsjesdag 2017 ingediend, drie maanden voordat de wet inging. Ook het jaarverslag over 2018, van mei 2019, volgde dus nog de wet van 2001. -/
theorem eersteBegroting2019 (r : Dag) : Kalender.datumVan (Cyclusstuk.begrotingswetten.uiterlijk 2018 r false) = ⟨2017, 9, 19⟩ ∧ nieuweWetGeldt .begroting ⟨2017, 9, 19⟩ = false ∧ Kalender.datumVan (Cyclusstuk.begrotingswetten.uiterlijk 2019 r false) = ⟨2018, 9, 18⟩ ∧ nieuweWetGeldt .begroting ⟨2018, 9, 18⟩ = true ∧
    evaluatieUiterlijk = Datum.nr ⟨2023, 1, 1⟩ := by
  refine ⟨?_, by decide +kernel, ?_, by decide +kernel, by decide +kernel⟩
  · show Kalender.datumVan (Grondwet.art65_derdeDinsdag 2017) = _; decide +kernel
  · show Kalender.datumVan (Grondwet.art65_derdeDinsdag 2018) = _; decide +kernel

/-- Waar een bevoegdheid uit deze wet kan worden gebruikt (art. 10.5). -/
@[artikel "10.5"]
inductive Gebied where
  | europeesNederland | caribischNederland
  /-- Aruba, Curaçao en Sint Maarten zijn eigen landen met een eigen rekenkamer. -/
  | anderLand
  deriving DecidableEq, Repr

@[inherit_doc Gebied, artikel "10.5"]
def Gebied.bevoegd (g : Gebied) : Bool := g != .anderLand

/-- Op Bonaire kan de Rekenkamer onderzoek doen, op Curaçao niet. -/
theorem gebied_bonaire (g : Gebied) : g.bevoegd = false ↔ g = .anderLand := by cases g <;> decide

end Wetgeving.Comptabiliteitswet2016
