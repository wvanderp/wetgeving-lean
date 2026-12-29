import Basis.Verwijzing
import Basis.Tijd

/-!
# Instellingsbesluit Interdepartementale Beheer- en Gezagsstructuur Koninklijke Marechaussee 2026

Bron: BWBR0053667, toestand 22 december 2026. <https://wetten.overheid.nl/BWBR0053667/2026-12-22>

Uitgewerkt zijn de overleggen, wie erin zitten en wie beslist als zij het niet eens worden. Wat een goede afstemming is (art. 3, 6 en 11),
is een oordeel.
-/

namespace Wetgeving.InstellingsbesluitMarechaussee2026

/-- Art. 2: de drie overleggen. -/
@[artikel "2"]
inductive Overleg where
  | bestuursraad | taakveldenberaad | ondersteuningseenheid
  deriving DecidableEq, Repr

/-- De functionarissen uit art. 5 lid 2 en 7. -/
@[artikel "5" 2, artikel "7" 1]
inductive Functie where
  | sgDefensie | sgJustitieEnVeiligheid
  | hoofdofficierLandelijkParket | hoofdofficierNoordHolland | hoofdofficierOostNederland
  | nctv | dgOndermijningPolitieVeiligheidsregios | dgMigratie | dgRechtshandhaving
  | dgBeleidDefensie | plvCommandantStrijdkrachten | plvCommandantMarechaussee | directeurOperaties
  deriving DecidableEq, Repr

/-- Bij wie een functionaris hoort. -/
inductive Herkomst where
  | openbaarMinisterie | justitieEnVeiligheid | defensie
  /-- Onderdeel van Defensie, maar hier de uitvoerder (art. 1 onder d). -/
  | marechaussee
  deriving DecidableEq, Repr

def Functie.herkomst : Functie → Herkomst
  | .hoofdofficierLandelijkParket | .hoofdofficierNoordHolland | .hoofdofficierOostNederland => .openbaarMinisterie
  | .sgJustitieEnVeiligheid | .nctv | .dgOndermijningPolitieVeiligheidsregios | .dgMigratie | .dgRechtshandhaving => .justitieEnVeiligheid
  | .sgDefensie | .dgBeleidDefensie | .plvCommandantStrijdkrachten => .defensie
  | .plvCommandantMarechaussee | .directeurOperaties => .marechaussee

/-- Art. 7 lid 1: de leden van het Nationaal Taakveldenberaad. -/
@[artikel "7" 1]
def art7_lid1_leden : List Functie :=
  [.hoofdofficierLandelijkParket, .hoofdofficierNoordHolland, .hoofdofficierOostNederland, .nctv,
   .dgOndermijningPolitieVeiligheidsregios, .dgMigratie, .dgRechtshandhaving, .dgBeleidDefensie, .plvCommandantStrijdkrachten,
   .plvCommandantMarechaussee, .directeurOperaties]

/-- Art. 5 lid 2 en 7 lid 2: de voorzitter. Voor de ondersteuningseenheid noemt het besluit er geen. -/
@[artikel "5" 2, artikel "7" 2]
def voorzitter : Overleg → Option Functie
  | .bestuursraad => some .sgDefensie
  | .taakveldenberaad => some .dgMigratie
  | .ondersteuningseenheid => none

/-- Art. 5 lid 2: bij afwezigheid neemt de secretaris-generaal van Justitie en Veiligheid de Bestuursraad over. Bij het Taakveldenberaad
gebeurt dat "in onderling overleg" (art. 7 lid 2). -/
@[artikel "5" 2]
def vasteVervanger : Overleg → Option Functie
  | .bestuursraad => some .sgJustitieEnVeiligheid
  | _ => none

/-- **Beheer en gezag leiden elk één overleg.** De Bestuursraad heeft een voorzitter van Defensie, het Taakveldenberaad een van Justitie en
Veiligheid. De voorzitter van het Taakveldenberaad is er zelf lid van. -/
theorem voorzitters_verdeeld :
    (voorzitter .bestuursraad).map Functie.herkomst = some .defensie ∧
      (voorzitter .taakveldenberaad).map Functie.herkomst = some .justitieEnVeiligheid ∧
      (∀ f, voorzitter .taakveldenberaad = some f → f ∈ art7_lid1_leden) ∧
      (vasteVervanger .bestuursraad).map Functie.herkomst = (voorzitter .taakveldenberaad).map Functie.herkomst := by
  refine ⟨rfl, rfl, ?_, rfl⟩
  intro f h; cases h; decide

/-- **In het Taakveldenberaad zijn Defensie en de marechaussee samen in de minderheid**: vier van de elf leden. -/
theorem art7_lid1_minderheid :
    art7_lid1_leden.length = 11 ∧
      (art7_lid1_leden.filter fun f => f.herkomst = .defensie || f.herkomst = .marechaussee).length = 4 := by decide

/-- **Art. 12 lid 1 rekent op een voorzitter die het besluit niet aanwijst**: alle drie de voorzitters kunnen derden uitnodigen, maar de
ondersteuningseenheid heeft er volgens art. 9 geen. -/
@[artikel "12" 1]
theorem art12_lid1_voorzitterOntbreekt : ∀ o, voorzitter o = none ↔ o = .ondersteuningseenheid := by intro o; cases o <;> decide

/-- Art. 5 lid 3, 7 lid 3 en 9 lid 2: hoe vaak per jaar ten minste. -/
@[artikel "5" 3, artikel "7" 3, artikel "9" 2]
def minimumPerJaar : Overleg → Nat
  | .bestuursraad => 2
  | .taakveldenberaad => 3
  | .ondersteuningseenheid => 12

/-- Hoe hoger het overleg, hoe minder vaak het hoeft samen te komen. -/
theorem minimumPerJaar_volgorde :
    minimumPerJaar .bestuursraad < minimumPerJaar .taakveldenberaad ∧
      minimumPerJaar .taakveldenberaad < minimumPerJaar .ondersteuningseenheid := by decide

/-! ## Wie beslist zonder consensus -/

/-- Hoe een onderwerp op tafel komt. -/
inductive Procedure where
  | gewoon
  /-- Art. 10. -/
  | spoed
  deriving DecidableEq, Repr

/-- Wat er met een onderwerp gebeurt. -/
inductive Uitkomst where
  /-- Het Taakveldenberaad is het eens. -/
  | taakveldenberaad
  /-- Art. 4 lid 4 en 6 lid 4: de Bestuursraad voorziet erin. -/
  | bestuursraad
  /-- Art. 10 lid 4: de marechaussee werkt door volgens de doorlopende prioritering. -/
  | doorlopendePrioritering
  deriving DecidableEq, Repr

/-- Art. 4 lid 4, 6 lid 4 en 10 lid 4: de uitkomst, met of zonder consensus. -/
@[artikel "4" 4, artikel "6" 4, artikel "10" 4]
def uitkomst (p : Procedure) (consensus : Bool) : Uitkomst :=
  if consensus then .taakveldenberaad else match p with
    | .gewoon => .bestuursraad
    | .spoed => .doorlopendePrioritering

/-- **Bij spoed beslist zonder consensus niemand: alles blijft zoals het was.** Alleen in de gewone procedure gaat het geschil naar de
Bestuursraad. -/
theorem zonderConsensus (p : Procedure) :
    (uitkomst p false = .bestuursraad ↔ p = .gewoon) ∧ (uitkomst p false = .doorlopendePrioritering ↔ p = .spoed) := by
  cases p <;> decide

/-- Art. 10 lid 1: uiterlijk zeven dagen na de start is er een overleg. -/
@[artikel "10" 1]
def art10_lid1_overlegUiterlijk (start : Dag) : Dag := start + 7

/-- Art. 10 lid 1: elke deelnemer van het Taakveldenberaad kan een spoedprocedure starten. -/
@[artikel "10" 1]
def art10_lid1_magStarten (f : Functie) : Bool := art7_lid1_leden.contains f

/-- De voorzitter van de Bestuursraad kan zelf geen spoedprocedure starten; zijn directeur-generaal in het Taakveldenberaad wel. -/
theorem art10_lid1_nietBestuursraad :
    art10_lid1_magStarten .sgDefensie = false ∧ art10_lid1_magStarten .sgJustitieEnVeiligheid = false ∧
      art10_lid1_magStarten .dgBeleidDefensie = true := by decide

/-- Een spoedoverleg komt binnen een week. Zonder spoed kan er tussen twee vergaderingen, bij het minimum van drie per jaar, een derde jaar zitten. -/
theorem art10_sneller (start : Dag) : art10_lid1_overlegUiterlijk start < start + 365 / minimumPerJaar .taakveldenberaad := by
  exact Nat.add_lt_add_left (by decide) start

/-! ## Bekostiging (art. 13) -/

/-- Een wijziging in taken of prioriteiten: welke gevolgen zijn uitdrukkelijk betrokken (art. 13 lid 3)? -/
@[artikel "13" 3]
structure Wijziging where
  financiering : Bool
  capaciteit : Bool
  middelen : Bool
  uitvoering : Bool
  deriving DecidableEq, Repr

/-- Art. 13 lid 3: alleen dan mag de wijziging worden doorgevoerd. -/
@[artikel "13" 3]
def art13_lid3_doorvoeren (w : Wijziging) : Bool := w.financiering && w.capaciteit && w.middelen && w.uitvoering

/-- Eén vergeten gevolg houdt de wijziging tegen. -/
theorem art13_lid3_allesNodig (w : Wijziging) : art13_lid3_doorvoeren w = true ↔ w = ⟨true, true, true, true⟩ := by
  obtain ⟨a, b, c, d⟩ := w; cases a <;> cases b <;> cases c <;> cases d <;> decide

end Wetgeving.InstellingsbesluitMarechaussee2026
