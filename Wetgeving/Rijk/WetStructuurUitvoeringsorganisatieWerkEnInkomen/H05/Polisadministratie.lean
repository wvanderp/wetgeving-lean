import Basis.Verwijzing

/-!
# Wet structuur uitvoeringsorganisatie werk en inkomen: de polisadministratie (art. 33 lid 2, 3, 4 en 9)

Bron: BWBR0013060, toestand 2026-07-01.
-/

namespace Wetgeving.WetStructuurUitvoeringsorganisatieWerkEnInkomen

/-- Art. 33 lid 2: de gegevens in de polisadministratie, per onderdeel. -/
@[artikel "33" 2]
inductive Polisgegeven where
  /-- a: arbeidsverhouding, uitkeringsverhouding, loon en premies. -/
  | a_arbeidsverhouding
  /-- b: gegevens waarop een besluit over een uitkering wordt gebaseerd. -/
  | b_besluiten
  /-- c: vrijwillig verzekerden. -/
  | c_vrijwilligVerzekerd
  /-- d: loon en inhoudingen ten behoeve van de Belastingdienst. -/
  | d_loonbelasting
  /-- e: statistiek. -/
  | e_statistiek
  deriving DecidableEq, Repr

/-- Wie verantwoordelijk is voor de verwerking. -/
inductive Verantwoordelijke where
  | uwv | ministerVanFinancien | centraalBureauStatistiek
  deriving DecidableEq, Repr

/-- Art. 33 lid 3 en 4: de verwerkingsverantwoordelijke. -/
@[artikel "33" 3, artikel "33" 4]
def art33_verantwoordelijke : Polisgegeven → Verantwoordelijke
  | .a_arbeidsverhouding | .b_besluiten | .c_vrijwilligVerzekerd => .uwv
  | .d_loonbelasting => .ministerVanFinancien
  | .e_statistiek => .centraalBureauStatistiek

/-- Art. 33 lid 9: het UWV verstrekt de minister en de bestuursorganen van art. 62, 72 en 73 lid 7 de gegevens "op grond van het tweede lid,
onderdelen a tot en met c". -/
@[artikel "33" 9]
def art33_lid9_verstrekt : Polisgegeven → Bool
  | .a_arbeidsverhouding | .b_besluiten | .c_vrijwilligVerzekerd => true
  | .d_loonbelasting | .e_statistiek => false

/-- **Het UWV verstrekt op grond van lid 9 precies de gegevens waarvoor het zelf verantwoordelijk is.** Voor de andere is het alleen verwerker. -/
theorem art33_verstrektEigenGegevens (g : Polisgegeven) : art33_lid9_verstrekt g = true ↔ art33_verantwoordelijke g = .uwv := by
  cases g <;> decide

end Wetgeving.WetStructuurUitvoeringsorganisatieWerkEnInkomen
