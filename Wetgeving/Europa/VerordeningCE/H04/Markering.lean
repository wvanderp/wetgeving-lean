import Basis.Verwijzing
/-!
# Verordening (EG) nr. 765/2008, art. 30 en bijlage II: de CE-markering

Bron: geconsolideerde Nederlandse tekst van 16 juli 2021 (CELEX 02008R0765-20210716), geldend op
9 februari 2024. <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02008R0765-20210716>
-/

namespace Wetgeving.VerordeningCE

/-- Een op een product aangebracht merkteken. -/
structure Markering where
  /-- Lid 1: aangebracht door de fabrikant of zijn gemachtigde. -/
  doorFabrikantOfGemachtigde : Bool
  /-- Bijlage II: de letters "CE" in de voorgeschreven vorm en verhoudingen. -/
  voorgeschrevenVorm : Bool
  hoogteMillimeter : Nat
  /-- Bijlage II punt 3: de specifieke wetgeving geeft zelf een afmeting; `true` als die in acht is
  genomen. -/
  eigenAfmetingInAcht : Option Bool := none
  deriving DecidableEq, Repr

/-- Bijlage II: vorm en, behalve als de specifieke wetgeving een afmeting geeft, minstens 5 mm. -/
def bijlageII_vorm (m : Markering) : Bool :=
  m.voorgeschrevenVorm && m.eigenAfmetingInAcht.getD (decide (5 ≤ m.hoogteMillimeter))

/-- Art. 30 lid 1 en 2: de markering is rechtsgeldig. `voorzien`: specifieke harmonisatiewetgeving
voorziet in CE-markering van dit product; op andere producten is zij verboden. -/
@[artikel "30"]
def art30_geldig (voorzien : Bool) (m : Markering) : Bool :=
  voorzien && m.doorFabrikantOfGemachtigde && bijlageII_vorm m

end Wetgeving.VerordeningCE
