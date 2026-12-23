import Basis.Verwijzing
import Wetgeving.Europa.Dienstenrichtlijn.H01.Begrippen

/-!
# Dienstenwet, art. 1 en 2: toepassingsgebied

Bron: BWBR0026759, toestand 1 juli 2021, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0026759/2024-02-09>

Art. 1 neemt de begrippen dienst en dwingende redenen van algemeen belang over uit de richtlijn; art. 2
lid 3 a sluit dezelfde diensten uit als art. 2 van de richtlijn.
-/

namespace Wetgeving.Dienstenwet

/-- Wat het gevraagde besluit regelt. -/
inductive Besluitsoort where
  /-- Art. 1: vergunning, een beslissing over de toegang tot of de uitoefening van een dienst. Een
  ontheffing met die strekking valt er ook onder. -/
  | toegangTotOfUitoefeningVanDienst
  /-- Iets anders, bijvoorbeeld een ontheffing voor een particulier. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1 en 2: het besluit is een vergunning voor een dienst waarop de wet van toepassing is. -/
@[artikel "2"]
def art2_dienstenvergunning (a : Dienstenrichtlijn.Activiteit) (b : Besluitsoort) : Bool :=
  Dienstenrichtlijn.art2_vanToepassing a && b == .toegangTotOfUitoefeningVanDienst

end Wetgeving.Dienstenwet
