import Basis.Verwijzing

/-!
# Awb, titel 4.3 (art. 4:81–4:84): beleidsregels

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Wat een beleidsregel is, staat in art. 1:3 lid 4 (`H01/Begrippen.lean`). Art. 4:82 staat bij de motivering
(`H03/Motivering.lean`).
-/

namespace Wetgeving.Awb

/-- De verhouding tussen het bestuursorgaan en de bevoegdheid waarover het beleidsregels stelt (art. 4:81). -/
@[artikel "4:81"]
inductive Art4_81_Bevoegdheid where
  /-- Lid 1: een eigen bevoegdheid. -/
  | eigen
  /-- Lid 1: onder zijn verantwoordelijkheid uitgeoefend, bijvoorbeeld in mandaat. -/
  | onderVerantwoordelijkheid
  /-- Lid 1: door hem gedelegeerd. -/
  | doorHemGedelegeerd
  /-- Lid 2: andere gevallen; dan alleen voor zover een wettelijk voorschrift het bepaalt. -/
  | anders (bijVoorschriftBepaald : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:81: het bestuursorgaan kan over deze bevoegdheid beleidsregels vaststellen. -/
@[artikel "4:81" 1, artikel "4:81" 2]
def art4_81_magBeleidsregelsStellen : Art4_81_Bevoegdheid → Bool
  | .eigen | .onderVerantwoordelijkheid | .doorHemGedelegeerd => true
  | .anders bepaald => bepaald

/-- Art. 4:83: bij de bekendmaking staat zo mogelijk het wettelijk voorschrift waaruit de bevoegdheid voortvloeit. -/
@[artikel "4:83"]
def art4_83_voldaan (mogelijk voorschriftVermeld : Bool) : Bool := !mogelijk || voorschriftVermeld

/-- Art. 4:84: het bestuursorgaan moet de beleidsregel volgen, tenzij de gevolgen voor een belanghebbende door
bijzondere omstandigheden onevenredig zijn. Beide zijn een oordeel. Of ook omstandigheden bijzonder kunnen zijn die bij
het opstellen van de beleidsregel al zijn meegewogen, zegt het artikel niet. -/
@[artikel "4:84"]
def art4_84_volgen (bijzondereOmstandigheden onevenredig : Bool) : Bool := !(bijzondereOmstandigheden && onevenredig)

/-- Onevenredigheid zonder bijzondere omstandigheden is niet genoeg om van de regel af te wijken. -/
theorem art4_84_bijzondereOmstandigheden (o : Bool) : art4_84_volgen false o = true := by cases o <;> rfl

end Wetgeving.Awb
