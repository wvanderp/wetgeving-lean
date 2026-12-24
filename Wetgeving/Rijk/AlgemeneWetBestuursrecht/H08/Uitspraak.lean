import Wetgeving.Rijk.BesluitProceskostenBestuursrecht.H01.Tarief

/-!
# Awb, hoofdstuk 8: uitspraak, griffierecht, proceskosten en hoger beroep

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:70, 8:74, 8:75 lid 1 en 8:113 lid 1. De
rest van afdeling 8.2.6 staat in `Uitspraakregels.lean`, de rest van titel 8.5 in `HogerBeroep.lean`.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

open BesluitProceskostenBestuursrecht

/-- Art. 8:70: waartoe de uitspraak strekt. -/
@[artikel "8:70"]
inductive Uitspraaksoort where
  | onbevoegd | nietOntvankelijk | ongegrond | gegrond
  deriving DecidableEq, Repr

/-- Art. 8:74 lid 1: bij een gegrond beroep moet het griffierecht worden vergoed. -/
@[artikel "8:74" 1]
def art8_74_lid1_moetVergoeden (u : Uitspraaksoort) : Bool := u = .gegrond

/-- Art. 8:74: is deze vergoeding toegestaan? Bij gegrond het hele bedrag; in de overige gevallen kan het geheel of
gedeeltelijk (lid 2). -/
@[artikel "8:74"]
def art8_74_toegestaan (u : Uitspraaksoort) (betaald vergoed : Nat) : Bool :=
  if art8_74_lid1_moetVergoeden u then vergoed == betaald else decide (vergoed ≤ betaald)

/-- Een proceshandeling met het oordeel of de partij haar "redelijkerwijs heeft moeten maken" (art. 8:75 lid 1). -/
@[artikel "8:75" 1]
structure Kostenpost where
  handeling : Proceshandeling
  redelijkerwijs : Bool
  deriving DecidableEq, Repr

/-- Art. 8:75 lid 1: de kosten van rechtsbijstand in beroep, in eurocent. Alleen wat redelijkerwijs is gemaakt, telt. De
bepaling stelt niet de eis dat het beroep gegrond is. -/
@[artikel "8:75" 1]
def art8_75_kosten (waarde : Nat) (g : Gewicht) (l : List Kostenpost) : Nat :=
  art2_lid1_rechtsbijstand waarde g ((l.filter (·.redelijkerwijs)).map (·.handeling))

/-- Art. 8:113 lid 1: wat de hogerberoepsrechter doet. -/
@[artikel "8:113" 1]
inductive Afdoening where
  /-- Met overneming of verbetering van de gronden. -/
  | bevestigen
  /-- Geheel of gedeeltelijk vernietigen en doen wat de rechtbank had behoren te doen. -/
  | vernietigen
  deriving DecidableEq, Repr

/-- Art. 8:113 lid 1: bevestigen als de rechtbank besliste wat zij behoorde te beslissen, ook als haar gronden
verbetering behoeven. -/
@[artikel "8:113" 1]
def art8_113_afdoening {α : Type} [DecidableEq α] (beslist behoort : α) : Afdoening :=
  if beslist = behoort then .bevestigen else .vernietigen

end Wetgeving.Awb
