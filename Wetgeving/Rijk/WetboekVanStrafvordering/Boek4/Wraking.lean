import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel IV: wraking en verschoning van rechters (art. 512–518)

Bron: BWBR0001903, toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Wie wraking vraagt. -/
@[artikel "512"]
inductive Wraker where
  | verdachte
  | openbaarMinisterie
  | slachtofferOfBenadeelde
  deriving DecidableEq, Repr

/-- Een wrakingsverzoek (art. 512, 513 en 515 lid 5). -/
@[artikel "512", artikel "513" 1, artikel "513" 2, artikel "513" 3, artikel "513" 4]
structure Wrakingsverzoek where
  door : Wraker
  /-- Zodra de feiten bekend waren (lid 1). -/
  zodraBekend : Bool := true
  schriftelijk : Bool := true
  opZitting : Bool := false
  gemotiveerd : Bool := true
  /-- Lid 4: dezelfde rechter is eerder gewraakt; `nieuweFeiten`: pas later bekend geworden. -/
  eerderVerzoek : Bool := false
  nieuweFeiten : Bool := false
  /-- Art. 515 lid 5: wegens misbruik is een volgend verzoek uitgesloten. -/
  uitgeslotenWegensMisbruik : Bool := false
  deriving DecidableEq, Repr

/-- Art. 512, 513 en 515 lid 5: wordt het verzoek in behandeling genomen? -/
@[artikel "512", artikel "513" 1, artikel "513" 2, artikel "513" 3, artikel "513" 4, artikel "515" 5]
def Wrakingsverzoek.inBehandeling (v : Wrakingsverzoek) : Bool :=
  v.door != .slachtofferOfBenadeelde && v.zodraBekend && (v.schriftelijk || v.opZitting) && v.gemotiveerd && (!v.eerderVerzoek || v.nieuweFeiten) &&
    !v.uitgeslotenWegensMisbruik

/-- **Het slachtoffer kan een rechter niet wraken**, ook niet als benadeelde partij. -/
theorem art512_slachtoffer (v : Wrakingsverzoek) (h : v.door = .slachtofferOfBenadeelde) : v.inBehandeling = false := by
  simp [Wrakingsverzoek.inBehandeling, h]

/-- Art. 512 en 517: de grond: feiten waardoor de onpartijdigheid schade *zou kunnen* lijden; partijdigheid hoeft niet vast te staan. -/
@[artikel "512", artikel "517" 1]
def art512_gegrond (kanSchadeLijden : Bool) : Bool := kanSchadeLijden

/-- Art. 513 lid 5 en 517 lid 3: een verzoek op de zitting schorst haar. -/
@[artikel "513" 5, artikel "517" 3]
def art513_schorst (opZitting : Bool) : Bool := opZitting

/-- Art. 513 lid 5, tweede zin, sinds 1 januari 2026: mag de gewraakte rechter intussen in de zaak handelen of beslissen? Alleen als dat geen uitstel
duldt. -/
@[artikel "513" 5]
def art513_magHandelen (duldtGeenUitstel : Bool) : Bool := duldtGeenUitstel

/-- De behandeling van een wrakingsverzoek waarin de rechter niet berust (art. 515). -/
@[artikel "515" 1, artikel "515" 2, artikel "515" 3, artikel "515" 4]
structure Wrakingsbehandeling where
  /-- Lid 1: een meervoudige kamer zonder de gewraakte rechter. -/
  kamerZonderHem : Bool
  /-- Lid 1: ter zitting behandeld. -/
  terZitting : Bool
  /-- Lid 2: verzoeker en rechter konden worden gehoord. -/
  gelegenheidGehoord : Bool
  /-- Lid 3: kennelijk niet-ontvankelijk of kennelijk ongegrond, en zonder zitting afgedaan. -/
  kennelijkZonderZitting : Bool := false
  /-- Lid 4: gemotiveerd en onverwijld medegedeeld. -/
  gemotiveerdEnMedegedeeld : Bool
  deriving DecidableEq, Repr

/-- Art. 515 lid 1–4: is het verzoek goed behandeld? Sinds 1 januari 2026 kan een kansloos verzoek zonder zitting en zonder horen worden afgedaan. -/
@[artikel "515" 1, artikel "515" 2, artikel "515" 3, artikel "515" 4]
def Wrakingsbehandeling.inOrde (b : Wrakingsbehandeling) : Bool :=
  b.kamerZonderHem && b.gemotiveerdEnMedegedeeld && (b.kennelijkZonderZitting || (b.terZitting && b.gelegenheidGehoord))

/-- Wie beslist (art. 514, 515 lid 1 en 518 lid 1). -/
@[artikel "514", artikel "515" 1, artikel "518" 1]
inductive Wrakingsbeslisser where
  /-- De rechter berust zelf. -/
  | berusting
  | meervoudigeKamerZonderHem
  deriving DecidableEq, Repr

/-- Art. 514, 515 en 518: berust hij niet, dan beslist een meervoudige kamer zonder hem, gemotiveerd en zonder rechtsmiddel (art. 515 lid 6). Een
verschoningsverzoek gaat altijd naar die kamer. -/
@[artikel "514", artikel "515" 1, artikel "515" 6, artikel "517" 2, artikel "518" 1, artikel "518" 2, artikel "518" 3]
def art515_beslisser (wraking berust : Bool) : Wrakingsbeslisser := if wraking && berust then .berusting else .meervoudigeKamerZonderHem

/-- **Een rechter die gewraakt wordt kan zelf wijken, een rechter die zich zelf wil verschonen heeft toestemming nodig.** -/
theorem art517_toestemming : art515_beslisser true true = .berusting ∧ art515_beslisser false true = .meervoudigeKamerZonderHem := by decide

end Wetgeving.WetboekVanStrafvordering
