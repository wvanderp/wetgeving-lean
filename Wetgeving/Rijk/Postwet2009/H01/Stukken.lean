import Basis.Verwijzing

/-!
# Postwet 2009, art. 2: stukken die met de post gaan

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>

De maten en gewichten zijn feiten. Of een stuk een poststuk is, staat in `Begrippen.lean`: dat hangt ook af van het Postbesluit 2009.
-/

namespace Wetgeving.Postwet2009

/-- Wat er in een stuk zit, voor zover de postregels daar verschil in maken. -/
@[artikel "2" 1]
inductive Inhoud where
  /-- "schriftelijke mededelingen", zoals een brief of een kaart. -/
  | mededelingen
  /-- Zaken die geen brief zijn, al dan niet verpakt. -/
  | zaken (verpakt : Bool)
  /-- In hoofdzaak tekst in tekens voor blinden. -/
  | braille
  | dagbladOfTijdschrift
  deriving DecidableEq, Repr

/-- Een stuk dat iemand wil versturen. Maten in millimeter, gewicht in gram. -/
@[artikel "2" 1]
structure Stuk where
  inhoud : Inhoud
  gram : Nat
  lengte : Nat
  breedte : Nat
  dikte : Nat
  geadresseerd : Bool := true
  /-- "op een fysieke drager": een e-mail is geen brief. -/
  fysiek : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 onder a: "de op een fysieke drager aangebrachte geadresseerde schriftelijke mededelingen". -/
@[artikel "2" 1]
def art2_lid1_a_brief (s : Stuk) : Bool := s.inhoud == .mededelingen && s.fysiek && s.geadresseerd

/-- Brieven waarvoor eigen bezorgregels gelden (art. 2 lid 1 onder p en q, art. 16 lid 5). -/
@[artikel "2" 1, artikel "16" 5]
inductive Briefsoort where
  | gewoon
  /-- Onder p en q: rouwbrief of medische brief, aangeboden volgens de voorwaarden van de verlener. -/
  | rouwOfMedisch
  deriving DecidableEq, Repr

/-- Waar het stuk heen gaat of vandaan komt. -/
@[artikel "16" 1, artikel "16" 2]
inductive Traject where
  | binnenNederland
  | naarBuitenland
  | uitBuitenland
  deriving DecidableEq, Repr

end Wetgeving.Postwet2009
