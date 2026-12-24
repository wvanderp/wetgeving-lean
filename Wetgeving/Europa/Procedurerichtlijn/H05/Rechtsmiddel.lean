import Basis.Verwijzing

/-!
# Procedurerichtlijn, art. 46 lid 1: waartegen een daadwerkelijk rechtsmiddel moet openstaan

Bron: Richtlijn 2013/32/EU, CELEX 32013L0032.
-/

namespace Wetgeving.Procedurerichtlijn

/-- Waartegen een verzoeker wil opkomen. -/
@[artikel "46" 1]
inductive Bestreden where
  /-- Lid 1 onder a: een beslissing over het verzoek, ook niet-ontvankelijk of aan de grens. -/
  | beslissingOpVerzoek
  /-- Lid 1 onder b: weigering een onderbroken behandeling te hervatten. -/
  | weigeringHervatten
  /-- Lid 1 onder c: intrekking van de bescherming. -/
  | intrekking
  /-- Er is niet op tijd beslist. -/
  | nietTijdigBeslist
  deriving DecidableEq, Repr

/-- Art. 46 lid 1: staat dit in de opsomming? Het niet tijdig beslissen staat er niet in. -/
@[artikel "46" 1]
def art46_lid1_genoemd : Bestreden → Bool
  | .beslissingOpVerzoek | .weigeringHervatten | .intrekking => true
  | .nietTijdigBeslist => false

end Wetgeving.Procedurerichtlijn
