import Basis.Verwijzing

/-!
# Wet normering topinkomens, art. 1.2 lid 1: de publieke sector

Bron: BWBR0032249, toestand 2026-10-31.
<https://wetten.overheid.nl/BWBR0032249/2026-10-31>
-/

namespace Wetgeving.WetNormeringTopinkomens

/-- Waar iemand kan werken, ingedeeld naar art. 1.2 lid 1. -/
@[artikel "1.2" 1]
inductive Organisatie where
  /-- a: een organisatie waarover een minister financiële verantwoording aflegt, zoals ministerie `nr`. -/
  | ministerie (nr : Nat)
  /-- b, c en d. -/
  | provincie | gemeente | waterschap
  /-- e: een openbaar lichaam voor beroep en bedrijf. -/
  | beroepslichaam
  /-- f: een ander lichaam met verordenende bevoegdheid krachtens de Grondwet. -/
  | anderVerordenendLichaam
  /-- g: een Europese groepering voor territoriale samenwerking met zetel in Nederland. -/
  | europeseGroepering
  /-- h: een andere bij of krachtens publiekrecht ingestelde rechtspersoon. `inBijlage`: opgenomen in de bijlage bij art. 1.3 lid 1 onder d of
  art. 1.4 lid 1. -/
  | anderePubliekrechtelijke (inBijlage : Bool)
  /-- Niet krachtens publiekrecht ingesteld: een bedrijf, vereniging of stichting. Art. 1.3 tot en met 1.5 kunnen er wel over gaan. -/
  | privaatrechtelijke
  deriving DecidableEq, Repr

/-- Art. 1.2 lid 1: de paragrafen 2 en 4 gelden voor deze organisatie op grond van dit artikel. -/
@[artikel "1.2" 1]
def art1_2_lid1 : Organisatie → Bool
  | .anderePubliekrechtelijke inBijlage => !inBijlage
  | .privaatrechtelijke => false
  | _ => true

/-- Buiten art. 1.2 vallen alleen privaatrechtelijke organisaties en publiekrechtelijke rechtspersonen uit de bijlagen. -/
theorem art1_2_lid1_buiten (o : Organisatie) :
    art1_2_lid1 o = false ↔ o = .privaatrechtelijke ∨ o = .anderePubliekrechtelijke true := by
  cases o <;> simp [art1_2_lid1]

end Wetgeving.WetNormeringTopinkomens
