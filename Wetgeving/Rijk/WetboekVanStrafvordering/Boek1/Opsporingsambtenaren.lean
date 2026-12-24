import Basis.Verwijzing
import Wetgeving.Rijk.Politiewet2012.H01.Politie

/-!
# Wetboek van Strafvordering: opsporingsambtenaren

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 141 en 142 leden 1–4.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 141 onder a–d: de gewone opsporingsambtenaren. -/
@[artikel "141"]
inductive Art141_Functie where
  | officierVanJustitie                                    -- a
  | politie (a : Politiewet2012.Aanstelling)               -- b
  /-- c: militair van de Koninklijke marechaussee; `aangewezen` door de minister. -/
  | marechaussee (aangewezen : Bool)
  | bijzondereOpsporingsdienst                             -- d
  | geen
  deriving DecidableEq, Repr

/-- Art. 141: met de opsporing van strafbare feiten belast. Bij de politie alleen wie voor de
uitvoering van de politietaak is aangesteld. -/
@[artikel "141"]
def art141_opsporingsambtenaar : Art141_Functie → Bool
  | .officierVanJustitie | .bijzondereOpsporingsdienst => true
  | .politie a => Politiewet2012.art2_voorPolitietaak a
  | .marechaussee aangewezen => aangewezen
  | .geen => false

/-- Art. 142 lid 1: de grondslag van een buitengewoon opsporingsambtenaar (boa). -/
@[artikel "142" 1]
inductive Art142_Titel where
  /-- a: persoonlijke akte van opsporingsbevoegdheid. -/
  | akte
  /-- b: behorend tot een aangewezen categorie of eenheid; alleen meerderjarigen. -/
  | aangewezenCategorie (meerderjarig : Bool)
  /-- c: bij of krachtens een bijzondere wet met opsporing belast, of bij of krachtens een
  verordening met het toezicht op de naleving daarvan. -/
  | bijzondereWetOfVerordening
  deriving DecidableEq, Repr

/-- Een mogelijke boa. `F` is het type van de strafbare feiten. -/
structure Boa (F : Type) where
  titel : Option Art142_Titel
  /-- De feiten in de akte of aanwijzing (lid 2), of de feiten van de bijzondere wet of
  verordening (lid 1 onder c), met een uitbreiding op grond van lid 3. -/
  feiten : F → Bool
  /-- Lid 1 onder c, slot. Voor a en b volgt de eis uit art. 2 Besluit buitengewoon
  opsporingsambtenaar. -/
  beedigd : Bool

/-- Art. 142 leden 1–3: als boa belast met de opsporing van feit `f`. -/
@[artikel "142"]
def art142_opsporingsbevoegd {F : Type} (b : Boa F) (f : F) : Bool :=
  b.feiten f && match b.titel with
    | none => false
    | some .akte => true
    | some (.aangewezenCategorie meerderjarig) => meerderjarig
    | some .bijzondereWetOfVerordening => b.beedigd

/-- Administratief personeel van de politie is ambtenaar van politie, maar geen
opsporingsambtenaar. -/
theorem art141_ondersteunendPersoneel :
    Politiewet2012.art2_ambtenaarVanPolitie (.politie .technischAdministratiefAnders) = true ∧
    art141_opsporingsambtenaar (.politie (.politie .technischAdministratiefAnders)) = false := by decide

/-- Wie op grond van APV 6:2 toezicht houdt, is daarmee nog niet opsporingsbevoegd: lid 1 onder c
vraagt ook beëdiging. -/
theorem art142_toezichtZonderBeediging {F : Type} (g : F → Bool) (f : F) :
    art142_opsporingsbevoegd ⟨some .bijzondereWetOfVerordening, g, false⟩ f = false := by
  simp [art142_opsporingsbevoegd]

/-- Art. 142 lid 4: wat bij of krachtens algemene maatregel van bestuur over boa's wordt geregeld. Voor de eerste zes is dat verplicht, voor
bekwaamheid en betrouwbaarheid niet. Het is het Besluit buitengewoon opsporingsambtenaar. -/
@[artikel "142" 4]
inductive Boaregel where
  | akteEnAanwijzing | grondgebied | beediging | instructie | toezicht | beeindiging
  | bekwaamheidEnBetrouwbaarheid
  deriving DecidableEq, Repr

@[artikel "142" 4]
def Boaregel.verplicht (r : Boaregel) : Bool := r != .bekwaamheidEnBetrouwbaarheid

end Wetgeving.WetboekVanStrafvordering
