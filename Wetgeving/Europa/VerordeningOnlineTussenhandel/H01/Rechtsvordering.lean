import Basis.Verwijzing

/-!
# Verordening (EU) 2019/1150, art. 14: vorderingen voor zakelijke gebruikers van platforms

Bron: CELEX 32019R1150, Nederlandse tekst. <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX%3A32019R1150>
-/

namespace Wetgeving.VerordeningOnlineTussenhandel

/-- Wie voor zakelijke gebruikers naar de rechter wil (art. 14 lid 1). -/
@[artikel "14" 1, artikel "14" 3, artikel "14" 4]
inductive Eiser where
  /-- Lid 3: a geldig opgericht, b doelen in het gezamenlijk belang van de groep die zij structureel vertegenwoordigt, c winstoogmerk, d besluiten onnodig beïnvloed door een financier, en leden en financiering volledig openbaar. -/
  | organisatie (geldigOpgericht gezamenlijkBelang winstoogmerk financierBeinvloedt openbaar : Bool)
  /-- Lid 4: belast met het verdedigen van die belangen of met het waarborgen van de naleving. -/
  | publiekOrgaan (daarmeeBelast : Bool)
  deriving DecidableEq, Repr

/-- Art. 14 lid 1, 3 en 4: heeft hij het recht een vordering in te stellen? -/
@[artikel "14" 1, artikel "14" 3, artikel "14" 4]
def Eiser.bevoegd : Eiser → Bool
  | .organisatie opgericht belang winst beinvloed openbaar => opgericht && belang && !winst && !beinvloed && openbaar
  | .publiekOrgaan belast => belast

/-- Wat er wordt gevorderd. -/
@[artikel "14" 1, artikel "14" 9]
inductive Eis where
  /-- Lid 1: niet-naleving van de verordening beëindigen of verbieden. -/
  | beeindigenOfVerbieden
  /-- Schadevergoeding valt er niet onder; een gebruiker kan zelf naar de rechter (lid 9). -/
  | schadevergoeding
  deriving DecidableEq, Repr

/-- Art. 14 lid 1: valt de vordering onder dit artikel? -/
@[artikel "14" 1]
def vorderingArt14 (e : Eiser) (eis : Eis) : Bool := e.bevoegd && eis == .beeindigenOfVerbieden

/-- **Een organisatie die naar de pijpen van een platform danst, mag niet namens de winkeliers procederen.** -/
theorem art14_lid3_financier (a b c d : Bool) (eis : Eis) : vorderingArt14 (.organisatie a b c true d) eis = false := by
  simp [vorderingArt14, Eiser.bevoegd]

/-- **Schadevergoeding is met deze vordering niet te halen**, wie haar ook instelt. -/
theorem art14_geenSchade (e : Eiser) : vorderingArt14 e .schadevergoeding = false := by simp [vorderingArt14]

end Wetgeving.VerordeningOnlineTussenhandel
