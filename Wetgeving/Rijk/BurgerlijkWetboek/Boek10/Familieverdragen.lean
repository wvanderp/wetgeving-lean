import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.PartnerschapEinde

/-!
# Burgerlijk Wetboek Boek 10, titel 7: kinderbescherming, ontvoering en levensonderhoud (art. 10:113, 10:114 en 10:116)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

De artikelen wijzen alleen regelingen aan. Geen van de verdragen, Verordening (EU) 2019/1111 of de uitvoeringswetten heeft een map; art. 10:115
bestaat niet in de geldende tekst.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een regeling die titel 7 aanwijst. -/
inductive Kinderregeling where
  /-- Haags Kinderbeschermingsverdrag 1996 (Trb. 1997, 299). -/
  | haagsBescherming1996
  /-- Verordening (EU) 2019/1111 (Brussel II-ter). -/
  | brusselIIter
  | uitvoeringswetKinderbescherming
  /-- Europees Verdrag van Luxemburg 1980 (Trb. 1980, 134). -/
  | luxemburg1980
  /-- Haags Kinderontvoeringsverdrag 1980 (Trb. 1987, 139). -/
  | haagsOntvoering1980
  /-- De wet van 2 mei 1990 tot uitvoering van die twee verdragen. -/
  | uitvoeringswetOntvoering
  deriving DecidableEq, Repr

/-- Art. 10:113: op de bescherming van kinderen zijn van toepassing. -/
@[artikel "10:113"]
def art10_113_regelingen : List Kinderregeling := [.haagsBescherming1996, .brusselIIter, .uitvoeringswetKinderbescherming]

/-- Art. 10:114: op internationale ontvoering van kinderen zijn van toepassing; onder c de verordening van art. 10:113 onder b. -/
@[artikel "10:114"]
def art10_114_regelingen : List Kinderregeling := [.luxemburg1980, .haagsOntvoering1980, .brusselIIter, .uitvoeringswetOntvoering]

/-- **Brussel II-ter geldt voor beide onderwerpen; het Kinderbeschermingsverdrag alleen voor bescherming.** -/
theorem art10_114_deelt :
    art10_113_regelingen.filter (art10_114_regelingen.contains ·) = [.brusselIIter] := by decide

/-- Art. 10:116: het recht op levensonderhoud wordt bepaald door het Protocol van 2007, het Verdrag van 1973 of het Verdrag van 1956 over kinderen.
`protocol`, `verdrag1973`, `verdrag1956`: wat zij aanwijzen. Welke van de drie voorgaat, zeggen die regelingen; hier de volgorde van de tekst. -/
@[artikel "10:116"]
def art10_116_recht (protocol verdrag1973 verdrag1956 : Option Staat) : Option Staat := art10_90_recht protocol verdrag1973 <|> verdrag1956

/-- **Het oude kinderverdrag van 1956 staat alleen in art. 10:116:** bij partners (art. 10:90) telt het niet. -/
theorem art10_116_naast90 (s : Staat) : art10_116_recht none none (some s) = some s ∧ art10_90_recht none none = none := by
  simp [art10_116_recht, art10_90_recht]

end Wetgeving.BurgerlijkWetboek
