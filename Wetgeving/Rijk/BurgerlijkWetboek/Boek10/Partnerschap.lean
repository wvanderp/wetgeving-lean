import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 10, art. 10:61 en 10:62: erkenning van een buitenlands geregistreerd partnerschap

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe het partnerschap buiten Nederland is aangegaan (art. 10:61 lid 1 en 2). -/
@[artikel "10:61" 1, artikel "10:61" 2]
inductive Partnerschapsweg where
  /-- Lid 1: volgens het recht van de staat waar het is aangegaan. `rechtsgeldig`: daar geldig, of later geworden. -/
  | plaatselijk (rechtsgeldig : Bool)
  /-- Lid 2: bij een diplomatieke of consulaire ambtenaar. `volgensZendstaat`: het voldoet aan het recht van zijn staat; `terPlaatseToegestaan`: de staat
  waar het gebeurde, stond het toe. -/
  | consulair (volgensZendstaat terPlaatseToegestaan : Bool)
  deriving DecidableEq, Repr

/-- Een partnerschap van buiten Nederland. -/
@[artikel "10:61", artikel "10:62"]
structure BuitenlandsPartnerschap where
  weg : Partnerschapsweg
  /-- Lid 4: een bevoegde autoriteit gaf er een verklaring over af. -/
  verklaringAutoriteit : Bool := false
  /-- Het vermoeden van lid 4 is weerlegd. -/
  vermoedenWeerlegd : Bool := false
  /-- Lid 5: een wettelijk geregelde samenlevingsvorm van twee personen met een nauwe persoonlijke betrekking. -/
  wettelijkeVormTweePersonen : Bool
  /-- Lid 5 onder a. -/
  geregistreerd : Bool
  /-- Lid 5 onder b: een huwelijk of andere samenlevingsvorm met een derde is uitgesloten. -/
  exclusief : Bool
  /-- Lid 5 onder c: verplichtingen die in hoofdzaak die van een huwelijk zijn. -/
  plichtenAlsHuwelijk : Bool
  /-- Art. 10:62: erkenning is "kennelijk onverenigbaar met de openbare orde". -/
  strijdOpenbareOrde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:61 lid 1, 2 en 4: het geldt als rechtsgeldig. -/
@[artikel "10:61" 1, artikel "10:61" 2, artikel "10:61" 4]
def BuitenlandsPartnerschap.rechtsgeldig (p : BuitenlandsPartnerschap) : Bool :=
  (match p.weg with | .plaatselijk r => r | .consulair z t => z && t) || (p.verklaringAutoriteit && !p.vermoedenWeerlegd)

/-- Art. 10:61 en 10:62: het partnerschap wordt in Nederland als zodanig erkend. -/
@[artikel "10:61", artikel "10:62"]
def BuitenlandsPartnerschap.erkend (p : BuitenlandsPartnerschap) : Bool :=
  p.rechtsgeldig && p.wettelijkeVormTweePersonen && p.geregistreerd && p.exclusief && p.plichtenAlsHuwelijk && !p.strijdOpenbareOrde

/-- **Geldig is nog niet erkend.** Een buitenlands samenlevingscontract waarbij je daarnaast met een ander kunt trouwen, is in Nederland geen
geregistreerd partnerschap, ook niet met een verklaring van de autoriteit daar. -/
theorem art10_61_nietExclusief (p : BuitenlandsPartnerschap) (h : p.exclusief = false) : p.erkend = false := by simp [BuitenlandsPartnerschap.erkend, h]

/-- Een verklaring van de autoriteit vult een gebrek aan bewijs over de geldigheid aan, tot het tegendeel blijkt. -/
theorem art10_61_lid4_vermoeden (w : Bool) :
    (BuitenlandsPartnerschap.mk (.plaatselijk false) true w true true true true false).erkend = !w := by cases w <;> rfl

end Wetgeving.BurgerlijkWetboek
