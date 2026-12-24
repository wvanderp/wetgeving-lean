import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H04.Inrichting

/-!
# Wet op de rechterlijke organisatie, hoofdstuk 4a (art. 144a–144e): het Europees Openbaar Ministerie

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Aanklagers van het Europees Openbaar Ministerie (EOM). -/
@[artikel "144a", artikel "144b"]
inductive EuropeesAanklager where
  /-- Art. 13 Verordening EOM: de gedelegeerd Europees aanklager, die in het eigen land vervolgt. -/
  | gedelegeerd
  /-- Art. 12 Verordening EOM: de Europese aanklager, die het toezicht houdt. `neemtZelfOver`: hij doet het onderzoek zelf (art. 28 lid 4 Verordening). -/
  | europees (neemtZelfOver : Bool)
  deriving DecidableEq, Repr

/-- Art. 144a en 144b: heeft hij de Nederlandse bevoegdheden van officier, advocaat-generaal en openbaar ministerie? Alleen voor de taken van het EOM. -/
@[artikel "144a" 1, artikel "144b"]
def EuropeesAanklager.bevoegd (e : EuropeesAanklager) (_drager : Bevoegdheidsdrager) (voorTaakEOM : Bool) : Bool :=
  voorTaakEOM && match e with
    | .gedelegeerd => true
    | .europees zelf => zelf

/-- **De gedelegeerd Europees aanklager kan een zaak in eerste aanleg én in hoger beroep doen.** Geen enkele Nederlandse officier heeft beide bevoegdheden
(`officier_geenAG`). -/
theorem gedelegeerd_beideInstanties (d : Bevoegdheidsdrager) : EuropeesAanklager.bevoegd .gedelegeerd d true = true := rfl

/-- Art. 144c: hij is een rechterlijk ambtenaar bij het functioneel parket. -/
@[artikel "144c"]
def art144c_benoembaar (a : Ambt) (p : Parket) : Bool := p == .functioneel && (p.soort.werktEr a).isSome

/-- Naar de letter kan ook een officier in opleiding het zijn: ook die is rechterlijk ambtenaar en kan bij het functioneel parket werken. De Verordening stelt eigen
eisen. -/
example : art144c_benoembaar .officier .functioneel = true ∧ art144c_benoembaar .officierInOpleiding .functioneel = true ∧
    art144c_benoembaar .officier .landelijk = false ∧ art144c_benoembaar .advocaatGeneraal .functioneel = false := by decide

/-- Art. 144d lid 1 en 2: wat het hoofd van het functioneel parket in ieder geval regelt. -/
@[artikel "144d" 1, artikel "144d" 2]
structure Voorzieningen where
  ambtelijkeOndersteuning : Bool
  huisvesting : Bool
  overigNoodzakelijk : Bool
  deriving DecidableEq, Repr

@[inherit_doc Voorzieningen, artikel "144d" 1, artikel "144d" 2]
def Voorzieningen.voldoende (v : Voorzieningen) : Bool := v.ambtelijkeOndersteuning && v.huisvesting && v.overigNoodzakelijk

/-- Aan wie een ondersteunende ambtenaar van het functioneel parket verantwoording aflegt. -/
@[artikel "139" 2, artikel "144d" 3]
inductive Verantwoording where
  | gedelegeerdEuropeesAanklager
  | nederlandseLeiding (t : Option Trede)
  deriving DecidableEq, Repr

/-- Art. 144d lid 3: voor het EOM-werk alleen aan de gedelegeerd Europees aanklager, voor het andere werk gewoon aan het hoofd (art. 139 lid 2). -/
@[artikel "139" 2, artikel "144d" 3]
def verantwoordingAan (werkVoorEOM : Bool) : Verantwoording :=
  if werkVoorEOM then .gedelegeerdEuropeesAanklager else .nederlandseLeiding (Trede.boven (.medewerker .functioneel))

/-- **In EOM-zaken valt de hele Nederlandse leiding weg**: hoofd, College en minister. -/
theorem eom_buitenLeiding (t : Option Trede) : verantwoordingAan true ≠ .nederlandseLeiding t := by simp [verantwoordingAan]

/-- Art. 144e: de minister draagt namens Nederland kandidaten voor, gehoord het College. -/
@[artikel "144e"]
def art144e_voordracht (doorMinister collegeGehoord : Bool) : Bool := doorMinister && collegeGehoord

vereist VerordeningEOM art "13" voor EuropeesAanklager omdat "de gedelegeerd Europees aanklager"
vereist VerordeningEOM art "4" voor EuropeesAanklager.bevoegd omdat "de taken van het Europees Openbaar Ministerie"
vereist VerordeningEOM art "28" lid 4 voor EuropeesAanklager.bevoegd omdat "de Europese aanklager doet het onderzoek zelf"
vereist VerordeningEOM art "16" lid 1 voor art144e_voordracht omdat "de voordracht van de Europese aanklager"
vereist VerordeningEOM art "17" lid 1 voor art144e_voordracht omdat "de voordracht van gedelegeerde aanklagers"

end Wetgeving.WetOpDeRechterlijkeOrganisatie
