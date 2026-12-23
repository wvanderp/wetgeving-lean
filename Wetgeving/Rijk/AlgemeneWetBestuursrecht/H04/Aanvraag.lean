import Basis.Verwijzing
import Basis.Tijd

/-!
# Algemene wet bestuursrecht

Bron: BWBR0005537, versie 1 januari 2024, geldend op 9 februari 2024.
https://puc.overheid.nl/mp-bundels/doc/PUC_33354_10/20240101/

De termijnberekeningen gebruiken dagnummers. Waar de Algemene termijnenwet een einddag
kan verschuiven, kan de aanroeper een kalendercorrectie meegeven.
-/

namespace Wetgeving.Awb

/-- Awb 4:5 leden 1–3: de gronden voor buitenbehandelingstelling. -/
@[artikel "4:5"]
inductive Art4_5_Grond where
  | wettelijkVereiste
  | geweigerdOpGrondVanArt2_15
  | onvoldoendeGegevens
  | noodzakelijkeVertaling
  | noodzakelijkeSamenvatting
  deriving DecidableEq, Repr

/-- Awb 4:5 leden 1–4: het dossier bevat een toepasselijke grond, de gelegenheid tot
aanvulling en de dag van aanvulling of van ongebruikt verstrijken van de hersteltermijn.
Dit predicaat geeft de bevoegdheid tot buitenbehandelingstelling binnen de termijn weer. -/
@[artikel "4:5"]
def art4_5_buitenbehandelingMogelijk (grondGeldt : Art4_5_Grond → Prop)
    (herstelGelegenheid : Prop) (eindeHerstel bekendgemaakt : Dag)
    (corrigeerEinddag : Dag → Dag := id) : Prop :=
  (∃ grond, grondGeldt grond) ∧ herstelGelegenheid ∧
    eindeHerstel ≤ bekendgemaakt ∧ bekendgemaakt ≤ corrigeerEinddag (eindeHerstel + weken 4)

end Wetgeving.Awb
