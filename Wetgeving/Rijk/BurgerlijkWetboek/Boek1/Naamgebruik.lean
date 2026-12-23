import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 1, art. 1:9: de geslachtsnaam van de echtgenoot of partner gebruiken

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Lid 1 en 2 spreken van een vrouw; lid 3 verklaart ze op de man van overeenkomstige toepassing. De regel
hangt dus niet van het geslacht af.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe een huwelijk of geregistreerd partnerschap is geëindigd, voor zover lid 2 dat onderscheidt. -/
@[artikel "1:9" 2]
inductive Art1_9_Einde where
  /-- Huwelijk door echtscheiding ontbonden; `levendeAfstammelingen`: daaruit zijn afstammelingen in
  leven. -/
  | echtscheiding (levendeAfstammelingen : Bool)
  /-- Partnerschap beëindigd op de wijze van art. 1:80c onder c of d. -/
  | partnerschapArt80c_c_d
  /-- Op een andere wijze, zoals door overlijden. -/
  | anders
  deriving DecidableEq, Repr

/-- De band met degene wiens naam iemand wil gebruiken. -/
@[artikel "1:9" 1]
inductive Art1_9_Band where
  | geen
  /-- Gehuwd of geregistreerd partner. -/
  | bestaand
  /-- Geweest; `nieuweBand`: daarna hertrouwd of opnieuw een geregistreerd partnerschap aangegaan. -/
  | geeindigd (einde : Art1_9_Einde) (nieuweBand : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:9 lid 2: de rechtbank kan de bevoegdheid op verzoek van de gewezen echtgenoot of partner
ontnemen. -/
@[artikel "1:9" 2]
def art1_9_lid2_kanOntnemen (b : Art1_9_Band) (verzoekGewezenPartner gegrondeRedenen : Bool) : Bool :=
  verzoekGewezenPartner && gegrondeRedenen &&
    match b with
    | .geeindigd (.echtscheiding levend) _ => !levend
    | .geeindigd .partnerschapArt80c_c_d _ => true
    | _ => false

/-- **Koppelpunt art. 2.25 Wet BRP.** Art. 1:9 lid 1 en 3: bevoegd de geslachtsnaam van de (gewezen)
echtgenoot of partner te voeren, zolang de rechtbank de bevoegdheid niet heeft ontnomen (lid 2). -/
@[artikel "1:9"]
def art1_9_bevoegd (b : Art1_9_Band) (ontnomen : Bool) : Bool :=
  !ontnomen &&
    match b with
    | .geen => false
    | .bestaand => true
    | .geeindigd _ nieuweBand => !nieuweBand

/-- Art. 1:9 lid 1: de drie manieren om die naam te gebruiken. -/
@[artikel "1:9" 1]
inductive Art1_9_Naamgebruik where
  | alleenPartner
  | partnerVoorEigen
  | partnerNaEigen
  deriving DecidableEq, Repr

/-- Art. 1:9 lid 1: de naam die iemand voert. -/
@[artikel "1:9" 1]
def Art1_9_Naamgebruik.naam (eigen partner : String) : Art1_9_Naamgebruik → String
  | .alleenPartner => partner
  | .partnerVoorEigen => partner ++ "-" ++ eigen
  | .partnerNaEigen => eigen ++ "-" ++ partner

/-- Tijdens het huwelijk en na een overlijden kan de rechtbank de bevoegdheid niet ontnemen, en na een
echtscheiding niet zolang er afstammelingen uit het huwelijk leven. -/
theorem art1_9_lid2_nietOntneembaar (v g n : Bool) :
    art1_9_lid2_kanOntnemen .bestaand v g = false ∧
    art1_9_lid2_kanOntnemen (.geeindigd .anders n) v g = false ∧
    art1_9_lid2_kanOntnemen (.geeindigd (.echtscheiding true) n) v g = false := by
  simp [art1_9_lid2_kanOntnemen]

end Wetgeving.BurgerlijkWetboek
