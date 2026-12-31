import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 1, art. 1:9: de geslachtsnaam van de echtgenoot of partner gebruiken

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Lid 1 en 2 spreken van een vrouw; lid 3 verklaart ze op de man van overeenkomstige toepassing. De regel
hangt dus niet van het geslacht af.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe een huwelijk of geregistreerd partnerschap is geëindigd, voor zover lid 2 dat onderscheidt. -/
@[artikel "1:9" 2]
inductive Art1_9_Einde where
  /-- Huwelijk door echtscheiding ontbonden; `levendeAfstammelingen`: daaruit zijn afstammelingen in
  leven als de rechtbank beslist. -/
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
ontnemen. Het gaat om "de haar in het eerste lid toegekende bevoegdheid": na een nieuwe band is er niets te ontnemen. -/
@[artikel "1:9" 2]
def art1_9_lid2_kanOntnemen (b : Art1_9_Band) (verzoekGewezenPartner gegrondeRedenen : Bool) : Bool :=
  verzoekGewezenPartner && gegrondeRedenen &&
    match b with
    | .geeindigd (.echtscheiding levend) nieuweBand => !nieuweBand && !levend
    | .geeindigd .partnerschapArt80c_c_d nieuweBand => !nieuweBand
    | _ => false

/-- **Koppelpunt art. 2.25 Wet BRP.** Art. 1:9 lid 1 en 3: bevoegd de geslachtsnaam van de (gewezen)
echtgenoot of partner te voeren, zolang de rechtbank de bevoegdheid niet heeft ontnomen (lid 2). `ontnomen` telt
alleen waar lid 2 dat toestaat. Wie getrouwd is, is "steeds bevoegd", ook als de naam na een eerdere scheiding van
dezelfde partner was ontnomen. -/
@[artikel "1:9"]
def art1_9_bevoegd (b : Art1_9_Band) (ontnomen : Bool) : Bool :=
  !(ontnomen && art1_9_lid2_kanOntnemen b true true) &&
    match b with
    | .geen => false
    | .bestaand => true
    | .geeindigd _ nieuweBand => !nieuweBand

/-- **Wie opnieuw met zijn ex trouwt, mag diens naam weer voeren**, ook al had de rechtbank dat na de scheiding
verboden. Tijdens een huwelijk of partnerschap houdt geen uitspraak de naam tegen. -/
theorem art1_9_lid1_steeds (ontnomen : Bool) : art1_9_bevoegd .bestaand ontnomen = true ∧
    art1_9_bevoegd (.geeindigd (.echtscheiding false) false) true = false := by cases ontnomen <;> decide

/-- **Wie alleen samenwoont, heeft geen recht op de naam van de ander**: lid 1 vraagt een huwelijk of geregistreerd partnerschap. Na een nieuw huwelijk is het recht op de naam van de vorige
partner weg. -/
theorem art1_9_lid1_zonderBand (e : Art1_9_Einde) (ontnomen : Bool) :
    art1_9_bevoegd .geen ontnomen = false ∧ art1_9_bevoegd (.geeindigd e true) ontnomen = false := by simp [art1_9_bevoegd]

/-- **De rechtbank ontneemt alleen wat iemand heeft**: wie de naam door een nieuw huwelijk al niet meer mag voeren, valt
niet onder lid 2. En een ontneming werkt precies waar zij kan. -/
theorem art1_9_lid2_alleenWatErIs (b : Art1_9_Band) (h : art1_9_lid2_kanOntnemen b true true = true) :
    art1_9_bevoegd b false = true ∧ art1_9_bevoegd b true = false := by
  cases b with
  | geeindigd e n => cases e <;> cases n <;> simp_all [art1_9_lid2_kanOntnemen, art1_9_bevoegd]
  | _ => simp [art1_9_lid2_kanOntnemen] at h

/-- Art. 1:9 lid 1: de drie manieren om die naam te gebruiken. -/
@[artikel "1:9" 1]
inductive Art1_9_Naamgebruik where
  | alleenPartner
  | partnerVoorEigen
  | partnerNaEigen
  deriving DecidableEq, Repr

/-- Art. 1:9 lid 1: de naam die iemand voert. Het streepje is gebruik; de wet zegt alleen welke naam voorgaat. -/
@[artikel "1:9" 1]
def Art1_9_Naamgebruik.naam (eigen partner : String) : Art1_9_Naamgebruik → String
  | .alleenPartner => partner
  | .partnerVoorEigen => partner ++ "-" ++ eigen
  | .partnerNaEigen => eigen ++ "-" ++ partner

/-- **Smit trouwt met De Vries**: de naam van de partner komt in plaats van de eigen, ervoor of erachter. -/
theorem art1_9_lid1_volgorde : Art1_9_Naamgebruik.alleenPartner.naam "Smit" "De Vries" = "De Vries" ∧
    Art1_9_Naamgebruik.partnerVoorEigen.naam "Smit" "De Vries" = "De Vries-Smit" ∧
    Art1_9_Naamgebruik.partnerNaEigen.naam "Smit" "De Vries" = "Smit-De Vries" := by decide

/-- Tijdens het huwelijk en na een overlijden kan de rechtbank de bevoegdheid niet ontnemen, en na een
echtscheiding niet zolang er afstammelingen uit het huwelijk leven. -/
theorem art1_9_lid2_nietOntneembaar (v g n : Bool) :
    art1_9_lid2_kanOntnemen .bestaand v g = false ∧
    art1_9_lid2_kanOntnemen (.geeindigd .anders n) v g = false ∧
    art1_9_lid2_kanOntnemen (.geeindigd (.echtscheiding true) n) v g = false := by
  simp [art1_9_lid2_kanOntnemen]

end Wetgeving.BurgerlijkWetboek
