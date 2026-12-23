import Basis.Verwijzing
import Wetgeving.Rijk.WetVervoerGevaarlijkeStoffen.H01.Reikwijdte
import Wetgeving.Rijk.Vuurwerkbesluit.H01.Begrippen

/-!
# Besluit vervoer gevaarlijke stoffen, art. 4: toegestane handelingen

Bron: BWBR0008080, toestand 1 januari 2024 (`BWBR0008080_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0008080/2024-02-09>

Art. 4 staat handelingen toe die anders onder de regels van het ADR vallen. Voor de APV zijn van
belang: onderdeel g (particulier, huishoudelijk gebruik) en onderdeel h (consumentenvuurwerk). De
wet blijft op die handelingen van toepassing: lid 4 stelt er eigen eisen aan.
-/

namespace Wetgeving.BesluitVervoerGevaarlijkeStoffen

open Wetgeving.WetVervoerGevaarlijkeStoffen

/-- Art. 4 lid 1: de grond waarop de handeling is toegestaan. -/
@[artikel "4" 1]
inductive Art4_Grond where
  /-- a–f: ambtenaren, opruimingsdiensten, munitie en landbouw. -/
  | bijzondereGroep
  /-- g: niet voor beroep of onderneming, geschikt en bestemd voor eigen huishoudelijk gebruik, in
  een redelijke hoeveelheid. -/
  | g_huishoudelijk (beroepOfOnderneming geschiktEnBestemd redelijkeHoeveelheid : Bool)
  /-- h: aangewezen vuurwerk (art. 2.1.1 Vuurwerkbesluit) voor eigen gebruik, ten hoogste 25 kg
  per vervoermiddel. -/
  | h_vuurwerk (artikel : Vuurwerkbesluit.PyrotechnischArtikel) (eigenGebruik : Bool)
      (gewichtGram : Nat)
  deriving DecidableEq, Repr

/-- Art. 4 lid 1. -/
@[artikel "4" 1]
def art4_lid1_toegestaan : Art4_Grond → Bool
  | .bijzondereGroep => true
  | .g_huishoudelijk beroep geschikt hoeveelheid => !beroep && geschikt && hoeveelheid
  | .h_vuurwerk a eigen w => Vuurwerkbesluit.art2_1_1_aangewezen a && eigen && decide (w ≤ 25000)

/-- Art. 4 lid 4: alleen als de stof deugdelijk is verpakt of bewaard en de handelingen met de
vereiste behoedzaamheid geschieden. -/
@[artikel "4" 4]
def art4_lid4_toegestaan (g : Art4_Grond) (deugdelijkVerpakt behoedzaam : Bool) : Bool :=
  art4_lid1_toegestaan g && deugdelijkVerpakt && behoedzaam

/-- Een particulier die carbid in de auto meeneemt voor carbidschieten, kan zich niet op
onderdeel g beroepen als het niet voor huishoudelijk gebruik is bestemd. -/
theorem art4_carbidschieten (h : Bool) :
    art4_lid1_toegestaan (.g_huishoudelijk false false h) = false := by
  simp [art4_lid1_toegestaan]

/-! ## Nodig uit andere regelingen -/

vereist RegelingVervoerOverLandGevaarlijkeStoffen voor art4_lid4_toegestaan
  omdat "welke stoffen zijn aangewezen en welke eisen anders gelden"

end Wetgeving.BesluitVervoerGevaarlijkeStoffen
