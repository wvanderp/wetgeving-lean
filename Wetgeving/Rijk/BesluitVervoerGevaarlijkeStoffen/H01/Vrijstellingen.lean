import Basis.Verwijzing
import Wetgeving.Rijk.WetVervoerGevaarlijkeStoffen.H01.Reikwijdte
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Consumentenvuurwerk
import Wetgeving.Rijk.RegelingVervoerOverLandGevaarlijkeStoffen.H01.Vervoer

/-!
# Besluit vervoer gevaarlijke stoffen, art. 4: toegestane handelingen

Bron: BWBR0008080, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0008080/2026-08-01>

Art. 4 staat handelingen toe die anders onder de regels van het ADR vallen. Voor de APV zijn van
belang: onderdeel g (particulier, huishoudelijk gebruik) en onderdeel h (sinds 1 augustus 2026 alleen fop- en schertsvuurwerk). De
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
  /-- h: "vuurwerk dat op grond van artikel 2.1.1 van het Vuurwerkbesluit is aangewezen als fop- en schertsvuurwerk", voor
  eigen gebruik, ten hoogste 25 kg per vervoermiddel. -/
  | h_vuurwerk (artikel : Vuurwerkbesluit.PyrotechnischArtikel) (eigenGebruik : Bool)
      (gewichtGram : Nat)
  deriving DecidableEq, Repr

/-- Art. 4 lid 1. -/
@[artikel "4" 1]
def art4_lid1_toegestaan : Art4_Grond → Bool
  | .bijzondereGroep => true
  | .g_huishoudelijk beroep geschikt hoeveelheid => !beroep && geschikt && hoeveelheid
  | .h_vuurwerk a eigen w => Vuurwerkbesluit.art2_1_1_aangewezenAlsFopEnScherts a && eigen && decide (w ≤ 25000)

/-- Art. 4 lid 4: alleen als de stof deugdelijk is verpakt of bewaard en de handelingen met de
vereiste behoedzaamheid geschieden. -/
@[artikel "4" 4]
def art4_lid4_toegestaan (g : Art4_Grond) (deugdelijkVerpakt behoedzaam : Bool) : Bool :=
  art4_lid1_toegestaan g && deugdelijkVerpakt && behoedzaam

/-- Wat onderdeel h toestaat, verbiedt art. 1.2.5 lid 2 van het Vuurwerkbesluit niet: aangewezen fop- en schertsvuurwerk is
daar uitgezonderd (art. 2.3.7). -/
theorem art4_h_vuurwerkbesluit (a : Vuurwerkbesluit.PyrotechnischArtikel) (eigen : Bool) (w : Nat)
    (b : Option Vuurwerkbesluit.Art1_2_5_Bestemming) (h : art4_lid1_toegestaan (.h_vuurwerk a eigen w) = true) :
    Vuurwerkbesluit.art1_2_5_lid2_verboden a b = false := by
  simp only [art4_lid1_toegestaan, Bool.and_eq_true] at h
  simp [Vuurwerkbesluit.art1_2_5_lid2_verboden, Vuurwerkbesluit.art2_1_1_fopEnScherts a h.1.1]

/-- Een particulier die carbid in de auto meeneemt voor carbidschieten, kan zich niet op
onderdeel g beroepen als het niet voor huishoudelijk gebruik is bestemd. -/
theorem art4_carbidschieten (h : Bool) :
    art4_lid1_toegestaan (.g_huishoudelijk false false h) = false := by
  simp [art4_lid1_toegestaan]

/-- Art. 4 naast de gewone regels: de handeling is toegestaan. De vrijstelling van art. 4 geldt (`grond`), of
de Regeling vervoer over land van gevaarlijke stoffen verbiedt de handeling niet. -/
@[artikel "4"]
def art4_handelingToegestaan (grond : Option Art4_Grond) (deugdelijkVerpakt behoedzaam : Bool)
    (v : Vervoer) (a : Aanwijzing) (t : RegelingVervoerOverLandGevaarlijkeStoffen.Transport)
    (overigeVoorschriften : Bool) : Bool :=
  grond.any (art4_lid4_toegestaan · deugdelijkVerpakt behoedzaam) ||
    !RegelingVervoerOverLandGevaarlijkeStoffen.art3_verboden v a t overigeVoorschriften

/-- Wie carbid voor eigen huishoudelijk gebruik goed verpakt in de auto vervoert, hoeft niet aan de
voorschriften van het ADR te voldoen. Is het carbid voor carbidschieten, dan wel. -/
example :
    let v : Vervoer :=
      { stof := carbid, handeling := .vervoeren, middel := .motorvoertuigVierWielen 180 }
    art4_handelingToegestaan (some (.g_huishoudelijk false true true)) true true v .voorwaardelijk
      { zicht := 1000 } false = true ∧
    art4_handelingToegestaan (some (.g_huishoudelijk false false true)) true true v .voorwaardelijk
      { zicht := 1000 } false = false ∧
    art4_handelingToegestaan none true true v .voorwaardelijk { zicht := 1000 } true = true := by
  decide

end Wetgeving.BesluitVervoerGevaarlijkeStoffen
