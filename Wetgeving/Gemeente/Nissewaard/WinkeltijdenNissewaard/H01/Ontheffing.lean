import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard.H01.Vrijstelling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Beslistermijn

/-!
# Verordening Winkeltijden Nissewaard 2021, art. 3–5: ontheffing

Art. 3 geeft het college een ontheffingsbevoegdheid (Wtw art. 3 lid 2), art. 4 de
beslistermijn en art. 5 de gronden voor intrekking of wijziging.

Open normen zijn invoer: "op ontoelaatbare wijze nadelig beïnvloed" (art. 3 lid 3) en
"naar hun oordeel noodzakelijk" (art. 5 onder b) laat de verordening aan het college.
-/

namespace Wetgeving.WinkeltijdenNissewaard

open Wetgeving.Winkeltijdenwet (Tijdstip Verbod art2_geldt)

/-! ## Art. 3: ontheffing -/

/-- Art. 3 lid 1: burgemeester en wethouders verlenen de ontheffing. -/
@[artikel "3" 1]
def art3_lid1_bevoegd : Gemeentewet.Orgaan := .college

/-- Art. 3 lid 1 gebruikt de bevoegdheid die Wtw art. 3 lid 2 de raad laat toekennen. -/
theorem art3_lid1_bevoegd_wet : art3_lid1_bevoegd = Winkeltijdenwet.art3_lid2_ontheffingsorgaan :=
  rfl

/-- Art. 3 lid 1: "op aanvraag ontheffing … van de in artikel 2 van de Winkeltijdenwet
vervatte verboden", dus alle verboden van art. 2, ook onder c en lid 2.
Lid 2: een beperking naar tijdsruimte en naar waren die mogen worden verkocht. `none` is geen
beperking. `Waar` is het soort goed dat de aanvrager wil verkopen. -/
@[artikel "3" 1]
structure Art3_Ontheffing (Waar : Type) where
  verboden : List Verbod
  tijdsruimte : Option (Tijdstip → Bool) := none
  waren : Option (Waar → Bool) := none

/-- Art. 3 leden 1–2: de ontheffing heft verbod `v` op `t` op, als bij het openhouden alleen
`verkocht` wordt verkocht. -/
@[artikel "3"]
def Art3_Ontheffing.dekt {Waar : Type} (o : Art3_Ontheffing Waar) (verkocht : List Waar)
    (v : Verbod) (t : Tijdstip) : Bool :=
  o.verboden.contains v && (o.tijdsruimte.map (· t)).getD true &&
    (o.waren.map fun mag => verkocht.all mag).getD true

/-- Art. 2 en 3 met Wtw art. 2 lid 1: een geopende winkel is in overtreding. De vrijstellingen
van Wtw art. 6 en 8 (geloof, AMvB) zijn invoer via `anders`. -/
@[artikel "3"]
def art3_overtreding {Waar : Type} (o : Option (Art3_Ontheffing Waar)) (verkocht : List Waar)
    (anders : Verbod → Tijdstip → Bool) (t : Tijdstip) : Bool :=
  Winkeltijdenwet.art2_lid1_overtreding (fun v t => art2_vrijgesteld v t || anders v t)
    (fun v t => (o.map fun o => o.dekt verkocht v t).getD false) t

/-- Zonder ontheffing en andere vrijstellingen is de overtreding het omgekeerde van art. 2. -/
theorem art3_overtreding_zonderOntheffing {Waar : Type} (verkocht : List Waar) (t : Tijdstip) :
    art3_overtreding (none : Option (Art3_Ontheffing Waar)) verkocht (fun _ _ => false) t =
      !art2_magOpenZonderOntheffing t := by
  simp [art3_overtreding, art2_magOpenZonderOntheffing]

/-- Een ontheffing kan de winkel alleen méér openingstijd geven: wie zonder ontheffing open mag,
mag dat ook met. -/
theorem art3_ontheffing_monotoon {Waar : Type} (o : Art3_Ontheffing Waar) (verkocht : List Waar)
    (anders : Verbod → Tijdstip → Bool) (t : Tijdstip)
    (h : art3_overtreding none verkocht anders t = false) :
    art3_overtreding (some o) verkocht anders t = false := by
  simp_all [art3_overtreding, Winkeltijdenwet.art2_lid1_overtreding,
    Winkeltijdenwet.art2_lid1_verboden]

/-- Art. 3 lid 3: de ontheffing "kan worden geweigerd" als de woon- en leefsituatie of de
openbare orde in de omgeving van de winkel op ontoelaatbare wijze nadelig wordt beïnvloed door
de openstelling op basis van de ontheffing. Beide oordelen zijn invoer. De verordening noemt
geen andere weigeringsgronden. -/
@[artikel "3" 3]
def art3_lid3_weigeringsgrond (woonEnLeefsituatieOntoelaatbaarNadelig
    openbareOrdeOntoelaatbaarNadelig : Bool) : Bool :=
  woonEnLeefsituatieOntoelaatbaarNadelig || openbareOrdeOntoelaatbaarNadelig

/-! ## Art. 4: beslistermijn -/

/-- Art. 4 lid 1: binnen acht weken na de dag waarop de aanvraag is ontvangen. -/
@[artikel "4" 1]
def art4_lid1_beslistermijn : Nat := weken 8

/-- Art. 4 lid 2: verdaging met ten hoogste acht weken. -/
@[artikel "4" 2]
def art4_lid2_verdagingToegestaan (verdaging : Nat) : Bool := decide (verdaging ≤ weken 8)

/-- Art. 4: de laatste dag van de beslistermijn, eventueel verdaagd. Opschorting en
kalendercorrectie lopen via de Awb (`Awb.art4_15_einddag`). -/
@[artikel "4"]
def art4_uitersteDag (ontvangen : Dag) (verdaging : Nat) : Dag :=
  ontvangen + art4_lid1_beslistermijn + verdaging

/-- Art. 4 lid 1 is een wettelijke beslistermijn in de zin van Awb 4:13 lid 1. -/
theorem art4_lid1_awb (redelijk : Nat) :
    Awb.art4_13_beslisduur (some art4_lid1_beslistermijn) redelijk = 56 := rfl

/-- Art. 4: vóór opschorting duurt de beslistermijn ten hoogste zestien weken. -/
theorem art4_tenHoogste16Weken (ontvangen : Dag) (verdaging : Nat)
    (h : art4_lid2_verdagingToegestaan verdaging = true) :
    art4_uitersteDag ontvangen verdaging ≤ ontvangen + weken 16 := by
  simp only [art4_lid2_verdagingToegestaan, decide_eq_true_eq] at h
  simp only [art4_uitersteDag, art4_lid1_beslistermijn, weken] at *
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (by omega) ontvangen

/-! ## Art. 5: intrekken of wijzigen -/

/-- Art. 5: de gronden om een ontheffing in te trekken of te wijzigen. -/
@[artikel "5"]
inductive Art5_Grond where
  /-- a: onjuiste of onvolledige gegevens verstrekt ter verkrijging. -/
  | onjuisteGegevens
  /-- b: verandering van omstandigheden of inzichten maakt het naar het oordeel van het college
  noodzakelijk in het belang van de beschermde belangen. -/
  | veranderdeOmstandigheden
  /-- c: de exploitatie op basis van de ontheffing is gevaarlijk voor de openbare orde, de
  veiligheid of het woon- en leefklimaat. -/
  | gevaarExploitatie
  /-- d: voorschriften en beperkingen niet nagekomen. -/
  | nietNagekomen
  /-- e: geen gebruik gemaakt binnen een daarbij gestelde termijn. -/
  | nietGebruikt
  /-- f: de houder verzoekt het. -/
  | verzoekHouder
  deriving DecidableEq, Repr

/-- Art. 5 onder e: alleen als bij de ontheffing een termijn is gesteld, die is verstreken
zonder dat de ontheffing is gebruikt. -/
@[artikel "5"]
def art5_e_nietGebruikt (termijn : Option Dag) (eersteGebruik : Option Dag) (nu : Dag) : Bool :=
  match termijn with
  | none => false
  | some einde => decide (einde < nu) && (eersteGebruik.map fun d => decide (einde < d)).getD true

/-- Art. 5: het college "kan" intrekken of wijzigen als één grond geldt; de keuze om het te
doen blijft bij het college. -/
@[artikel "5"]
def art5_bevoegd (geldt : Art5_Grond → Bool) : Bool :=
  [Art5_Grond.onjuisteGegevens, .veranderdeOmstandigheden, .gevaarExploitatie, .nietNagekomen,
    .nietGebruikt, .verzoekHouder].any geldt

/-- Art. 5: elk van de zes gronden is op zichzelf genoeg; zonder grond kan het college de ontheffing niet intrekken. -/
theorem art5_elkeGrondApart (g : Art5_Grond) :
    art5_bevoegd (fun x => x == g) = true ∧ art5_bevoegd (fun _ => false) = false := by
  cases g <;> decide

/-- Art. 5 onder e: stelde het college geen termijn, dan is niet-gebruiken geen reden om in te trekken, hoe lang het ook duurt. Met
een termijn is het dat pas op de dag erna. -/
theorem art5_e_alleenMetTermijn (einde nu : Dag) :
    art5_bevoegd (fun g => g == .nietGebruikt && art5_e_nietGebruikt none none nu) = false ∧
      art5_bevoegd (fun g => g == .nietGebruikt && art5_e_nietGebruikt (some einde) none einde) = false ∧
      art5_bevoegd (fun g => g == .nietGebruikt && art5_e_nietGebruikt (some einde) none (einde + 1)) = true := by
  simp [art5_bevoegd, art5_e_nietGebruikt]

/-- Wie op tijd begint, verliest de ontheffing niet op grond e. -/
theorem art5_e_opTijdGebruikt (einde d nu : Dag) (h : d ≤ einde) :
    art5_e_nietGebruikt (some einde) (some d) nu = false := by
  simp [art5_e_nietGebruikt]
  exact fun _ => h

end Wetgeving.WinkeltijdenNissewaard
