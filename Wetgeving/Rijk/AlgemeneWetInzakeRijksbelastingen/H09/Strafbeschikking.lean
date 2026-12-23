import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking

/-!
# Algemene wet inzake rijksbelastingen: fiscale strafbeschikking

Bron: BWBR0002320, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 76 leden 1–3.

APV 3:7 lid 2 onder b stelt met een veroordeling gelijk: vrijwillige betaling van een geldsom als bedoeld
in "artikel 76, derde lid, onder a" AWR. Op de peildatum bestaat dat onderdeel niet. Lid 3 regelt het
horen bij een hoge boete; lid 2 kent een geldboete en aanwijzingen a–d, geen vrijwillige betaling.
-/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

open Wetgeving.WetboekVanStrafvordering (Strafbeschikking)

/-- Art. 76 lid 2: de aanwijzingen. -/
@[artikel "76" 2]
inductive Art76_lid2_Aanwijzing where
  | a_afstandVoorwerpen
  | b_uitleveringOfWaarde
  /-- c: het geschatte voordeel aan de Staat voldoen, in euro. -/
  | c_voordeelVoldoen (euro : Nat)
  | d_alsnogVoldoenAanVerplichting
  deriving DecidableEq, Repr

/-- Een fiscale strafbeschikking: een geldboete (lid 2) en aanwijzingen. -/
structure FiscaleStrafbeschikking where
  basis : Strafbeschikking
  aanwijzingen : List Art76_lid2_Aanwijzing := []
  verdachteVoorafGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 76 lid 1: het bestuur van 's Rijks belastingen is uitsluitend bevoegd zolang het proces-verbaal
niet volgens art. 80 lid 2 bij de officier van justitie ligt. -/
@[artikel "76" 1]
def art76_lid1_bestuurBevoegd (feitUitBelastingwet procesverbaalBijOfficier : Bool) : Bool :=
  feitUitBelastingwet && !procesverbaalBijOfficier

/-- Art. 76 lid 3: horen vooraf is nodig bij een geldboete van meer dan € 2.000. -/
@[artikel "76" 3]
def art76_lid3_nageleefd (s : FiscaleStrafbeschikking) : Bool :=
  decide (s.basis.geldboete ≤ 2000) || s.verdachteVoorafGehoord

/-- De leden en onderdelen van art. 76 op de peildatum: per lid de letters. -/
@[artikel "76"]
def art76_onderdelen : Nat → List Char
  | 2 => ['a', 'b', 'c', 'd']
  | _ => []

/-- De verwijzing van APV 3:7 lid 2 onder b naar lid 3 onder a loopt op de peildatum leeg. -/
theorem art76_lid3_geenOnderdeelA : 'a' ∉ art76_onderdelen 3 := by decide

/-- De eerste dag van de huidige tekst (Wet OM-afdoening, Stb. 2006/330, i.w.tr. Stb. 2011/308). -/
@[artikel "76"]
def art76_huidigeTekstVanaf : Datum := ⟨2011, 7, 1⟩

/-- De onderdelen van art. 76 op dag `op`. Vóór 1 juli 2011 noemde lid 3 de voorwaarden waaronder het
bestuur van 's Rijks belastingen van strafvervolging afzag: a. betaling van een geldsom, b. afstand,
c. uitlevering, d. voldoening van het voordeel en e. alsnog voldoen aan de verplichting (bron:
toestand 2011-01-01_0; die tekst van art. 76 gold sinds 1 februari 2006). Is zo'n voorwaarde vóór 1 juli
2011 gesteld, dan blijft de oude tekst gelden (Stb. 2006/330, art. XI). -/
@[artikel "76"]
def art76_onderdelenOp (op : Datum) (lid : Nat) : List Char :=
  if op.nr < art76_huidigeTekstVanaf.nr then
    if lid = 3 then ['a', 'b', 'c', 'd', 'e'] else []
  else art76_onderdelen lid

example : (art76_onderdelenOp ⟨2011, 6, 30⟩ 3).contains 'a' = true ∧
    (art76_onderdelenOp ⟨2011, 7, 1⟩ 3).contains 'a' = false := by decide

/-- Een fiscale strafbeschikking is zelf een strafbeschikking. Zij telt daarom, met een geldboete van
€ 500 of meer, langs APV 3:7 lid 1 onder i mee zodra zij onherroepelijk is. -/
def FiscaleStrafbeschikking.onherroepelijkOp (s : FiscaleStrafbeschikking)
    (v : WetboekVanStrafvordering.Verzet) (nu : Dag) : Bool :=
  s.basis.onherroepelijkOp v nu

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
