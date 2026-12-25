import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Drugsoverlast
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Evenementen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.HelingEnCarbid
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareInrichtingen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbareOrde
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.OpenbarePlaats
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Overlast
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H4.Milieu
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.VuurEnAs
import Wetgeving.Gemeente.Nissewaard.GebiedsontzeggingNissewaard.H01.Machtiging

/-!
# Hoofdstuk 2 — overtredingen die bij de bevoegdheden van de burgemeester meetellen

APV 2:75 (ophouding) noemt een vaste lijst artikelen. Bijlage 2 van de machtiging bij 2:78
(gebiedsontzegging) noemt een eigen lijst. Een `Ordeovertreding` draagt de feiten van een van die artikelen;
of het artikel is overtreden, beslist dat artikel zelf.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving
open Wetgeving.GebiedsontzeggingNissewaard (Gedraging)

/-- Een gedraging, met de feiten van het artikel waarop zij ziet. -/
inductive Ordeovertreding where
  | art2_1_lid1 (s : Art2_1_Situatie)
  | art2_10 (s : Art2_10_Situatie)
  | art2_11 (s : Art2_11_Situatie)
  | art2_16 (a : Art2_16_Afsluiting) (h : Art2_16_Handeling) (bevoegd : Bool)
  | art2_23 (lezing : ZuidHollandseOmgevingsverordening.Titellezing) (s : Art2_23_Situatie)
  | art2_26 (op : Datum) (a : Art2_24_Activiteit) (ordeVerstoord : Bool)
  | art2_31 (i : Art2_29_Inrichting) (g : Art2_31_Gedraging) (personeel : Bool) (t : Moment)
  | art2_47 (s : Art2_47_Situatie)
  | art2_48 (s : Art2_48_Situatie)
  | art2_48a (besluiten : List Lachgasbesluit) (s : Art2_48a_Situatie)
  | art2_49 (g : Art2_49_Gedraging) (redelijkDoel : Bool)
  | art2_50 (s : Art2_50_Situatie)
  | art2_50a (s : Art2_50a_Situatie)
  | art2_74 (s : Art2_74_Situatie)
  | art2_74a (s : Art2_74a_Situatie)
  | art4_8 (plaats : H1.Plaats) (doetNatuurlijkeBehoefte inBestemdToilet : Bool)
  | art5_34 (s : H5.Art5_34_Situatie)

/-- Het artikel is overtreden, volgens dat artikel zelf. -/
def Ordeovertreding.begaan : Ordeovertreding → Prop
  | .art2_1_lid1 s => art2_1_lid1_verboden s
  | .art2_10 s => art2_10_verboden s
  | .art2_11 s => art2_11_verboden s
  | .art2_16 a h b => art2_16_verboden a h b
  | .art2_23 l s => art2_23_verboden l s
  | .art2_26 op a o => art2_26_verboden op a (o = true)
  | .art2_31 i g p t => art2_31_verboden i g p t
  | .art2_47 s => art2_47_overtreding s = true
  | .art2_48 s => art2_48_overtreding s = true
  | .art2_48a b s => art2_48a_overtreding b s = true
  | .art2_49 g r => art2_49_overtreding g r = true
  | .art2_50 s => art2_50_overtreding s = true
  | .art2_50a s => art2_50a_overtreding s = true
  | .art2_74 s => art2_74_overtreding s = true
  | .art2_74a s => art2_74a_overtreding s = true
  | .art4_8 p d t => H4.art4_8_overtreding p d t = true
  | .art5_34 s => H5.art5_34_overtreding s = true

instance : DecidablePred Ordeovertreding.begaan := fun o => by
  cases o <;> unfold Ordeovertreding.begaan <;>
    (try unfold art2_16_verboden) <;> (try unfold art2_23_verboden) <;>
    (try unfold art2_26_verboden) <;> (try unfold art2_31_verboden) <;> infer_instance

/-- De limitatieve lijst van voorschriften in APV 2:75. De tekst noemt 2:73 nog, dat is vervallen. -/
@[artikel "2:75"]
inductive Art2_75_Voorschrift where
  | art2_1_lid1 | art2_10_lid1 | art2_11 | art2_16 | art2_23_lid1 | art2_47_lid1 | art2_48_lid1
  | art2_49 | art2_50 | art2_73 | art5_34_lid1
  deriving DecidableEq, Repr

/-- Het voorschrift van 2:75 waarop de gedraging ziet; `none`: niet genoemd in 2:75. -/
def Ordeovertreding.voorschrift : Ordeovertreding → Option Art2_75_Voorschrift
  | .art2_1_lid1 _ => some .art2_1_lid1
  | .art2_10 _ => some .art2_10_lid1
  | .art2_11 _ => some .art2_11
  | .art2_16 .. => some .art2_16
  | .art2_23 .. => some .art2_23_lid1
  | .art2_47 _ => some .art2_47_lid1
  | .art2_48 _ => some .art2_48_lid1
  | .art2_49 .. => some .art2_49
  | .art2_50 _ => some .art2_50
  | .art5_34 _ => some .art5_34_lid1
  | .art2_26 .. | .art2_31 .. | .art2_48a .. | .art2_50a _ | .art2_74 _ | .art2_74a _
  | .art4_8 .. => none

/-- De gedraging in bijlage 2 van de machtiging; `none`: niet genoemd in de bijlage. -/
def Ordeovertreding.bijlage2 : Ordeovertreding → Option Gedraging
  | .art2_1_lid1 _ => some .art2_1
  | .art2_10 _ => some .art2_10
  | .art2_11 _ => some .art2_11
  | .art2_16 .. => some .art2_16
  | .art2_23 .. => none
  | .art2_26 .. => some .art2_26
  | .art2_31 .. => some .art2_31
  | .art2_47 _ => some .art2_47
  | .art2_48 _ => some .art2_48
  | .art2_48a .. => some .art2_48a
  | .art2_49 .. => some .art2_49
  | .art2_50 _ => some .art2_50
  | .art2_50a _ => some .art2_50a
  | .art2_74 _ => some .art2_74
  | .art2_74a _ => some .art2_74a
  | .art4_8 .. => some .art4_8
  | .art5_34 _ => some .art5_34

/-- **Bevinding.** 2:75 en bijlage 2 van de machtiging noemen nog 2:73 (consumentenvuurwerk). Dat artikel is
vervallen, dus geen gedraging valt er nog onder. -/
theorem art2_73_leeg (o : Ordeovertreding) :
    o.voorschrift ≠ some .art2_73 ∧ o.bijlage2 ≠ some .art2_73 := by
  cases o <;> simp [Ordeovertreding.voorschrift, Ordeovertreding.bijlage2]

/-- Van de voorschriften van 2:75 ontbreekt in bijlage 2 alleen de veiligheid op het ijs (2:23). -/
theorem voorschrift_inBijlage2 (o : Ordeovertreding) (v : Art2_75_Voorschrift)
    (h : o.voorschrift = some v) (hv : v ≠ .art2_23_lid1) : o.bijlage2.isSome = true := by
  cases o <;> simp_all [Ordeovertreding.voorschrift, Ordeovertreding.bijlage2]

end Wetgeving.APVNissewaard2020.H2
