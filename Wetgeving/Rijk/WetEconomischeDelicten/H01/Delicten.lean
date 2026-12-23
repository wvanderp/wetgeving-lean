import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H22.Overgangsrecht
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wet op de economische delicten: kwalificatie en straf bij de Omgevingswet

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 1a (alleen voor zover het
Omgevingswet 5.1 lid 1 onder a betreft), 2 leden 1 en 4 en 6 lid 1.

APV 6:1 lid 3 verklaart art. 1a "van toepassing" op overtreding van APV 2:10 lid 2 onder d, 2:11 lid 2 en
2:12. Art. 1a noemt geen verordening van een gemeente. De weg loopt via de Omgevingswet: een
vergunningplicht uit de APV die volgens art. 22.8 Omgevingswet als verbod van art. 5.1 lid 1 onder a
geldt, valt onder art. 1a.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafrecht

/-- De categorieën van art. 1a. -/
@[artikel "1a"]
inductive Art1a_Categorie where
  | onder1
  | onder2
  | onder3
  deriving DecidableEq, Repr

/-- Art. 1a onder 1°: de belangen waarmee het verbod van Omgevingswet 5.1 lid 1 onder a is gesteld. -/
@[artikel "1a"]
inductive Belang where
  | veiligheid
  | gezondheid
  | milieu
  | watersystemen
  | zuiveringtechnischWerk
  | monumenten
  /-- Een ander belang, bijvoorbeeld uiterlijk aanzien of bruikbaarheid van de weg. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1a onder 1° en 2°: Omgevingswet 5.1 lid 1 onder a. Met een genoemd belang valt het verbod onder
1°, "in overige gevallen" onder 2°. -/
@[artikel "1a"]
def art1a_ow5_1_lid1_a (belangen : List Belang) : Art1a_Categorie :=
  if belangen.any (· != .ander) then .onder1 else .onder2

/-- Koppelpunt: de categorie voor het handelen zonder een vergunning die de APV eist. `none` als de
vergunningplicht geen omgevingsvergunningplicht is; dan is art. 1a niet van toepassing. -/
@[artikel "1a"]
def art1a_lokaleVergunning (vergunningVereist alleenInOmgevingsplan : Bool) (belangen : List Belang) :
    Option Art1a_Categorie :=
  if Omgevingswet.art22_8_isOmgevingsvergunning vergunningVereist alleenInOmgevingsplan then
    some (art1a_ow5_1_lid1_a belangen)
  else none

/-- Art. 2 leden 1 en 4: misdrijf bij opzet (onder 1° en 2°), anders overtreding; onder 3° altijd een
overtreding. -/
@[artikel "2"]
def art2_feitsoort (c : Art1a_Categorie) (opzettelijk : Bool) : Feitsoort :=
  match c with
  | .onder1 | .onder2 => if opzettelijk then .misdrijf else .overtreding
  | .onder3 => .overtreding

/-- Een strafmaximum van art. 6 lid 1. Een taakstraf is in alle gevallen mogelijk. -/
structure Strafmaximum where
  vrijheidsstraf : Hoofdstraf
  maanden : Nat
  geldboete : Boetecategorie
  deriving DecidableEq, Repr

/-- Art. 6 lid 1 onder 1°–5°. Onder 3° geldt alleen voor de misdrijven van onder 2°. -/
@[artikel "6" 1]
def art6_lid1 (c : Art1a_Categorie) (opzettelijk gewoonte : Bool) : Strafmaximum :=
  match art2_feitsoort c opzettelijk, c with
  | .misdrijf, .onder1 => ⟨.gevangenisstraf, 72, .vijfde⟩
  | .misdrijf, _ => if gewoonte then ⟨.gevangenisstraf, 48, .vijfde⟩ else ⟨.gevangenisstraf, 24, .vierde⟩
  | .overtreding, .onder1 => ⟨.hechtenis, 12, .vierde⟩
  | .overtreding, _ => ⟨.hechtenis, 6, .vierde⟩

/-- Art. 6 lid 1, slot: de naast hogere categorie als de waarde van de goederen hoger is dan een vierde
van het maximum. De zesde categorie heeft geen hogere. -/
@[artikel "6" 1]
def art6_lid1_boete (s : Strafmaximum) (waardeGoederen : Nat) : Boetecategorie :=
  if art23_lid4_bedrag s.geldboete < 4 * waardeGoederen then s.geldboete.volgende.getD s.geldboete
  else s.geldboete

/-- Zelfs de lichtste straf voor een economisch delict uit art. 1a is zwaarder dan APV 6:1 lid 1 (drie
maanden hechtenis of een boete van de tweede categorie). -/
theorem art6_zwaarderDanGemeentelijkeStraf (c : Art1a_Categorie) (o g : Bool) :
    3 < (art6_lid1 c o g).maanden ∧ Boetecategorie.nummer .tweede < (art6_lid1 c o g).geldboete.nummer := by
  cases c <;> cases o <;> cases g <;> decide

/-- Een uitweg maken zonder vergunning, met een verbod in het belang van de verkeersveiligheid: categorie
1°. Opzettelijk is dat een misdrijf met ten hoogste zes jaar. -/
example : art1a_lokaleVergunning true true [.veiligheid, .ander] = some .onder1 ∧
    art2_feitsoort .onder1 true = .misdrijf ∧
    art6_lid1 .onder1 true false = ⟨.gevangenisstraf, 72, .vijfde⟩ := by decide

/-- Is de vergunning geen omgevingsvergunning, dan levert art. 1a niets op. -/
theorem art1a_buitenOmgevingsplan (v : Bool) (b : List Belang) :
    art1a_lokaleVergunning v false b = none := by
  cases v <;> rfl

end Wetgeving.WetEconomischeDelicten
