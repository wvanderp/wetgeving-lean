import Basis.Verwijzing
import Basis.Kalender

/-!
# Besluit voertuigen, hoofdstuk 3: de periodieke keuringsplicht (APK)

Bron: BWBR0025554, toestand `2023-01-01_0`, art. 4–12, met art. 72 en 73 Wegenverkeerswet 1994
(BWBR0006622, toestand `2024-01-01_0`). De toelichting bij APV 5:4 (defecte voertuigen) noemt de
keuringseisen; of de keuring zelf ontbreekt, volgt uit deze bepalingen.
-/

namespace Wetgeving.BesluitVoertuigen

/-- Feiten over een motorrijtuig of aanhangwagen. -/
structure Voertuig where
  /-- Art. 72 lid 1 Wvw 1994: een kenteken is opgegeven of moet zijn opgegeven. -/
  kenteken : Bool := true
  /-- Art. 4 lid 1 onder a–i, zoals een motorfiets, een bromfiets of een aanhangwagen van niet meer
  dan 3.500 kg. -/
  art4_lid1_uitgezonderd : Bool := false
  /-- Een taxi of ov-auto. -/
  taxiOfOvAuto : Bool := false
  bus : Bool := false
  ambulance : Bool := false
  /-- Art. 5: toegestane maximummassa boven 3.500 kg, geen landbouw- of bosbouwtrekker. -/
  zwaarGeenTrekker : Bool := false
  /-- Art. 8 onder a: verbrandingsmotor op gas of diesel. -/
  gasOfDiesel : Bool := false
  eersteToelating : Dag
  /-- Art. 73 lid 1 onder b Wvw 1994: de geldigheid van het kentekenbewijs is geschorst. -/
  geschorst : Bool := false
  /-- Art. 9, 10 en 12, en art. 73 lid 1 onder a Wvw 1994: keuringsdag, bijzonder kenteken,
  bedrijfsvoorraad of een andere voorgeschreven keuring. -/
  overigeUitzondering : Bool := false
  deriving Repr

/-- Art. 5–8: aantal jaren na de eerste toelating waarin nog geen keuringsbewijs nodig is. -/
@[artikel "5"]
def art5_art8_vrijeJaren (v : Voertuig) : Nat :=
  if v.zwaarGeenTrekker || v.taxiOfOvAuto || v.ambulance then 1 else if v.gasOfDiesel then 3 else 4

/-- De dag waarop art. 72 lid 1 Wvw 1994 voor het voertuig gaat gelden. -/
@[artikel "5"]
def art5_art8_begin (v : Voertuig) : Dag :=
  Kalender.jarenLater v.eersteToelating (art5_art8_vrijeJaren v)

/-- Art. 4 lid 2: vrijgesteld vanaf vijftig jaar na de eerste toelating. -/
@[artikel "4" 2]
def art4_lid2_vijftigJaar (v : Voertuig) (op : Dag) : Bool :=
  !(v.taxiOfOvAuto || v.bus) && decide (Kalender.jarenLater v.eersteToelating 50 ≤ op)

/-- Art. 72 lid 1 en 73 Wvw 1994 met art. 4–12 van dit besluit: een keuringsbewijs is nodig. -/
@[artikel "4"]
def art4_keuringsplicht (v : Voertuig) (op : Dag) : Bool :=
  v.kenteken && !v.art4_lid1_uitgezonderd && !v.geschorst && !v.overigeUitzondering &&
    decide (art5_art8_begin v ≤ op) && !art4_lid2_vijftigJaar v op

/-- Art. 11 met art. 72 Wvw 1994: het voertuig mag op de weg *staan*. `geldigTotEnMet` is de
laatste geldige dag van het keuringsbewijs. Na het begin van de plicht (lid 1) en na afloop van
het bewijs (lid 2) geldt een termijn van twee maanden. Voor *rijden* geldt die termijn niet. -/
@[artikel "11"]
def art11_magOpDeWegStaan (v : Voertuig) (geldigTotEnMet : Option Dag) (op : Dag) : Bool :=
  !art4_keuringsplicht v op ||
    match geldigTotEnMet with
    | some t => decide (op < Kalender.maandenLater (t + 1) 2)
    | none => decide (op < Kalender.maandenLater (art5_art8_begin v) 2)

/-- Een personenauto op benzine, toegelaten op 1 maart 2019, heeft op 1 maart 2023 een
keuringsbewijs nodig, een dieselauto al op 1 maart 2022. -/
example :
    let benzine : Voertuig := { eersteToelating := Datum.nr ⟨2019, 3, 1⟩ }
    art4_keuringsplicht benzine (Datum.nr ⟨2023, 2, 28⟩) = false ∧
    art4_keuringsplicht benzine (Datum.nr ⟨2023, 3, 1⟩) = true ∧
    art4_keuringsplicht { benzine with gasOfDiesel := true } (Datum.nr ⟨2022, 3, 1⟩) = true := by
  decide +kernel

/-- Is het keuringsbewijs op 30 november 2023 verlopen, dan mag de auto nog tot en met 31 januari
2024 op de weg staan; op de peildatum niet meer. -/
example :
    let auto : Voertuig := { eersteToelating := Datum.nr ⟨2015, 5, 1⟩ }
    let bewijs := some (Datum.nr ⟨2023, 11, 30⟩)
    art11_magOpDeWegStaan auto bewijs (Datum.nr ⟨2024, 1, 31⟩) = true ∧
    art11_magOpDeWegStaan auto bewijs (Datum.nr ⟨2024, 2, 9⟩) = false := by
    decide +kernel

end Wetgeving.BesluitVoertuigen
