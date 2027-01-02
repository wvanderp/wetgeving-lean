import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 7A, art. 7A:2031: de Algemene termijnenwet en de feestdagen

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Waar een termijn van het Burgerlijk Wetboek staat, voor zover art. 7A:2031 lid 1 daar op let. -/
@[artikel "7A:2031" 1]
inductive Termijnplaats where
  /-- Art. 1:280 onder b. -/
  | art1_280b
  /-- Art. 1:281 lid 2. -/
  | art1_281lid2
  /-- Art. 3:252. -/
  | art3_252
  /-- Titel 10 van Boek 7, behalve art. 7:686a lid 4. -/
  | titel7_10
  /-- Art. 7:686a lid 4. -/
  | art7_686a_lid4
  | elders
  deriving DecidableEq, Repr

/-- Art. 7A:2031 lid 1: geldt de Algemene termijnenwet voor een termijn op deze plaats? -/
@[artikel "7A:2031" 1]
def Termijnplaats.atwGeldt : Termijnplaats → Bool
  | .art1_280b | .art1_281lid2 | .art3_252 | .titel7_10 => false
  | .art7_686a_lid4 | .elders => true

/-- Art. 7A:2031 lid 1: de laatste dag van een termijn die na `beginpunt` begint: zonder de Algemene termijnenwet de dag zelf, ook als dat een zondag of feestdag is. -/
@[artikel "7A:2031" 1]
def art7A_2031_einddag (plaats : Termijnplaats) (beginpunt : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) : Option Dag :=
  if plaats.atwGeldt then AlgemeneTermijnenwet.einddag beginpunt duur else AlgemeneTermijnenwet.nominaleEinddag beginpunt duur

/-- Art. 7A:2031 lid 1: een al uitgerekende laatste dag `d`, doorgeschoven als de Algemene termijnenwet op die plaats geldt. -/
@[artikel "7A:2031" 1]
def art7A_2031_verschuif (plaats : Termijnplaats) (d : Dag) : Dag := if plaats.atwGeldt then AlgemeneTermijnenwet.verschuif d else d

/-- **Een termijn in titel 10 eindigt ook op zaterdag**: twee weken na zaterdag 7 maart 2026 is zaterdag 21 maart, niet maandag 23 maart. Alleen de vervaltermijnen van art. 7:686a lid 4 schuiven. -/
theorem art7A_2031_weekend : let d := Datum.nr ⟨2026, 3, 7⟩
    art7A_2031_einddag .titel7_10 d (.weken 2) = some (Datum.nr ⟨2026, 3, 21⟩) ∧ art7A_2031_einddag .art7_686a_lid4 d (.weken 2) = some (Datum.nr ⟨2026, 3, 23⟩) ∧
    art7A_2031_verschuif .titel7_10 (Datum.nr ⟨2026, 3, 21⟩) = Datum.nr ⟨2026, 3, 21⟩ ∧ art7A_2031_verschuif .elders (Datum.nr ⟨2026, 3, 21⟩) = Datum.nr ⟨2026, 3, 23⟩ := by decide +kernel

/-- Art. 7A:2031 lid 2: de algemeen erkende feestdagen in dit wetboek zijn die van art. 3 van de Algemene termijnenwet en de daarmee gelijkgestelde dagen. Een weekend is geen feestdag. -/
@[artikel "7A:2031" 2]
def art7A_2031_feestdag (d : Dag) : Bool := AlgemeneTermijnenwet.isFeestdag d || AlgemeneTermijnenwet.isGelijkgesteld d

/-- **Een feestdag van het wetboek telt nooit als werkdag van de Algemene termijnenwet.** -/
theorem art7A_2031_geenWerkdag (d : Dag) (h : art7A_2031_feestdag d = true) : AlgemeneTermijnenwet.teltMee d = false := by
  simp [art7A_2031_feestdag] at h
  unfold AlgemeneTermijnenwet.teltMee AlgemeneTermijnenwet.art3_teltMee
  rcases h with h | h <;> simp [h]

end Wetgeving.BurgerlijkWetboek
