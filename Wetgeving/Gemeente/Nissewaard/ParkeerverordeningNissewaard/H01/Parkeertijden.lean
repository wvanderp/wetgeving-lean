import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Parkeer- en parkeerbelastingverordening Nissewaard, art. 1.2 en 1.3: zones en parkeertijden

Bron: CVDR431849, versie 17, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR431849/17>

De precieze grenzen van de zones (art. 1.2 en de kaarten) zijn invoer.
-/

namespace Wetgeving.ParkeerverordeningNissewaard

open Wetgeving.Kalender

/-- Art. 1.2 en 1.3: de zones. -/
@[artikel "1.2" 2, artikel "1.2" 3, artikel "1.3" 2]
inductive Zone where
  /-- Centrum Kern: Gorsstraat tussen Dr. J.M. den Uyllaan en Damstraat, Damstraat en Sluisstraat. -/
  | kernGorsstraat
  /-- De rest van Centrum Kern. -/
  | kern
  | noord | oost | zuid
  /-- Staat wel in de tabel van art. 1.3, maar niet in de opsomming van art. 1.2. -/
  | gildenwijk
  | camperterrein
  deriving DecidableEq, Repr

/-- Art. 1.3 lid 1: "feestdag": zes van de acht feestdagen van de Algemene termijnenwet. -/
@[artikel "1.3" 1]
def art1_3_lid1_feestdag (d : Dag) : Bool :=
  let f := AlgemeneTermijnenwet.feestdagenVan (jaarVan d)
  [f.nieuwjaarsdag, f.tweedePaasdag, f.hemelvaartsdag, f.tweedePinksterdag, f.eersteKerstdag, f.tweedeKerstdag].contains d

/-- Art. 1.3 lid 2 en 3: een koopavond: donderdag, en van 1 tot en met 4 en 21 tot en met 24 december ook de andere avonden van maandag tot
en met vrijdag. -/
@[artikel "1.3" 2, artikel "1.3" 3]
def art1_3_koopavond (d : Dag) : Bool :=
  let t := datumVan d
  !art1_3_lid1_feestdag d &&
    (weekdag d == .donderdag ||
      (t.maand == 12 && ((decide (1 ≤ t.dag) && decide (t.dag ≤ 4)) || (decide (21 ≤ t.dag) && decide (t.dag ≤ 24))) && !(weekdag d).isWeekend))

/-- Art. 1.3 lid 2: het tijdvak waarin op die dag wordt betaald, in minuten na middernacht. `none`: de hele dag gratis. -/
@[artikel "1.3" 2]
def art1_3_lid2_tijden (z : Zone) (d : Dag) : Option (Nat × Nat) :=
  if z = .camperterrein then some (0, klok 24 0)
  else if weekdag d = .zondag || art1_3_lid1_feestdag d then
    match z with
    | .kern | .kernGorsstraat => some (klok 12 0, klok 17 0)
    | _ => none
  else match z with
    | .kernGorsstraat => some (klok 9 0, klok 21 0)
    | .gildenwijk => some (klok 9 0, klok 18 30)
    | _ => some (klok 9 0, if art1_3_koopavond d then klok 21 0 else klok 18 30)

/-- Moet er op dat moment worden betaald? -/
@[artikel "1.3" 2]
def art1_3_betaald (z : Zone) (d : Dag) (minuut : Nat) : Bool := (art1_3_lid2_tijden z d).any fun t => inTijdvak t.1 t.2 minuut

/-- **Op Koningsdag en Bevrijdingsdag betaalt u gewoon.** Art. 1.3 lid 1 noemt die twee niet, de Algemene termijnenwet wel. In 2027 vallen zij
op dinsdag en woensdag. -/
theorem art1_3_koningsdag :
    let dagen := [Datum.nr ⟨2027, 4, 27⟩, Datum.nr ⟨2027, 5, 5⟩]
    ∀ d ∈ dagen, AlgemeneTermijnenwet.isFeestdag d = true ∧ art1_3_betaald .noord d (klok 12 0) = true := by decide +kernel

/-- Elke feestdag van de verordening is er ook een van de wet. -/
theorem art1_3_feestdag_wettelijk (d : Dag) (h : art1_3_lid1_feestdag d = true) : AlgemeneTermijnenwet.isFeestdag d = true := by
  simp only [art1_3_lid1_feestdag, AlgemeneTermijnenwet.isFeestdag, AlgemeneTermijnenwet.art3_lid1_feestdagen, List.contains_eq_mem,
    List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h ⊢
  rcases h with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **Op zondag is alleen Centrum Kern betaald**, en het camperterrein. -/
theorem art1_3_zondag (z : Zone) (d : Dag) (h : weekdag d = .zondag) :
    (art1_3_lid2_tijden z d).isSome = true ↔ z = .kern ∨ z = .kernGorsstraat ∨ z = .camperterrein := by
  cases z <;> simp [art1_3_lid2_tijden, h]

/-- In de Gorsstraat, Damstraat en Sluisstraat is het elke avond tot 21.00 uur betaald, elders in de Kern alleen op koopavond. Maandag 21
december 2026 is zo'n extra koopavond, maandag 14 december niet. -/
theorem art1_3_avond :
    let avond := klok 20 0
    let gewoon := Datum.nr ⟨2026, 12, 14⟩
    let koop := Datum.nr ⟨2026, 12, 21⟩
    art1_3_betaald .kernGorsstraat gewoon avond = true ∧ art1_3_betaald .kern gewoon avond = false ∧
      art1_3_betaald .kern koop avond = true ∧ art1_3_betaald .gildenwijk koop avond = false := by decide +kernel

end Wetgeving.ParkeerverordeningNissewaard
