import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Termijnen
import Wetgeving.Rijk.GelijkstellingFeestdagen2022.H01.Gelijkstelling
import Wetgeving.Rijk.GelijkstellingFeestdagen2025.H01.Gelijkstelling

/-!
# Algemene termijnenwet: feestdagen, werkdagen en einddag op de echte kalender

Art. 1–4 toegepast op `Wetgeving.Datum` en dagnummers. De regels zelf staan in
`Termijnen.lean`; hier zijn zij uitrekenbaar.

* `isFeestdag`, `isGelijkgesteld`, `teltMee`: art. 3 leden 1–3.
* `art1_2_einddag`: de gecorrigeerde einddag van een vooruitgerekende termijn (art. 1 en 2),
  met het bewijs dat zij aan `einddagVooruit` voldoet.
* `einddag`: dezelfde correctie voor een termijn met een wettelijke duur, inclusief
  de uitsluitingen van art. 4.
* `werkdagenTussen`: telling voor voorschriften die in werkdagen rekenen. Het begrip "werkdag"
  staat niet in deze wet; de telling neemt de dagen die volgens art. 3 meetellen.

De gelijkgestelde dagen zijn die van de besluiten van 8 maart 2022 (2023–2025) en 1 juli 2025 (2026–2028).
Voor andere jaren kent dit model alleen Goede Vrijdag.
-/

namespace Wetgeving.AlgemeneTermijnenwet

open Wetgeving.Kalender

/-- Art. 3 lid 1: "de dag waarop de verjaardag van de Koning wordt gevierd". De wet noemt de
datum niet. Aanname voor 2014 en later: 27 april, en 26 april als 27 april een zondag is. -/
@[artikel "3" 1]
def koningsdag (j : Nat) : Datum :=
  if weekdag (Datum.nr ⟨j, 4, 27⟩) = .zondag then ⟨j, 4, 26⟩ else ⟨j, 4, 27⟩

/-- Art. 3 lid 1: de feestdagen van kalenderjaar `j`. -/
@[artikel "3" 1]
def feestdagenVan (j : Nat) : Feestdagen :=
  let p := (pasen j).nr
  { nieuwjaarsdag := Datum.nr ⟨j, 1, 1⟩
    tweedePaasdag := p + 1
    hemelvaartsdag := p + 39
    tweedePinksterdag := p + 50
    verjaardagKoning := (koningsdag j).nr
    vijfMei := Datum.nr ⟨j, 5, 5⟩
    eersteKerstdag := Datum.nr ⟨j, 12, 25⟩
    tweedeKerstdag := Datum.nr ⟨j, 12, 26⟩ }

/-- Art. 3 lid 1: is de dag een algemeen erkende feestdag? Eerste Paas- en Pinksterdag staan
niet in de opsomming; zij vallen altijd op zondag. -/
@[artikel "3" 1]
def isFeestdag (d : Dag) : Bool :=
  (art3_lid1_feestdagen (feestdagenVan (jaarVan d))).contains d

/-- Art. 3 leden 2 en 3: Goede Vrijdag en de dagen uit de gelijkstellingsbesluiten van 2022 en 2025. -/
@[artikel "3"]
def isGelijkgesteld (d : Dag) : Bool :=
  (art3_gelijkgesteldeDagen ((pasen (jaarVan d)).nr - 2)
    ((GelijkstellingFeestdagen2022.art1_gelijkgesteldeDagen ++
      GelijkstellingFeestdagen2025.art1_gelijkgesteldeDagen).map Datum.nr)).contains d

/-- Art. 1–3 op de echte kalender: geen zaterdag, zondag, feestdag of gelijkgestelde dag. -/
@[artikel "1"]
def teltMee (d : Dag) : Bool :=
  art3_teltMee (weekdag d).isWeekend (isFeestdag d) (isGelijkgesteld d)

/-- De eerste dag vanaf `d` die meetelt, gezocht over ten hoogste `n` dagen. -/
def eersteVanaf (telt : Dag → Bool) : Nat → Dag → Dag
  | 0, d => d
  | n + 1, d => if telt d then d else eersteVanaf telt n (d + 1)

theorem eersteVanaf_grens (telt : Dag → Bool) (n : Nat) :
    ∀ d : Dag, d ≤ eersteVanaf telt n d ∧
      ∀ x : Dag, d ≤ x → x < eersteVanaf telt n d → telt x = false := by
  induction n with
  | zero => intro d; exact ⟨Nat.le_refl _, fun x h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
  | succ n ih =>
    intro d
    unfold eersteVanaf
    split
    · exact ⟨Nat.le_refl _, fun x h1 h2 => absurd h2 (Nat.not_lt.2 h1)⟩
    · rename_i h
      obtain ⟨h1, h2⟩ := ih (d + 1)
      refine ⟨Nat.le_trans (Nat.le_succ d) h1, fun x hx hl => ?_⟩
      rcases Nat.eq_or_lt_of_le hx with rfl | hx
      · simpa using h
      · exact h2 x hx hl

/-- Zoekruimte in dagen. De langste reeks aaneengesloten vrije dagen is veel korter. -/
def zoekruimte : Nat := 14

/-- Art. 1 lid 1 en art. 2: de gecorrigeerde einddag van een vooruitgerekende termijn.
`eerste` is de eerste dag van de termijn, `nominaal` de laatste dag vóór correctie. -/
@[artikel "1", artikel "2"]
def art1_2_einddag (telt : Dag → Bool) (nominaleDuur : Nat) (eerste nominaal : Dag) : Dag :=
  let een := eersteVanaf telt zoekruimte eerste
  let twee := eersteVanaf telt zoekruimte (een + 1)
  if 3 ≤ nominaleDuur then eersteVanaf telt zoekruimte (max nominaal twee)
  else eersteVanaf telt zoekruimte nominaal

/-- De berekening voldoet aan de regel uit art. 1 en 2, zolang de zoekruimte volstaat (de drie
gevonden dagen tellen mee; dat is per geval uit te rekenen). -/
theorem art1_2_einddag_juist (telt : Dag → Bool) (duur : Nat) (eerste nominaal : Dag)
    (h1 : telt (eersteVanaf telt zoekruimte eerste) = true)
    (h2 : telt (eersteVanaf telt zoekruimte (eersteVanaf telt zoekruimte eerste + 1)) = true)
    (h3 : telt (art1_2_einddag telt duur eerste nominaal) = true) :
    einddagVooruit telt duur eerste nominaal (art1_2_einddag telt duur eerste nominaal) := by
  unfold art1_2_einddag at *
  simp only at *
  generalize he : eersteVanaf telt zoekruimte eerste = een at *
  generalize ht : eersteVanaf telt zoekruimte (een + 1) = twee at *
  obtain ⟨a1, a2⟩ := eersteVanaf_grens telt zoekruimte eerste
  obtain ⟨b1, b2⟩ := eersteVanaf_grens telt zoekruimte (een + 1)
  rw [he] at a1 a2
  rw [ht] at b1 b2
  split
  · rename_i hd
    simp only [hd, ite_true] at h3
    obtain ⟨c1, c2⟩ := eersteVanaf_grens telt zoekruimte (max nominaal twee)
    have c0 : twee ≤ max nominaal twee := Nat.le_max_right ..
    refine ⟨⟨Nat.le_trans (Nat.le_max_left ..) c1, h3,
      fun _ => ⟨een, twee, a1, b1, Nat.le_trans c0 c1, h1, h2⟩⟩, ?_⟩
    rintro d hn hl ⟨hm, hv⟩
    obtain ⟨d1, d2, g1, g2, g3, g4, g5⟩ := hv hd
    have k1 : een ≤ d1 := Nat.not_lt.1 fun h => by simp [a2 d1 g1 h] at g4
    have k2 : twee ≤ d2 := Nat.not_lt.1 fun h => by
      simp [b2 d2 (Nat.lt_of_le_of_lt k1 g2) h] at g5
    simp [c2 d (Nat.max_le.2 ⟨hn, Nat.le_trans k2 g3⟩) hl] at hm
  · rename_i hd
    simp only [hd, ite_false] at h3
    obtain ⟨c1, c2⟩ := eersteVanaf_grens telt zoekruimte nominaal
    refine ⟨⟨c1, h3, fun h => absurd h hd⟩, ?_⟩
    rintro d hn hl ⟨hm, _⟩
    simp [c2 d hn hl] at hm

/-- De nominale laatste dag van een termijn die op de dag na `beginpunt` gaat lopen. Een
termijn in uren heeft geen dag als einde en valt buiten de wet (art. 4 onder a). -/
def nominaleEinddag (beginpunt : Dag) : Termijnduur → Option Dag
  | .uren _ => none
  | .dagen n => some (beginpunt + n)
  | .weken n => some (beginpunt + 7 * n)
  | .maanden n => some (maandenLater beginpunt n)
  | .jaren n => some (jarenLater beginpunt n)

/-- Art. 1–4 samen: de laatste dag van een wettelijke, vooruitgerekende termijn die op de dag
na `beginpunt` begint. Valt de termijn onder art. 4, dan blijft de nominale dag staan. -/
@[artikel "1"]
def einddag (beginpunt : Dag) (duur : Termijnduur) (onderwerp : Onderwerp := .overig) :
    Option Dag :=
  (nominaleEinddag beginpunt duur).map fun n =>
    if art4_uitgesloten duur onderwerp then n
    else art1_2_einddag teltMee (n - beginpunt) (beginpunt + 1) n

/-- Verschuiven maakt een termijn in weken nooit korter. -/
theorem einddag_nietVroeger (beginpunt n einde : Nat) (h : einddag beginpunt (.weken n) = some einde) : beginpunt + 7 * n ≤ einde := by
  simp only [einddag, nominaleEinddag, Option.map_some, Option.some.injEq] at h
  subst h
  split
  · exact Nat.le_refl _
  · unfold art1_2_einddag
    simp only
    split
    · exact Nat.le_trans (Nat.le_max_left ..) (eersteVanaf_grens teltMee zoekruimte _).1
    · exact (eersteVanaf_grens teltMee zoekruimte _).1

/-- Art. 1 lid 1 als correctie op een losse einddag. Bruikbaar als `corrigeerEinddag` bij
termijnen van twee tot en met twaalf weken: art. 4 sluit die niet uit. -/
@[artikel "1" 1]
def verschuif : Dag → Dag := eersteVanaf teltMee zoekruimte

/-- Aantal meetellende dagen strikt tussen dag `a` en dag `b`. -/
def werkdagenTussen (a b : Dag) : Nat :=
  ((List.range (b - a - 1)).filter (fun i => teltMee (a + 1 + i))).length

/-- De laatste meetellende dag vóór `d`, gezocht over `zoekruimte` dagen. -/
def vorigeWerkdag (d : Dag) : Option Dag :=
  ((List.range zoekruimte).map (fun i => d - 1 - i)).find? teltMee

example : koningsdag 2025 = ⟨2025, 4, 26⟩ ∧ koningsdag 2024 = ⟨2024, 4, 27⟩ := by decide
-- Goede Vrijdag 2024, 10 mei 2024 (besluit) en Hemelvaartsdag tellen niet mee.
example : teltMee (Datum.nr ⟨2024, 3, 29⟩) = false ∧ teltMee (Datum.nr ⟨2024, 5, 10⟩) = false ∧
    teltMee (Datum.nr ⟨2024, 5, 9⟩) = false ∧ teltMee (Datum.nr ⟨2024, 5, 13⟩) = true := by decide
set_option maxRecDepth 8000 in
-- Twee weken na 25 april 2024 is Hemelvaartsdag; de termijn loopt door tot maandag 13 mei.
example : (einddag (Datum.nr ⟨2024, 4, 25⟩) (.weken 2)).map datumVan = some ⟨2024, 5, 13⟩ := by
  decide
set_option maxRecDepth 8000 in
-- Dertien weken valt buiten de wet: de termijn eindigt gewoon op zaterdag 11 mei 2024.
example : (einddag (Datum.nr ⟨2024, 2, 10⟩) (.weken 13)).map datumVan = some ⟨2024, 5, 11⟩ := by
  decide

end Wetgeving.AlgemeneTermijnenwet
