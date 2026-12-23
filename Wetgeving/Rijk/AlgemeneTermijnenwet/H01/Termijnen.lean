import Basis.Verwijzing
import Basis.Tijd

/-! Algemene termijnenwet (BWBR0002448), zoals geldend op 9 februari 2024. -/

namespace Wetgeving.AlgemeneTermijnenwet

/-- Art. 3 lid 1. De kalender levert de dagnummers van de genoemde feestdagen. -/
@[artikel "3" 1]
structure Feestdagen where
  nieuwjaarsdag : Dag
  tweedePaasdag : Dag
  hemelvaartsdag : Dag
  tweedePinksterdag : Dag
  verjaardagKoning : Dag
  vijfMei : Dag
  eersteKerstdag : Dag
  tweedeKerstdag : Dag

/-- Art. 3 lid 1: de algemeen erkende feestdagen van een kalenderjaar. -/
@[artikel "3" 1]
def art3_lid1_feestdagen (f : Feestdagen) : List Dag :=
  [f.nieuwjaarsdag, f.tweedePaasdag, f.hemelvaartsdag, f.tweedePinksterdag,
    f.verjaardagKoning, f.vijfMei, f.eersteKerstdag, f.tweedeKerstdag]

/-- Art. 3 leden 2 en 3: Goede Vrijdag en de dagen die zijn aangewezen in een
gelijkstellingsbesluit dat in de Staatscourant is bekendgemaakt. -/
@[artikel "3"]
def art3_gelijkgesteldeDagen (goedeVrijdag : Dag) (dagenUitBesluit : List Dag) : List Dag :=
  goedeVrijdag :: dagenUitBesluit

/-- Art. 1–3: een dag die meetelt voor het minimum van art. 2 en waarop een
vooruitgerekende termijn mag eindigen. De predicaten halen hun gegevens uit de kalender. -/
@[artikel "3"]
def art3_teltMee (weekend feestdag gelijkgesteld : Bool) : Bool :=
  !weekend && !feestdag && !gelijkgesteld

/-- Art. 1 lid 2: de einddagregel geldt voor vooruitgerekende termijnen. -/
@[artikel "1" 1]
def art1_lid1_vanToepassing (teruggerekend : Bool) : Bool := !teruggerekend

/-- Art. 1 lid 1: de nominale einddag als die meetelt, anders de eerste dag erna
die meetelt. Ook de einddag zelf valt binnen de termijn. -/
@[artikel "1" 1]
def art1_lid1_einddag (teltMee : Dag → Bool) (nominaal einde : Dag) : Prop :=
  nominaal ≤ einde ∧ teltMee einde = true ∧
    ∀ d, nominaal ≤ d → d < einde → teltMee d = false

/-- Art. 2: bij een nominale duur van ten minste drie dagen moet de termijn
ten minste twee meetellende dagen bevatten. `eerste` en `laatste` tellen beide mee
als grenzen van het interval. -/
@[artikel "2"]
def art2_voldoendeDagen (teltMee : Dag → Bool) (nominaleDuur : Nat)
    (eerste laatste : Dag) : Prop :=
  3 ≤ nominaleDuur → ∃ d₁ d₂, eerste ≤ d₁ ∧ d₁ < d₂ ∧ d₂ ≤ laatste ∧
    teltMee d₁ = true ∧ teltMee d₂ = true

/-- Art. 1 lid 1 en art. 2 samen, voor een vooruitgerekende termijn waarop de wet
van toepassing is. De gecorrigeerde einddag is de vroegste dag vanaf de nominale
einddag die aan beide eisen voldoet. De kalender en de eerste dag zijn invoer. -/
@[artikel "1" 1]
def einddagVooruit (teltMee : Dag → Bool) (nominaleDuur : Nat)
    (eerste nominaal einde : Dag) : Prop :=
  (nominaal ≤ einde ∧ teltMee einde = true ∧ art2_voldoendeDagen teltMee nominaleDuur eerste einde) ∧
    ∀ d, nominaal ≤ d → d < einde →
      ¬ (teltMee d = true ∧ art2_voldoendeDagen teltMee nominaleDuur eerste d)

/-- Art. 1 en 2: de voorwaarden bepalen hoogstens één gecorrigeerde einddag. -/
theorem einddagVooruit_uniek {teltMee : Dag → Bool} {duur : Nat}
    {eerste nominaal a b : Dag}
    (ha : einddagVooruit teltMee duur eerste nominaal a)
    (hb : einddagVooruit teltMee duur eerste nominaal b) : a = b := by
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (hb.2 a ha.1.1 h ha.1.2).elim
  · exact h
  · exact (ha.2 b hb.1.1 h hb.1.2).elim

/-- Art. 4 onder a: de eenheid waarin de termijn in het voorschrift is omschreven. -/
@[artikel "4"]
inductive Termijnduur where
  | uren (aantal : Nat)
  | dagen (aantal : Nat)
  | weken (aantal : Nat)
  | maanden (aantal : Nat)
  | jaren (aantal : Nat)

/-- Art. 4 onder a: de grenzen gelden per gebruikte eenheid. -/
@[artikel "4"]
def art4_a_uitgeslotenDuur : Termijnduur → Bool
  | .uren _ => true
  | .dagen n => n > 90
  | .weken n => n > 12
  | .maanden n => n > 3
  | .jaren n => n ≥ 1

/-- Art. 4 onder b en c: aanduiding van de termijnen die naar onderwerp zijn uitgezonderd. -/
@[artikel "4"]
inductive Onderwerp where
  | bekendmaking | inwerkingtreding | buitenwerkingtreding | vrijheidsbeneming | overig

/-- Art. 4: de uitsluitingen naar duur en onderwerp. -/
@[artikel "4"]
def art4_uitgesloten (duur : Termijnduur) (onderwerp : Onderwerp) : Bool :=
  art4_a_uitgeslotenDuur duur || match onderwerp with
  | .overig => false
  | _ => true

/-- Art. 5: op termijnen in een AMvB werken art. 1–4 overeenkomstig door,
behoudens een afwijkende bepaling bij AMvB. -/
@[artikel "5"]
def art5_vanOvereenkomstigeToepassing (afwijkendeBepaling : Bool) : Bool := !afwijkendeBepaling

/-- Art. 5a: de openbare lichamen waarin de wet mede van toepassing is. -/
@[artikel "5a"]
inductive Art5a_OpenbaarLichaam where
  | bonaire | sintEustatius | saba

-- Een driedagentermijn met slechts één meetellende dag loopt door, ook als
-- de nominale einddag zelf meetelt.
example : einddagVooruit (fun d => decide (2 ≤ d)) 3 0 2 3 := by
  refine ⟨⟨by decide, by decide, fun _ => ⟨2, 3, by decide, by decide, by decide,
    by decide, by decide⟩⟩, ?_⟩
  intro d _ hVoor ⟨_, hVoldoende⟩
  obtain ⟨d₁, d₂, _, hVolgorde, hBovengrens, hTeltMee, _⟩ := hVoldoende (by decide)
  have : 2 ≤ d₁ := of_decide_eq_true hTeltMee
  exact (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_lt_succ hVoor) this))
    (Nat.lt_of_lt_of_le hVolgorde hBovengrens)

-- De grens van 90 dagen is inclusief; 13 weken valt buiten de regeling.
example : art4_a_uitgeslotenDuur (.weken 13) = true ∧
    art4_a_uitgeslotenDuur (.dagen 90) = false := by decide

end Wetgeving.AlgemeneTermijnenwet
