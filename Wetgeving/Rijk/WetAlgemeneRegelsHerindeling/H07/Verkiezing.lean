import Wetgeving.Rijk.Gemeentewet.H02.Samenstelling
import Wetgeving.Rijk.Kieswet.HC.Termijnen
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen

/-!
# Wet algemene regels herindeling, art. 52, 53, 55 en 56: de herindelingsverkiezing en de nieuwe raad

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>

`j` is steeds het jaar waarin de herindeling ingaat: op 1 januari van `j`. De verkiezing is in het jaar ervoor.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open Wetgeving.Kalender

/-- Een gemeente die opgaat in een nieuwe gemeente. -/
@[artikel "52"]
structure Fusiegemeente where
  naam : String
  inwoners : Nat
  deriving DecidableEq, Repr

/-- Art. 52, tweede zin: de gemeente met de meeste inwoners bereidt de verkiezing voor. Bij een gelijk aantal zegt de wet niets; hier wint de eerste. -/
@[artikel "52"]
def art52_voorbereider : List Fusiegemeente → Option Fusiegemeente
  | [] => none
  | g :: l => some (l.foldl (fun a b => if a.inwoners < b.inwoners then b else a) g)

/-- Art. 55 lid 2: "de maandag in de periode van 5 tot en met 11 oktober voorafgaand aan de datum van herindeling". -/
@[artikel "55" 2]
def art55_lid2_kandidaatstelling (j : Nat) : Dag := Kieswet.weekdagIn .maandag (Datum.nr ⟨j - 1, 10, 5⟩)

/-- Art. 55 lid 2: "de vierenveertigste dag na de kandidaatstelling". -/
@[artikel "55" 2]
def art55_lid2_stemming (kandidaatstelling : Dag) : Dag := kandidaatstelling + 44

/-- **De stemming valt elk jaar op een woensdag van 18 tot en met 24 november.** -/
theorem art55_stemmingInNovember (j : Nat) :
    weekdag (art55_lid2_stemming (art55_lid2_kandidaatstelling j)) = .woensdag ∧
      Datum.nr ⟨j - 1, 11, 18⟩ ≤ art55_lid2_stemming (art55_lid2_kandidaatstelling j) ∧
      art55_lid2_stemming (art55_lid2_kandidaatstelling j) ≤ Datum.nr ⟨j - 1, 11, 24⟩ := by
  have h := Kieswet.weekdagIn_juist .maandag (Datum.nr ⟨j - 1, 10, 5⟩)
  refine ⟨Kieswet.art_J1_woensdag _ h.1, ?_⟩
  have h1 := h.2
  unfold art55_lid2_stemming art55_lid2_kandidaatstelling
  generalize Kieswet.weekdagIn .maandag (Datum.nr ⟨j - 1, 10, 5⟩) = k at h1
  unfold Datum.nr at h1 ⊢
  simp only [dagenVoorMaand] at h1 ⊢
  generalize beginJaar (j - 1) = b at *
  generalize (if schrikkel (j - 1) = true then 1 else 0) = s at *
  have k : ∀ b s k : Nat, b + (273 + s) + (5 - 1) ≤ k ∧ k ≤ b + (273 + s) + (5 - 1) + 6 →
      b + (304 + s) + (18 - 1) ≤ k + 44 ∧ k + 44 ≤ b + (304 + s) + (24 - 1) := by omega
  exact k _ _ _ h1

/-- **De nieuwe raad is altijd ruim een maand voor de herindeling gekozen**: er liggen ten minste 38 dagen tussen. -/
theorem art55_opTijdGekozen (j : Nat) (hj : 2 ≤ j) :
    art55_lid2_stemming (art55_lid2_kandidaatstelling j) + 38 ≤ Datum.nr ⟨j, 1, 1⟩ := by
  have h := (art55_stemmingInNovember j).2.2
  have hb := beginJaar_succ (j - 1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hb
  generalize art55_lid2_stemming (art55_lid2_kandidaatstelling j) = x at *
  unfold Datum.nr at h ⊢
  simp only [dagenVoorMaand, jaarLengte] at h hb ⊢
  have k : ∀ b c s l x : Nat, x ≤ b + (304 + s) + (24 - 1) → c = b + l → l = 365 + s → x + 38 ≤ c + 0 + (1 - 1) := by omega
  refine k _ _ _ _ _ h hb ?_
  split <;> rfl

/-! ## De grootte van de raad (art. 55 lid 1) -/

/-- Art. 55 lid 1: het inwonertal telt "per 1 januari van het jaar waarin de verkiezing plaatsvindt". -/
@[artikel "55" 1]
def art55_lid1_peildatum (verkiezing : Datum) : Datum := ⟨verkiezing.jaar, 1, 1⟩

/-- Art. 55 lid 1 met art. 8 Gemeentewet: het aantal leden, op het gezamenlijke inwonertal van het nieuwe grondgebied. -/
@[artikel "55" 1]
def art55_lid1_raadsleden (inwonersPerDeel : List Nat) : Nat := Gemeentewet.art8_lid1_raadsleden inwonersPerDeel.sum

/-- **Bij een herindeling telt een jongere bevolkingstelling dan bij een gewone verkiezing.** De Gemeentewet kijkt naar 1 januari van het jaar ervoor. -/
theorem art55_peildatumVerschilt (v : Datum) (h : 1 ≤ v.jaar) :
    (art55_lid1_peildatum v).jaar = (Gemeentewet.art1_lid2_peildatum v).jaar + 1 := by
  show v.jaar = v.jaar - 1 + 1
  omega

/-- **Samengaan kost raadszetels.** Twee gemeenten van 22.000 en 14.000 inwoners hebben samen 34 raadsleden; de nieuwe heeft er 25. -/
theorem art55_minderZetels : art55_lid1_raadsleden [22000, 14000] = 25 ∧
    Gemeentewet.art8_lid1_raadsleden 22000 + Gemeentewet.art8_lid1_raadsleden 14000 = 34 := by decide

/-! ## De wisseling van de raad (art. 53 en 56 lid 3) -/

/-- Wie op de datum van herindeling als raad optreedt (art. 53 lid 2). -/
@[artikel "53" 1, artikel "53" 2]
inductive Zittend where
  | nieuweRaad
  /-- De raad en wethouders van de gemeente die de verkiezing voorbereidde, alleen voor wat geen uitstel duldt. -/
  | raadVanVoorbereider
  deriving DecidableEq, Repr

/-- Art. 53 lid 2: de nieuwe raad begint pas als de geloofsbrieven van meer dan de helft van de leden onherroepelijk zijn goedgekeurd. -/
@[artikel "53" 1, artikel "53" 2]
def art53_zittend (raadsleden goedgekeurd : Nat) : Zittend :=
  if raadsleden < 2 * goedgekeurd then .nieuweRaad else .raadVanVoorbereider

/-- Art. 53 lid 2: mag er een besluit worden genomen? De tijdelijke raad doet alleen wat niet kan wachten. -/
@[artikel "53" 2]
def Zittend.magBesluiten (z : Zittend) (duldtUitstel : Bool) : Bool := z == .nieuweRaad || !duldtUitstel

/-- De raad heeft een oneven aantal leden (art. 8 Gemeentewet), dus **"meer dan de helft" is hier hetzelfde als "ten minste de helft"**. -/
theorem art53_helft (inwoners g : Nat) :
    art53_zittend (Gemeentewet.art8_lid1_raadsleden inwoners) g = .nieuweRaad ↔ Gemeentewet.art8_lid1_raadsleden inwoners ≤ 2 * g := by
  have h := Gemeentewet.art8_oneven inwoners
  unfold art53_zittend
  split
  · simp; omega
  · simp; omega

/-- **Besluiten die kunnen wachten, wachten tot de helft van de nieuwe raad is goedgekeurd**; wat geen uitstel duldt, kan altijd. -/
theorem art53_wachten (inwoners g : Nat) :
    ((art53_zittend (Gemeentewet.art8_lid1_raadsleden inwoners) g).magBesluiten true = true ↔ Gemeentewet.art8_lid1_raadsleden inwoners ≤ 2 * g) ∧
      (art53_zittend (Gemeentewet.art8_lid1_raadsleden inwoners) g).magBesluiten false = true := by
  rw [← art53_helft]
  cases art53_zittend (Gemeentewet.art8_lid1_raadsleden inwoners) g <;> decide

/-- Art. 56 lid 3: de eerste vergadering. Gewoonlijk "de eerste werkdag, volgende op de datum van herindeling"; is de nieuwe raad te laat goedgekeurd
(`later`: de dag waarop dat onherroepelijk werd), dan niet voordat veertien dagen zijn verlopen. Een werkdag is hier een dag die volgens de Algemene
termijnenwet meetelt. -/
@[artikel "56" 3]
def art56_lid3_eersteVergadering (h : Dag) (later : Option Dag) : Dag :=
  match later with
  | none => AlgemeneTermijnenwet.verschuif (h + 1)
  | some d => d + 14 + 1

/-- **Op de dag van de herindeling zelf vergadert de nieuwe raad nooit**, want die dag is de oude raad net afgetreden en is het Nieuwjaar. -/
theorem art56_nietOpDeDagZelf (h : Dag) : h < art56_lid3_eersteVergadering h none :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self h) (AlgemeneTermijnenwet.eersteVanaf_grens _ _ (h + 1)).1

end Wetgeving.WetAlgemeneRegelsHerindeling
