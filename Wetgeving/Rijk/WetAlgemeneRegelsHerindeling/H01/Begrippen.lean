import Basis.Kalender
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Wet algemene regels herindeling, art. 1 en 2: begrippen, kaart en grensbeschrijving

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open Wetgeving.Kalender

/-! ## Wijziging van de indeling of grenscorrectie (art. 1 lid 1 onder b en d, lid 2) -/

/-- Het inwonertal van een betrokken gemeente vóór de wijziging en naar verwachting erna, gemeten op het tijdstip van art. 1 lid 2. -/
@[artikel "1" 1, artikel "1" 2]
structure Inwonersverloop where
  voor : Nat
  na : Nat
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder b en d: het inwonertal neemt "met 10% of meer" toe of af. -/
@[artikel "1" 1]
def Inwonersverloop.tienProcent (v : Inwonersverloop) : Bool :=
  decide (v.voor ≤ 10 * ((v.na - v.voor) + (v.voor - v.na)))

/-- Wat er met gemeenten gebeurt. -/
@[artikel "1" 1]
inductive Gebiedswijziging where
  | instellingOfOpheffing
  /-- Alleen de grens verschuift; per betrokken gemeente het verloop. -/
  | grens (betrokken : List Inwonersverloop)
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder b: wijziging van de gemeentelijke indeling. Eén gemeente die 10% wint of verliest is genoeg. -/
@[artikel "1" 1]
def Gebiedswijziging.wijzigtIndeling : Gebiedswijziging → Bool
  | .instellingOfOpheffing => true
  | .grens l => l.any (·.tienProcent)

/-- Art. 1 lid 1 onder d: grenscorrectie. Geen van de betrokken gemeenten haalt de 10%. -/
@[artikel "1" 1]
def Gebiedswijziging.grenscorrectie : Gebiedswijziging → Bool
  | .instellingOfOpheffing => false
  | .grens l => l.all (!·.tienProcent)

/-- **Elke gebiedswijziging is het een of het ander, nooit beide en nooit geen van beide.** -/
theorem Gebiedswijziging.eenVanBeide (w : Gebiedswijziging) : w.grenscorrectie = !w.wijzigtIndeling := by
  cases w with
  | instellingOfOpheffing => rfl
  | grens l => simp [grenscorrectie, wijzigtIndeling, List.not_any_eq_all_not]

/-- **De kleinste gemeente beslist.** Dezelfde tweehonderd inwoners zijn voor een stad niets, maar voor een dorp van tweeduizend precies tien
procent. Eén inwoner minder, en het blijft een grenscorrectie. -/
theorem Gebiedswijziging.kleinsteBeslist :
    (grens [⟨100000, 100200⟩, ⟨2000, 1800⟩]).wijzigtIndeling = true ∧
      (grens [⟨100000, 100199⟩, ⟨2000, 1801⟩]).grenscorrectie = true := by decide

/-! ## De datum van herindeling (art. 1 lid 1 onder h) en de grensbeschrijving (art. 2) -/

/-- Art. 1 lid 1 onder h: "1 januari volgend op de dag van inwerkingtreding van de herindelingsregeling". -/
@[artikel "1" 1]
def datumVanHerindeling (inwerkingtreding : Datum) : Datum := ⟨inwerkingtreding.jaar + 1, 1, 1⟩

/-- Hoe een herindelingsregeling tot stand komt (art. 2 lid 2 en 3). -/
@[artikel "2" 2, artikel "2" 3]
structure Totstandkoming where
  vastgesteld : Datum
  /-- De beschrijving van de grenzen door gedeputeerde staten. -/
  grensbeschrijving : Datum
  inwerkingtreding : Datum
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: de beschrijving komt "uiterlijk twee maanden na de vaststelling". Een termijn van de Algemene termijnenwet. -/
@[artikel "2" 2]
def Totstandkoming.beschrijvingOpTijd (t : Totstandkoming) : Bool :=
  (AlgemeneTermijnenwet.einddag t.vastgesteld.nr (.maanden 2)).any fun e => decide (t.grensbeschrijving.nr ≤ e)

/-- Art. 2 lid 3: de regeling treedt pas in werking na de vaststelling van de grensbeschrijving. -/
@[artikel "2" 3]
def Totstandkoming.volgordeGoed (t : Totstandkoming) : Bool := decide (t.grensbeschrijving.nr < t.inwerkingtreding.nr)

/-- 1 januari van het volgende jaar ligt altijd na een dag in dit jaar. -/
theorem datumVanHerindeling_later (d : Datum) (h : d.geldig = true) : d.nr < (datumVanHerindeling d).nr := by
  have hj : 1 ≤ d.jaar := by
    simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1.1.1
  have h1 := (dag_in_jaar d h).1
  have h2 := beginJaar_succ d.jaar hj
  show beginJaar d.jaar + dagenVoorMaand d.jaar d.maand + (d.dag - 1) < beginJaar (d.jaar + 1) + 0 + 0
  omega

/-- **Op de datum van herindeling staat de nieuwe grens altijd al vast op papier.** Dat volgt uit art. 2 lid 3 en art. 1 lid 1 onder h samen. -/
theorem Totstandkoming.grensBekend (t : Totstandkoming) (hg : t.inwerkingtreding.geldig = true) (h : t.volgordeGoed = true) :
    t.grensbeschrijving.nr < (datumVanHerindeling t.inwerkingtreding).nr :=
  Nat.lt_trans (of_decide_eq_true h) (datumVanHerindeling_later _ hg)

/-- **Eén dag kan een jaar schelen.** Treedt de regeling op 31 december in werking, dan is de herindeling een dag later; op 1 januari in werking
betekent een jaar wachten. -/
theorem datumVanHerindeling_grens (j : Nat) :
    datumVanHerindeling ⟨j, 12, 31⟩ = ⟨j + 1, 1, 1⟩ ∧ datumVanHerindeling ⟨j + 1, 1, 1⟩ = ⟨j + 2, 1, 1⟩ := ⟨rfl, rfl⟩

/-- **Wie de twee maanden voor de grensbeschrijving gebruikt, kan een jaar verliezen.** Een regeling van 15 november 2027 met een beschrijving op 17 januari
is op tijd, want 15 januari valt op een zaterdag. Maar zij kan dan pas in 2028 in werking treden, en de herindeling is in 2029. -/
theorem Totstandkoming.opTijdEnTochLater :
    (Totstandkoming.mk ⟨2027, 11, 15⟩ ⟨2028, 1, 17⟩ ⟨2028, 1, 18⟩).beschrijvingOpTijd = true ∧
      (Totstandkoming.mk ⟨2027, 11, 15⟩ ⟨2028, 1, 18⟩ ⟨2028, 1, 19⟩).beschrijvingOpTijd = false ∧
      (Totstandkoming.mk ⟨2027, 11, 15⟩ ⟨2028, 1, 17⟩ ⟨2028, 1, 18⟩).volgordeGoed = true ∧
      datumVanHerindeling ⟨2028, 1, 18⟩ = ⟨2029, 1, 1⟩ := by decide +kernel

end Wetgeving.WetAlgemeneRegelsHerindeling
