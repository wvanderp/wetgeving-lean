import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluiten afwijkende sluitingstijden Nieuwjaarsnacht en Koningsnacht

Besluiten van de burgemeester op grond van APV 2:30 lid 1:

* 2020: CVDR634952/1 (Gemeenteblad 2019, 318371), het besluit dat APV 6:5 lid 3 noemt;
* 2024: Gemeenteblad 2023, 501504, het laatste besluit vóór de peildatum.

Beide werken alleen op de genoemde nachten. Op 9 februari 2024 geldt geen van beide.
-/

namespace Wetgeving.AfwijkendeSluitingstijdenNissewaard2020

/-- Waar de openbare inrichting ligt: binnen of buiten de "Gebiedsbegrenzing Centrum" van
Spijkenisse (tekening bij het besluit). -/
inductive Gebied where
  | centrumSpijkenisse | elders
  deriving DecidableEq, Repr

/-- De twee lezingen van art. 1 lid 4 van het besluit voor 2020. -/
inductive Lezing where
  /-- "In afwijking van het tweede lid", zoals het er staat. -/
  | letterlijk
  /-- In afwijking van het dérde lid (Koningsnacht), zoals vermoedelijk is bedoeld. -/
  | bedoeld
  deriving DecidableEq, Repr

/-- Art. 2 (2020): het besluit geldt voor het jaar 2020. -/
@[artikel "2"]
def art2_looptijd2020 : Looptijd := ⟨⟨2020, 1, 1⟩, some ⟨2020, 12, 31⟩⟩

/-- Art. 2 (2024): in werking op 1 januari 2024, ingetrokken met ingang van 3 januari 2024. -/
@[artikel "2"]
def art2_looptijd2024 : Looptijd := ⟨⟨2024, 1, 1⟩, some ⟨2024, 1, 2⟩⟩

/-- Art. 1 lid 2–4 (2020). Geeft `none` als het besluit voor die dag geen andere sluitingstijd
vaststelt, en anders of de inrichting op die minuut gesloten is. -/
@[artikel "1"]
def art1_gesloten2020 (l : Lezing) (g : Gebied) (d : Datum) (minuut : Nat) : Option Bool :=
  if d = ⟨2020, 1, 1⟩ then some false
  else if d = ⟨2020, 4, 27⟩ then
    match l, g with
    | .bedoeld, .centrumSpijkenisse => some false
    | _, _ => some (inTijdvak (klok 3 0) (klok 6 0) minuut)
  else none

/-- Art. 1 lid 2 (2024): één uur langer open; gesloten vanaf 02.00 uur op 1 januari 2024. Het
besluit noemt geen eindtijd. Interpretatie: de gewone eindtijd van een maandag, 06.00 uur
(APV 2:29 lid 1). -/
@[artikel "1" 2]
def art1_gesloten2024 (d : Datum) (minuut : Nat) : Option Bool :=
  if d = ⟨2024, 1, 1⟩ then some (inTijdvak (klok 2 0) (klok 6 0) minuut) else none

/-- Koppelpunt voor APV 2:30: de afwijkende sluitingstijd op een datum, of `none` als alleen de
gewone tijden van 2:29 gelden. -/
@[artikel "1"]
def art1_afwijking (l : Lezing) (g : Gebied) (d : Datum) (minuut : Nat) : Option Bool :=
  (art1_gesloten2020 l g d minuut).orElse fun _ => art1_gesloten2024 d minuut

/-- Op de peildatum is er geen afwijkende sluitingstijd en is geen van de besluiten van kracht. -/
theorem art1_nietOpPeildatum (l : Lezing) (g : Gebied) (m : Nat) :
    art1_afwijking l g peildatum m = none ∧ art2_looptijd2020.geldtOp peildatum = false ∧
      art2_looptijd2024.geldtOp peildatum = false :=
  ⟨rfl, by decide, by decide⟩

/-- **Bevinding.** Letterlijk voegt art. 1 lid 4 (2020) niets toe: in de Nieuwjaarsnacht gold al
nergens een sluitingstijd, en in de Koningsnacht sluit ook het centrum om 03.00 uur. -/
theorem art1_lid4_letterlijkZonderEffect (d : Datum) (m : Nat) :
    art1_gesloten2020 .letterlijk .centrumSpijkenisse d m = art1_gesloten2020 .letterlijk .elders d m :=
  rfl

/-- In de bedoelde lezing blijft het centrum in de Koningsnacht open. -/
example : art1_afwijking .letterlijk .centrumSpijkenisse ⟨2020, 4, 27⟩ (klok 4 0) = some true ∧
    art1_afwijking .bedoeld .centrumSpijkenisse ⟨2020, 4, 27⟩ (klok 4 0) = some false := by decide

/-- 1 januari 2024 was een maandag, dus de gewone sluitingstijd was 01.00 uur; het besluit maakt
daar 02.00 uur van. -/
example : Kalender.weekdag (Datum.nr ⟨2024, 1, 1⟩) = .maandag ∧
    art1_afwijking .letterlijk .elders ⟨2024, 1, 1⟩ (klok 1 30) = some false ∧
    art1_afwijking .letterlijk .elders ⟨2024, 1, 1⟩ (klok 2 0) = some true := by decide

end Wetgeving.AfwijkendeSluitingstijdenNissewaard2020
