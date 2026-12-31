import Basis.VerkeerdeVerwijzing
import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluiten afwijkende sluitingstijden Nieuwjaarsnacht en Koningsnacht

Besluiten van de burgemeester op grond van APV 2:30 lid 1:

* 2020: CVDR634952/1 (Gemeenteblad 2019, 318371), het besluit dat APV 6:5 lid 3 noemt;
* 2024: CVDR704326/1 (Gemeenteblad 2023, 501504);
* 2025: CVDR726061/1 (Gemeenteblad 2024, 457408);
* 2026: CVDR748302/1 (Gemeenteblad 2025, 521199);
* 2027: CVDR769092/1 (Gemeenteblad 2026, 526417, 12 november 2026).

Zij werken alleen op de genoemde nachten. Sinds 2024 gaat het alleen nog om de Nieuwjaarsnacht.
-/

namespace Wetgeving.AfwijkendeSluitingstijdenNissewaard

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

/-- Een besluit voor één Nieuwjaarsnacht, sinds 2024 elk jaar hetzelfde opgebouwd. -/
structure Nieuwjaarsbesluit where
  jaar : Nat
  /-- Art. 1 lid 2, eerste deel: "een verruiming van de sluitingstijd van … uur". -/
  verruimingUren : Nat
  /-- Art. 1 lid 2, tweede deel: "gesloten vanaf … uur" op 1 januari. -/
  geslotenVanafUur : Nat
  /-- Art. 2: van de inwerkingtreding tot de intrekking. -/
  looptijd : Looptijd
  deriving DecidableEq, Repr

/-- Het besluit voor 2024, ingetrokken met ingang van 3 januari 2024. -/
@[artikel "1" 2, artikel "2"]
def art1_besluit2024 : Nieuwjaarsbesluit := ⟨2024, 1, 2, ⟨⟨2024, 1, 1⟩, some ⟨2024, 1, 2⟩⟩⟩

/-- Het besluit voor 2025, ingetrokken met ingang van 2 januari 2025. -/
@[artikel "1" 2, artikel "2"]
def art1_besluit2025 : Nieuwjaarsbesluit := ⟨2025, 1, 4, ⟨⟨2025, 1, 1⟩, some ⟨2025, 1, 1⟩⟩⟩

/-- Het besluit voor 2026, ingetrokken met ingang van 2 januari 2026. -/
@[artikel "1" 2, artikel "2"]
def art1_besluit2026 : Nieuwjaarsbesluit := ⟨2026, 3, 4, ⟨⟨2026, 1, 1⟩, some ⟨2026, 1, 1⟩⟩⟩

/-- Het besluit voor 2027, ingetrokken met ingang van 2 januari 2027. -/
@[artikel "1" 2, artikel "2"]
def art1_besluit2027 : Nieuwjaarsbesluit := ⟨2027, 1, 4, ⟨⟨2027, 1, 1⟩, some ⟨2027, 1, 1⟩⟩⟩

/-- De besluiten voor de Nieuwjaarsnacht sinds 2024. -/
def nieuwjaarsbesluiten : List Nieuwjaarsbesluit :=
  [art1_besluit2024, art1_besluit2025, art1_besluit2026, art1_besluit2027]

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

/-- Art. 1 lid 2 van een Nieuwjaarsbesluit: op 1 januari gesloten vanaf het genoemde uur. Twee keuzes:

* Het besluit noemt geen eindtijd. Wij nemen de gewone eindtijd van een doordeweekse dag, 06.00 uur (APV 2:29 lid 1); 1 januari viel of
  valt in alle vier de jaren door de week.
* Spreken de duur en het tijdstip elkaar tegen, dan volgen wij het tijdstip. De andere lezing is de duur: in 2027 dan dicht om 02.00 uur.
  Zie `APVNissewaard2020.H2.art2_30_verruimingKloptNiet`. -/
@[artikel "1" 2]
def Nieuwjaarsbesluit.gesloten (b : Nieuwjaarsbesluit) (d : Datum) (minuut : Nat) : Option Bool :=
  if d = ⟨b.jaar, 1, 1⟩ then some (inTijdvak (klok b.geslotenVanafUur 0) (klok 6 0) minuut) else none

/-- Koppelpunt voor APV 2:30: de afwijkende sluitingstijd op een datum, of `none` als alleen de
gewone tijden van 2:29 gelden. -/
@[artikel "1"]
def art1_afwijking (l : Lezing) (g : Gebied) (d : Datum) (minuut : Nat) : Option Bool :=
  (art1_gesloten2020 l g d minuut).orElse fun _ => nieuwjaarsbesluiten.findSome? (·.gesloten d minuut)

/-- Buiten 1 januari en, in 2020, 27 april stelt geen besluit een andere sluitingstijd vast. -/
theorem art1_alleenGenoemdeNachten (l : Lezing) (g : Gebied) (d : Datum) (m : Nat)
    (h1 : ¬(d.maand = 1 ∧ d.dag = 1)) (h2 : d ≠ ⟨2020, 4, 27⟩) : art1_afwijking l g d m = none := by
  have h (j : Nat) : d ≠ ⟨j, 1, 1⟩ := fun e => h1 (by simp [e])
  simp [art1_afwijking, art1_gesloten2020, nieuwjaarsbesluiten, Nieuwjaarsbesluit.gesloten, h, h2]

/-- **Het besluit voor 2027 werkt één dag.** Op oudejaarsdag 2026 en op 2 januari 2027 geldt geen enkel besluit en dus geen afwijkende sluitingstijd; op 1 januari 2027 alleen dat van 2027. -/
theorem art1_alleenNieuwjaarsdag (l : Lezing) (g : Gebied) (m : Nat) :
    art1_afwijking l g ⟨2026, 12, 31⟩ m = none ∧ art1_afwijking l g ⟨2027, 1, 2⟩ m = none ∧
      nieuwjaarsbesluiten.all (fun b => !b.looptijd.geldtOp ⟨2026, 12, 31⟩ && !b.looptijd.geldtOp ⟨2027, 1, 2⟩) = true ∧
      nieuwjaarsbesluiten.filter (·.looptijd.geldtOp ⟨2027, 1, 1⟩) = [art1_besluit2027] ∧ art2_looptijd2020.geldtOp ⟨2027, 1, 1⟩ = false :=
  ⟨art1_alleenGenoemdeNachten l g _ m (by decide) (by decide), art1_alleenGenoemdeNachten l g _ m (by decide) (by decide), by decide, by decide, by decide⟩

/-- Elk besluit geldt op 1 januari van zijn eigen jaar, een dag van maandag tot en met vrijdag. -/
theorem nieuwjaarsbesluiten_doordeweeks :
    nieuwjaarsbesluiten.all (fun b => b.looptijd.geldtOp ⟨b.jaar, 1, 1⟩ &&
      !(Kalender.weekdag (Datum.nr ⟨b.jaar, 1, 1⟩)).isWeekend) = true := by decide +kernel

/-- **Bevinding.** Letterlijk voegt art. 1 lid 4 (2020) niets toe: in de Nieuwjaarsnacht gold al
nergens een sluitingstijd, en in de Koningsnacht sluit ook het centrum om 03.00 uur. -/
@[verkeerdeVerwijzing in "1" lid 4, staat "1" lid 2, bedoeld "1" lid 3]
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

/-- In de Nieuwjaarsnacht van 2027 is het om 03.59 uur nog open en om 04.00 uur dicht, in heel de gemeente. -/
theorem art1_nieuwjaar2027 (l : Lezing) (g : Gebied) :
    art1_afwijking l g ⟨2027, 1, 1⟩ (klok 3 59) = some false ∧
    art1_afwijking l g ⟨2027, 1, 1⟩ (klok 4 0) = some true ∧
    art1_afwijking l g ⟨2027, 1, 1⟩ (klok 6 0) = some false := by
  cases l <;> cases g <;> decide

end Wetgeving.AfwijkendeSluitingstijdenNissewaard
