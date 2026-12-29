import Basis.Verwijzing
import Basis.Looptijd

/-!
# Regeling gebiedsinvesteringen hoogspanning op land 110/150 kV

Bron: BWBR0053674, toestand 22 december 2026. <https://wetten.overheid.nl/BWBR0053674/2026-12-22>

Een gemeente krijgt een vast bedrag voor de leefkwaliteit rond een nieuw hoogspanningsstation. Bedragen zijn hele euro's.

Keuzes:
* Een termijn van weken of jaren "na" een dag eindigt op de overeenkomstige dag; die dag telt nog mee.
* Het vaste bedrag wordt niet gedeeld: past het niet meer onder het plafond, dan krijgt de aanvraag niets. De regeling zegt dat niet.
-/

namespace Wetgeving.RegelingHoogspanning110150

open Wetgeving.Kalender

/-- Een project voor het 110/150 kV-net. -/
@[artikel "1", artikel "4"]
structure Project where
  /-- Art. 1 en 4 lid 1: de realisatie van een nieuw station; een uitbreiding telt niet. -/
  nieuwStation : Bool
  /-- Art. 1: de dag waarop het projectbesluit of een ander besluit onder de Omgevingswet is vastgesteld. -/
  besluit : Datum
  /-- Art. 4 lid 2 onder a: geheel op gronden met een industrie- of bedrijvenbestemming. -/
  geheelBedrijventerrein : Bool := false
  /-- Art. 4 lid 2 onder a: de bestemming moet worden aangepast. -/
  aanpassingBestemming : Bool := false
  /-- Art. 4 lid 2 onder b: gecombineerd met een nieuw of uitgebreid station van 220/380 kV waarvoor al een uitkering is of wordt toegekend. -/
  uitkering220380 : Bool := false
  deriving DecidableEq, Repr

vereist Omgevingswet art "5.44" voor Project omdat "projectbesluit (art. 1)"

/-- Art. 1: "netuitbreidingsproject (110/150 kV)": het besluit is genomen van 1 januari 2024 tot en met 31 december 2030. -/
@[artikel "1"]
def art1_netuitbreidingsproject (p : Project) : Bool :=
  p.nieuwStation && (Looptijd.mk ⟨2024, 1, 1⟩ (some ⟨2030, 12, 31⟩)).geldtOp p.besluit

/-- Art. 4: welk project in aanmerking komt. -/
@[artikel "4" 1, artikel "4" 2]
def art4_inAanmerking (p : Project) : Bool :=
  art1_netuitbreidingsproject p && !(p.geheelBedrijventerrein && !p.aanpassingBestemming) && !p.uitkering220380

/-- **Een bedrijventerrein sluit alleen uit als het bestemmingsplan kan blijven zoals het is.** Moet de bestemming worden aangepast, dan
krijgt de gemeente wel geld. -/
theorem art4_bedrijventerrein (p : Project) (h : p.geheelBedrijventerrein = true) :
    art4_inAanmerking p = true ↔ art1_netuitbreidingsproject p = true ∧ p.aanpassingBestemming = true ∧ p.uitkering220380 = false := by
  simp [art4_inAanmerking, h, and_assoc]

/-! ## Het geld (art. 5) -/

/-- Art. 5 lid 1: het plafond, "inclusief afdracht aan het BTW-compensatiefonds". -/
@[artikel "5" 1]
def art5_lid1_plafond : Nat := 40000000

/-- Art. 5 lid 3: het vaste bedrag per station inclusief BTW. -/
@[artikel "5" 3]
def art5_lid3_inclusief : Nat := 1000000

/-- Art. 5 lid 3: het vaste bedrag per station exclusief BTW. -/
@[artikel "5" 3]
def art5_lid3_exclusief : Nat := 900000

/-- **De twee bedragen verschillen geen 21%.** € 900.000 met het gewone tarief erbij is € 1.089.000 en geen € 1.000.000. -/
theorem art5_lid3_geenGewoonTarief : art5_lid3_exclusief * 121 / 100 = 1089000 ∧ art5_lid3_inclusief < art5_lid3_exclusief * 121 / 100 := by
  decide

/-- Art. 5 lid 2: verdeling op volgorde van ontvangst; elke aanvraag gaat over zoveel stations. De uitkomst zegt per aanvraag wat zij krijgt. -/
@[artikel "5" 2]
def art5_lid2_verdeel (over : Nat) : List Nat → List Nat
  | [] => []
  | n :: rest =>
    let b := n * art5_lid3_inclusief
    if b ≤ over then b :: art5_lid2_verdeel (over - b) rest else 0 :: art5_lid2_verdeel over rest

/-- Er gaat nooit meer uit dan er is. -/
theorem art5_lid2_binnenPlafond (over : Nat) (l : List Nat) : (art5_lid2_verdeel over l).sum ≤ over := by
  induction l generalizing over with
  | nil => simp [art5_lid2_verdeel]
  | cons n rest ih =>
    unfold art5_lid2_verdeel
    simp only
    split
    · have := ih (over - n * art5_lid3_inclusief); simp only [List.sum_cons]; omega
    · have := ih over; simp only [List.sum_cons]; omega

/-- Bijlage I: de stations met het jaar van besluitvorming, stand 11 november 2026. -/
def bijlageI : List (String × Nat) :=
  [("Merwedeweg 150", 2025), ("Amersfoort Noord 150", 2026), ("Sneek 2", 2026), ("Zwolle Berkummerbroekweg 110", 2026),
   ("Hollands Kroon 150", 2026), ("Haarlem Hofmanweg 150", 2026), ("Petroleumweg 150", 2026),
   ("Hazerswoude Rijndijk 150 (Leiden Oost)", 2026), ("Hoeksche Waard 150", 2026), ("Ooltgensplaat 150", 2026),
   ("Utrecht Noord 150", 2027), ("Apeldoorn Zuidoost 150", 2027), ("Emmen Bargerweg 110", 2027), ("Amstelveen Zuid 150", 2027),
   ("Amsterdam Sloterdijk 150", 2027), ("Ridderkerk", 2027), ("Arkel 2 150", 2027), ("Beuningen", 2028), ("Bemmel 150", 2028),
   ("Oirschot 150", 2028), ("Noord-Kennemerland 150", 2028), ("Wognum 150", 2028), ("Assendelft 150 (Busch en Dam)", 2028),
   ("A4 Zone West", 2028)]

/-- **Voor elk station op de lijst is er geld, en daarna nog voor zestien.** Het eenenveertigste station krijgt niets. -/
theorem art5_genoegVoorLijst :
    art5_lid2_verdeel art5_lid1_plafond (bijlageI.map fun _ => 1) = bijlageI.map (fun _ => art5_lid3_inclusief) ∧
      art5_lid1_plafond / art5_lid3_inclusief = bijlageI.length + 16 ∧
      (art5_lid2_verdeel art5_lid1_plafond (List.replicate 41 1)).getLast? = some 0 := by decide +kernel

/-! ## Aanvraag en termijnen (art. 6–11) -/

/-- Art. 6 lid 1: van 4 januari 2027, 9.00 uur, tot 31 maart 2031, 17.00 uur. `minuut`: minuten na middernacht. -/
@[artikel "6" 1]
def art6_lid1_open (d : Datum) (minuut : Nat) : Bool :=
  let a := Datum.nr ⟨2027, 1, 4⟩
  let z := Datum.nr ⟨2031, 3, 31⟩
  (decide (a < d.nr) || (d.nr == a && decide (klok 9 0 ≤ minuut))) && (decide (d.nr < z) || (d.nr == z && decide (minuut < klok 17 0)))

/-- Een aanvraag die binnenkomt terwijl het loket open is, komt uiterlijk op 31 maart 2031 binnen. -/
theorem art6_lid1_uiterlijk (d : Datum) (m : Nat) (h : art6_lid1_open d m = true) : d.nr ≤ Datum.nr ⟨2031, 3, 31⟩ := by
  simp only [art6_lid1_open, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact h.2.elim Nat.le_of_lt fun x => Nat.le_of_eq x.1

/-- Art. 6 lid 3 en 4: de laatste dag voor de beslissing: acht weken na ontvangst, eenmaal met ten hoogste acht weken te verlengen. -/
@[artikel "6" 3, artikel "6" 4]
def art6_uiterlijkBeslist (ontvangen : Dag) (verlengd : Bool) : Dag := ontvangen + weken 8 + if verlengd then weken 8 else 0

/-- Art. 16: de regeling vervalt met ingang van 1 augustus 2031 en blijft gelden voor uitkeringen die voor die datum zijn verleend. -/
@[artikel "16"]
def art16_vantoepassing (verleend dag : Dag) : Bool :=
  decide (dag < Datum.nr ⟨2031, 8, 1⟩) || decide (verleend < Datum.nr ⟨2031, 8, 1⟩)

/-- **Wie op tijd aanvraagt en tijdig antwoord krijgt, valt nooit buiten de regeling.** Ook op een aanvraag van de laatste dag is na een
verlenging uiterlijk 21 juli 2031 beslist, voordat de regeling vervalt. -/
theorem art16_naTijdigeAanvraag (d : Datum) (m : Nat) (v : Bool) (h : art6_lid1_open d m = true) (dag : Dag) :
    art16_vantoepassing (art6_uiterlijkBeslist d.nr v) dag = true := by
  have h1 := art6_lid1_uiterlijk d m h
  have h2 : Datum.nr ⟨2031, 8, 1⟩ = Datum.nr ⟨2031, 3, 31⟩ + 123 := by decide +kernel
  have h3 : art6_uiterlijkBeslist d.nr v < Datum.nr ⟨2031, 8, 1⟩ := by
    have h4 : art6_uiterlijkBeslist d.nr v ≤ d.nr + 112 := by cases v <;> simp [art6_uiterlijkBeslist, weken, Nat.add_assoc]
    rw [h2]
    exact Nat.lt_of_le_of_lt h4 (Nat.add_lt_add_of_le_of_lt h1 (by decide))
  simp [art16_vantoepassing, h3]

/-- Art. 7 lid 1: kosten tellen als zij zijn gemaakt van 4 januari 2027 tot en met 31 december 2036. -/
@[artikel "7" 1]
def art7_lid1_periode : Looptijd := ⟨⟨2027, 1, 4⟩, some ⟨2036, 12, 31⟩⟩

/-- Art. 7 lid 2: is de omzetbelasting te verrekenen of te compenseren, dan ziet de uitkering er niet op. -/
@[artikel "7" 2]
def art7_lid2_btwInUitkering (verrekenbaar compensabel : Bool) : Bool := !verrekenbaar && !compensabel

vereist WetOpHetBTWCompensatiefonds voor art7_lid2_btwInUitkering omdat "compensatie van omzetbelasting"

/-- Art. 5 lid 3 en 7 lid 2 en 3: het voorschot per station is het volle bedrag exclusief BTW, los van de vraag of de BTW later meetelt. -/
@[artikel "7" 3]
def art7_lid3_voorschot (stations : Nat) : Nat := stations * art5_lid3_exclusief

/-- Het bedrag dat de gemeente per station ten laste van de uitkering kan brengen. -/
@[artikel "5" 3, artikel "7" 2]
def bedragPerStation (verrekenbaar compensabel : Bool) : Nat :=
  if art7_lid2_btwInUitkering verrekenbaar compensabel then art5_lid3_inclusief else art5_lid3_exclusief

/-- **Alleen een gemeente die de BTW nergens terugkrijgt, houdt na het voorschot nog iets te goed**: een ton per station. -/
theorem art7_naVoorschot (v c : Bool) :
    bedragPerStation v c - art7_lid3_voorschot 1 = if v = false ∧ c = false then 100000 else 0 := by cases v <;> cases c <;> decide

/-- Art. 9: bestedingsplan en notulen van de raadsvergadering uiterlijk twee jaar na de verlening. -/
@[artikel "9"]
def art9_uiterlijk (verleend : Dag) : Dag := jarenLater verleend 2

/-- Art. 11 lid 1: de activiteiten zijn uiterlijk vijf jaar na de verlening uitgevoerd. -/
@[artikel "11" 1]
def art11_lid1_uiterlijk (verleend : Dag) : Dag := jarenLater verleend 5

/-- **De termijnen sluiten op elkaar aan.** Is de laatst mogelijke aanvraag zo laat mogelijk toegewezen, dan moet het werk op 21 juli 2036
klaar zijn. Tot en met die dag zijn de kosten nog subsidiabel. Een verlenging volgens art. 11 lid 2 van meer dan ruim vijf maanden gaat daar
overheen: dan loopt het werk door, maar tellen de kosten niet meer. -/
theorem art11_binnenKostenperiode :
    let verleend := art6_uiterlijkBeslist (Datum.nr ⟨2031, 3, 31⟩) true
    datumVan verleend = ⟨2031, 7, 21⟩ ∧ datumVan (art9_uiterlijk verleend) = ⟨2033, 7, 21⟩ ∧
      datumVan (art11_lid1_uiterlijk verleend) = ⟨2036, 7, 21⟩ ∧
      art7_lid1_periode.geldtOp (datumVan (art11_lid1_uiterlijk verleend)) = true ∧
      art7_lid1_periode.geldtOp (datumVan (maandenLater (art11_lid1_uiterlijk verleend) 6)) = false := by decide +kernel

/-! ## Verantwoording en vaststelling (art. 14 en 15) -/

/-- Wat uit de verantwoording blijkt. -/
@[artikel "14", artikel "15"]
structure Verantwoording where
  uitkering : Nat
  /-- Rechtmatig besteed aan het doel. -/
  rechtmatigBesteed : Nat
  allesUitgevoerd : Bool
  verplichtingenNagekomen : Bool
  /-- Art. 14 lid 3: het projectbesluit is vernietigd nadat de uitkering is ontvangen. -/
  besluitVernietigd : Bool := false
  deriving DecidableEq, Repr

vereist FinancieleVerhoudingswet art "17a" voor Verantwoording omdat "wijze van verantwoorden (art. 14 lid 1 en 15)"

/-- Art. 14 lid 2: wat de minister kan terugvorderen: het niet of onrechtmatig bestede deel. -/
@[artikel "14" 2]
def art14_lid2_terugvordering (v : Verantwoording) : Nat := v.uitkering - v.rechtmatigBesteed

/-- Art. 14 lid 3 en 15: vaststelling overeenkomstig de verlening, tenzij de activiteiten niet geheel zijn uitgevoerd of een verplichting
niet is nagekomen. Na vernietiging van het projectbesluit geldt onderdeel a. -/
@[artikel "14" 3, artikel "15"]
def art15_overeenkomstigVerlening (v : Verantwoording) : Bool :=
  v.allesUitgevoerd && v.verplichtingenNagekomen && !v.besluitVernietigd

/-- **Is het projectbesluit vernietigd, dan helpt het niet dat alles is uitgevoerd.** Terugvorderen kan ook dan alleen wat niet goed is
besteed. -/
theorem art14_lid3_vernietigd (v : Verantwoording) (h : v.besluitVernietigd = true) (hb : v.rechtmatigBesteed = v.uitkering) :
    art15_overeenkomstigVerlening v = false ∧ art14_lid2_terugvordering v = 0 := by
  simp [art15_overeenkomstigVerlening, art14_lid2_terugvordering, h, hb]

/-- Art. 15: uiterlijk op 31 december van het jaar waarin de verantwoordingsinformatie is ontvangen. -/
@[artikel "15"]
def art15_uiterlijk (ontvangen : Datum) : Datum := ⟨ontvangen.jaar, 12, 31⟩

/-- Art. 14 lid 2: mededeling van de terugvordering binnen een jaar na ontvangst van de informatie. -/
@[artikel "14" 2]
def art14_lid2_mededelingUiterlijk (ontvangen : Datum) : Dag := jarenLater ontvangen.nr 1

/-- De mededeling van een terugvordering mag later komen dan de vaststelling: bij informatie van 15 juli 2034 ruim een half jaar. -/
theorem art14_mededelingNaVaststelling :
    (art15_uiterlijk ⟨2034, 7, 15⟩).nr < art14_lid2_mededelingUiterlijk ⟨2034, 7, 15⟩ := by decide +kernel

end Wetgeving.RegelingHoogspanning110150
