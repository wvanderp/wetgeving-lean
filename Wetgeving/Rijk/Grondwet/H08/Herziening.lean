import Wetgeving.Rijk.Grondwet.H03.Samenstelling

/-!
# Grondwet, hoofdstuk 8 (art. 137–142): herziening van de Grondwet

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

Een grondwetswijziging loopt in twee rondes ("lezingen"). In de eerste verklaart een gewone wet dat de verandering in overweging
wordt genomen. Dan volgt een verkiezing van de Tweede Kamer. In de tweede lezing is in elke kamer twee derden nodig.
`Herziening.geslaagd` rekent dat na op dagnummers.
-/

namespace Wetgeving.Grondwet

/-! ## Art. 137: twee lezingen -/

/-- Een stemming met haar dag. -/
@[artikel "137"]
structure Stemdag where
  dag : Dag
  stemming : Stemming
  deriving DecidableEq, Repr

/-- De eerste Tweede Kamer die is gekozen na de bekendmaking van de verklaringswet. `verkiezingen` zijn de verkiezingsdagen, in
volgorde. Art. 137 lid 3 draagt de tweede lezing op aan "de Tweede Kamer die wordt gekozen na de bekendmaking"; "deze Tweede Kamer"
moet beslissen. Het resultaat is (haar verkiezingsdag, de volgende verkiezingsdag). -/
@[artikel "137" 3]
def art137_lid3_kamer (bekendmaking : Dag) : List Dag → Option (Dag × Option Dag)
  | [] => none
  | v :: rest => if bekendmaking < v then some (v, rest.head?) else art137_lid3_kamer bekendmaking rest

/-- De gegevens van een grondwetsherziening. -/
@[artikel "137", artikel "139"]
structure Herziening where
  eersteLezingTweedeKamer : Stemdag
  eersteLezingEersteKamer : Stemdag
  /-- Bekendmaking van de wet van lid 1. -/
  bekendmakingWet : Dag
  /-- Verkiezingen van de Tweede Kamer, in volgorde. -/
  verkiezingen : List Dag
  tweedeLezingTweedeKamer : Option Stemdag
  tweedeLezingEersteKamer : Option Stemdag
  bekrachtigd : Bool
  deriving DecidableEq, Repr

/-- Art. 137 lid 1: de eerste lezing. De verklaringswet is een gewone wet: gewone meerderheid in beide kamers. -/
@[artikel "137" 1]
def Herziening.eersteLezing (h : Herziening) : Bool :=
  art67_lid2_aangenomen h.eersteLezingTweedeKamer.stemming && art67_lid2_aangenomen h.eersteLezingEersteKamer.stemming &&
    decide (h.eersteLezingTweedeKamer.dag ≤ h.eersteLezingEersteKamer.dag) &&
    decide (h.eersteLezingEersteKamer.dag ≤ h.bekendmakingWet)

/-- Art. 137 lid 3: de tweede lezing in de Tweede Kamer. De eerste Tweede Kamer die na de bekendmaking is gekozen, neemt het voorstel
aan met twee derden, vóór de volgende Tweede Kamer wordt gekozen. Interpretatiekeuze: de zittingstijd is hier begrensd door de
verkiezingsdagen; precies gerekend gaat het om de dagen van samenkomst (art. 64 lid 3). -/
@[artikel "137" 3]
def Herziening.tweedeLezingTK (h : Herziening) : Bool :=
  match art137_lid3_kamer h.bekendmakingWet h.verkiezingen, h.tweedeLezingTweedeKamer with
  | some (gekozen, volgende), some s =>
    decide (gekozen < s.dag) && volgende.all (fun v => decide (s.dag < v)) && tweederde s.stemming
  | _, _ => false

/-- Art. 137 lid 3: daarna de Eerste Kamer, ook met twee derden. Voor haar noemt het lid geen termijn. -/
@[artikel "137" 3]
def Herziening.tweedeLezingEK (h : Herziening) : Bool :=
  match h.tweedeLezingTweedeKamer, h.tweedeLezingEersteKamer with
  | some t, some e => decide (t.dag ≤ e.dag) && tweederde e.stemming
  | _, _ => false

/-- Art. 137 en 139: de herziening is geslaagd en kan na bekendmaking in werking treden. -/
@[artikel "137", artikel "139"]
def Herziening.geslaagd (h : Herziening) : Bool :=
  h.eersteLezing && h.tweedeLezingTK && h.tweedeLezingEK && h.bekrachtigd

/-- Geen herziening zonder verkiezing: de kiezer komt altijd tussen de twee lezingen. -/
theorem art137_verkiezingErtussen (h : Herziening) (hg : h.geslaagd = true) :
    ∃ v ∈ h.verkiezingen, h.bekendmakingWet < v ∧ ∀ s, h.tweedeLezingTweedeKamer = some s → v < s.dag := by
  have kamer : ∀ (b : Dag) (vs : List Dag) (v : Dag) (n : Option Dag),
      art137_lid3_kamer b vs = some (v, n) → v ∈ vs ∧ b < v := by
    intro b vs v n
    induction vs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hx
      unfold art137_lid3_kamer at hx
      split at hx
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, _⟩ := hx
        exact ⟨by simp, hb⟩
      · have := ih hx
        exact ⟨by simp [this.1], this.2⟩
  simp only [Herziening.geslaagd, Bool.and_eq_true] at hg
  have ht := hg.1.1.2
  unfold Herziening.tweedeLezingTK at ht
  split at ht
  · rename_i gekozen volgende s hk hs
    simp only [Bool.and_eq_true] at ht
    obtain ⟨hm, hb⟩ := kamer _ _ _ _ hk
    refine ⟨gekozen, hm, hb, fun s' hs' => ?_⟩
    rw [hs] at hs'
    cases hs'
    exact of_decide_eq_true ht.1.1
  · cases ht

/-- Laat de Tweede Kamer die na de eerste lezing is gekozen het voorstel liggen, dan "vervalt dit van rechtswege": een latere Tweede
Kamer kan het niet meer aannemen. `v` is de verkiezing van de bevoegde kamer, `w` de volgende. -/
@[artikel "137" 3]
theorem art137_lid3_vervalt (h : Herziening) (v w : Dag) (rest : List Dag) (s : Stemdag)
    (hv : h.verkiezingen = v :: w :: rest) (hb : h.bekendmakingWet < v) (hs : h.tweedeLezingTweedeKamer = some s)
    (hl : w ≤ s.dag) : h.geslaagd = false := by
  have : h.tweedeLezingTK = false := by
    simp [Herziening.tweedeLezingTK, hv, hs, art137_lid3_kamer, hb, Nat.not_lt.2 hl]
  simp [Herziening.geslaagd, this]

/-- Eén derde plus een van de uitgebrachte stemmen in een van beide kamers houdt de herziening tegen, bij een volle Eerste Kamer dus
26 van de 225 Kamerleden. -/
theorem art137_minderheidBlokkeert (h : Herziening) (e : Stemdag) (he : h.tweedeLezingEersteKamer = some e)
    (hs : e.stemming = ⟨75, 75, 49, 26⟩) : h.geslaagd = false := by
  have hn : tweederde ⟨75, 75, 49, 26⟩ = false := by decide
  have : h.tweedeLezingEK = false := by
    unfold Herziening.tweedeLezingEK
    split
    · rename_i t e' _ he'
      rw [he] at he'; cases he'
      simp [hs, hn]
    · rfl
  simp [Herziening.geslaagd, this]

/-- Een voorbeeld met dagnummers. De verklaringswet verschijnt op dag 100, de verkiezingen zijn op dag 200 en 1600. -/
def voorbeeldherziening : Herziening where
  eersteLezingTweedeKamer := ⟨50, ⟨150, 150, 76, 74⟩⟩
  eersteLezingEersteKamer := ⟨90, ⟨75, 75, 38, 37⟩⟩
  bekendmakingWet := 100
  verkiezingen := [200, 1600]
  tweedeLezingTweedeKamer := some ⟨700, ⟨150, 150, 100, 50⟩⟩
  tweedeLezingEersteKamer := some ⟨2000, ⟨75, 75, 50, 25⟩⟩
  bekrachtigd := true

/-- De krapste uitslag volstaat: 76 en 38 stemmen in de eerste lezing, 100 en 50 in de tweede. De Eerste Kamer beslist hier pas na de
volgende verkiezing van de Tweede Kamer; art. 137 verbiedt dat niet (zie `BEVINDINGEN.md`). -/
theorem voorbeeld_geslaagd : voorbeeldherziening.geslaagd = true := by decide

/-- Eén stem minder in de tweede lezing van de Tweede Kamer, en het voorstel is verworpen. -/
example : { voorbeeldherziening with tweedeLezingTweedeKamer := some ⟨700, ⟨150, 150, 99, 51⟩⟩ }.geslaagd = false := by decide

/-- Een ontbinding is niet nodig: ook een gewone verkiezing na de bekendmaking telt. Een verkiezing vóór of op de dag van de
bekendmaking telt niet. -/
example : art137_lid3_kamer 100 [100, 200] = some (200, none) := by decide

/-- Wat wordt gesplitst. -/
@[artikel "137" 2, artikel "137" 4]
inductive Splitsing where
  /-- Lid 2: het voorstel voor de verklaringswet, in de eerste lezing. -/
  | eersteLezing
  /-- Lid 4: het voorstel tot verandering, in de tweede lezing. -/
  | tweedeLezing
  deriving DecidableEq, Repr

/-- Art. 137 lid 2 en 4: alleen de Tweede Kamer kan een voorstel splitsen. In de tweede lezing heeft zij daarvoor twee derden nodig,
anders zou een gewone meerderheid de strengere eis van lid 3 kunnen omzeilen. -/
@[artikel "137" 2, artikel "137" 4]
def art137_splitsing (s : Splitsing) (tweedeKamer : Stemming) : Bool :=
  match s with
  | .eersteLezing => art67_lid2_aangenomen tweedeKamer
  | .tweedeLezing => tweederde tweedeKamer

/-! ## Art. 138–142: aanpassing, inwerkingtreding en bekendmaking -/

/-- Wat bij gewone wet nog kan worden aangepast vóór de bekrachtiging. -/
@[artikel "138" 1]
inductive Aanpassing where
  /-- Onder a: aangenomen voorstellen en ongewijzigde bepalingen "voor zoveel nodig" aan elkaar aanpassen. -/
  | onderling
  /-- Onder b: indeling, plaats en opschriften. -/
  | indeling
  deriving DecidableEq, Repr

/-- Art. 138: zo'n aanpassing kan alleen voordat de Koning de voorstellen bekrachtigt. Voor onderdeel a is in elke kamer twee derden
nodig (lid 2), voor onderdeel b een gewone meerderheid. Een nieuwe verkiezing is niet nodig. -/
@[artikel "138" 1, artikel "138" 2]
def art138_toegestaan (a : Aanpassing) (alBekrachtigd : Bool) (tweedeKamer eersteKamer : Stemming) : Bool :=
  !alBekrachtigd &&
    match a with
    | .onderling => tweederde tweedeKamer && tweederde eersteKamer
    | .indeling => art67_lid2_aangenomen tweedeKamer && art67_lid2_aangenomen eersteKamer

/-- Art. 139: de veranderingen "treden terstond in werking, nadat zij zijn bekendgemaakt". Anders dan bij een gewone wet (art. 88)
kan geen latere dag worden gekozen. Interpretatiekeuze: "terstond" is hier de dag van bekendmaking zelf; het
Basiswettenbestand vermeldt zo de wijzigingen van 30 augustus 2022 (Stb. 2022, 331–335). -/
@[artikel "139"]
def art139_inwerking (h : Herziening) (bekendmaking : Dag) : Option Dag := if h.geslaagd then some bekendmaking else none

/-- Art. 140: bestaande wetten, regelingen en besluiten "die in strijd zijn met een verandering in de Grondwet, blijven gehandhaafd,
totdat daarvoor overeenkomstig de Grondwet een voorziening is getroffen". Geldt het voorschrift nog? -/
@[artikel "140"]
def art140_geldtNog (bestondBijVerandering strijdig voorzieningGetroffen : Bool) : Bool :=
  !strijdig || (bestondBijVerandering && !voorzieningGetroffen)

/-- Een oude regeling blijft gelden, ook al is zij strijdig; een nieuwe strijdige regeling geniet die bescherming niet. Een termijn
om de oude te vervangen noemt art. 140 niet. -/
theorem art140_oudEnNieuw : art140_geldtNog true true false = true ∧ art140_geldtNog false true false = false := by decide

/-- Art. 141: de tekst van de herziene Grondwet wordt bij koninklijk besluit bekendgemaakt. Dat besluit mag vernummeren en verwijzingen
aanpassen, meer niet. -/
@[artikel "141"]
def art141_toegestaan (bijKoninklijkBesluit wijzigtAlleenNummersEnVerwijzingen : Bool) : Bool :=
  bijKoninklijkBesluit && wijzigtAlleenNummersEnVerwijzingen

/-- Hoe een verandering van de Grondwet tot stand komt. -/
@[artikel "137", artikel "142"]
inductive Herzieningsweg where
  /-- Twee lezingen (art. 137). -/
  | gewoon (h : Herziening)
  /-- In overeenstemming brengen met het Statuut (art. 142): één gewone wet. -/
  | statuut (nodigVoorStatuut : Bool) (tweedeKamer eersteKamer : Stemming)
  deriving DecidableEq, Repr

/-- Art. 142: "De Grondwet kan bij de wet met het Statuut voor het Koninkrijk der Nederlanden in overeenstemming worden gebracht." -/
@[artikel "142"]
def Herzieningsweg.geslaagd : Herzieningsweg → Bool
  | .gewoon h => h.geslaagd
  | .statuut nodig t e => nodig && art67_lid2_aangenomen t && art67_lid2_aangenomen e

vereist StatuutKoninkrijk art "5" voor Herzieningsweg.geslaagd omdat "de Grondwet neemt de bepalingen van het Statuut in acht"
vereist StatuutKoninkrijk art "55" voor Herzieningsweg.geslaagd omdat "hoe het Statuut zelf wordt gewijzigd"

/-- Langs die weg volstaat een gewone meerderheid, zonder verkiezing. De uitslag 76–74 en 38–37 die in de tweede lezing van art. 137
tekortschiet, is hier genoeg. -/
theorem art142_lichtereWeg :
    (Herzieningsweg.statuut true ⟨150, 150, 76, 74⟩ ⟨75, 75, 38, 37⟩).geslaagd = true ∧
      tweederde ⟨150, 150, 76, 74⟩ = false ∧ tweederde ⟨75, 75, 38, 37⟩ = false := by decide

/-- Art. 142, tweede zin: art. 139, 140 en 141 zijn van overeenkomstige toepassing; art. 137 en 138 dus niet. -/
@[artikel "142"]
def art142_vanToepassing (artikel : Nat) : Bool := artikel == 139 || artikel == 140 || artikel == 141

end Wetgeving.Grondwet
