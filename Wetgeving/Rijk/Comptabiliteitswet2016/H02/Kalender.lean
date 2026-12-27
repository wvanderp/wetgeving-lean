import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Stelsel
import Wetgeving.Rijk.Grondwet.H03.Werkwijze

/-!
# Comptabiliteitswet 2016: de jaarkalender van begroting en verantwoording (art. 2.22–2.28, 2.37–2.39, 7.15 en 7.33)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>

Van Prinsjesdag tot Verantwoordingsdag: wie stuurt wat, wanneer en naar wie?
-/

namespace Wetgeving.Comptabiliteitswet2016

open Wetgeving.Kalender

/-- Wie een stuk stuurt of krijgt. -/
@[artikel "2.23" 1, artikel "2.37" 1, artikel "7.15" 1]
inductive Partij where
  /-- "Wij": de regering, bij koninklijke boodschap. -/
  | koning
  | ministerVanFinancien
  /-- Elke minister voor zijn eigen beleid. -/
  | elkeMinister
  | tweedeKamer | eersteKamer | rekenkamer
  deriving DecidableEq, Repr

/-- De stukken van de begrotingscyclus met een vaste dag. -/
@[artikel "2.23" 1, artikel "2.23" 3, artikel "2.26" 1, artikel "2.26" 3, artikel "2.28", artikel "2.37" 1, artikel "2.37" 2, artikel "2.38" 1, artikel "2.38" 2, artikel "2.39" 1, artikel "7.15" 1]
inductive Cyclusstuk where
  /-- Art. 2.23 lid 1 en 3. -/
  | begrotingswetten | miljoenennota
  /-- Art. 2.26 lid 1 en 3: rond 1 juni. -/
  | eersteWijziging | voorjaarsnota
  /-- Art. 2.26 lid 1 en 3: rond 1 december. -/
  | tweedeWijziging | najaarsnota
  /-- Art. 2.28: wat na 1 december nog verandert. -/
  | decemberoverzicht
  /-- Art. 2.37 lid 1 en 2.38 lid 1: voor onderzoek. -/
  | jaarverslagenVoorOnderzoek | financieelJaarverslagVoorOnderzoek
  /-- Art. 2.37 lid 2, 2.38 lid 2 en 2.39 lid 1: op Verantwoordingsdag. -/
  | jaarverslagen | financieelJaarverslag | slotwetten
  /-- Art. 7.15 lid 1. -/
  | rapportRekenkamer
  deriving DecidableEq, Repr

/-- Wie het stuk stuurt. -/
@[artikel "2.23" 1, artikel "2.23" 3, artikel "2.26" 1, artikel "2.26" 3, artikel "2.28", artikel "2.37" 1, artikel "2.37" 2, artikel "2.38" 1, artikel "2.38" 2, artikel "2.39" 1, artikel "7.15" 1]
def Cyclusstuk.afzender : Cyclusstuk → Partij
  | .begrotingswetten | .eersteWijziging | .tweedeWijziging | .slotwetten => .koning
  | .decemberoverzicht => .elkeMinister
  | .rapportRekenkamer => .rekenkamer
  | _ => .ministerVanFinancien

/-- Art. 2.23 lid 2, 2.26 lid 2 en 2.39 lid 2: kan de Koning de minister van Financiën machtigen om het in te dienen? -/
@[artikel "2.23" 2, artikel "2.26" 2, artikel "2.39" 2]
def Cyclusstuk.machtigingMogelijk (s : Cyclusstuk) : Bool := s.afzender == .koning

/-- Aan wie het stuk gaat. De jaarverslagen van de ministers gaan alleen naar de Tweede Kamer, het Financieel jaarverslag naar beide Kamers. -/
@[artikel "2.23" 1, artikel "2.23" 3, artikel "2.26" 1, artikel "2.26" 3, artikel "2.28", artikel "2.37" 1, artikel "2.37" 2, artikel "2.38" 1, artikel "2.38" 2, artikel "2.39" 1, artikel "7.15" 1]
def Cyclusstuk.naar : Cyclusstuk → List Partij
  | .begrotingswetten | .eersteWijziging | .tweedeWijziging | .slotwetten | .jaarverslagen => [.tweedeKamer]
  | .miljoenennota | .voorjaarsnota | .najaarsnota | .decemberoverzicht | .financieelJaarverslag => [.tweedeKamer, .eersteKamer]
  | .jaarverslagenVoorOnderzoek | .financieelJaarverslagVoorOnderzoek => [.rekenkamer]
  | .rapportRekenkamer => [.tweedeKamer, .eersteKamer, .koning]

/-- De derde woensdag van mei: Verantwoordingsdag. -/
@[artikel "2.37" 2, artikel "2.38" 2, artikel "2.39" 1]
def derdeWoensdagMei (jaar : Nat) : Dag :=
  let e := Datum.nr ⟨jaar, 5, 1⟩
  e + (9 - e % 7) % 7 + 14

/-- Art. 2.37 lid 2, 2.38 lid 2 en 2.39 lid 1: de laatste dag. Valt de derde woensdag in het reces of op een feestdag (`verhinderd`), dan uiterlijk 1 juni, na overleg met de Kamervoorzitter en de president van de Rekenkamer. -/
@[artikel "2.37" 2, artikel "2.38" 2, artikel "2.39" 1]
def verantwoordingsdag (jaar : Nat) (verhinderd : Bool) : Dag := if verhinderd then Datum.nr ⟨jaar, 6, 1⟩ else derdeWoensdagMei jaar

/-- De uiterste dag van elk stuk over begrotingsjaar `jaar`. `reces` is de eerste dag van het kerstreces van de Tweede Kamer (art. 2.28). -/
@[artikel "2.23" 1, artikel "2.23" 3, artikel "2.26" 1, artikel "2.26" 3, artikel "2.28", artikel "2.37" 1, artikel "2.37" 2, artikel "2.38" 1, artikel "2.38" 2, artikel "2.39" 1, artikel "7.15" 1]
def Cyclusstuk.uiterlijk (jaar : Nat) (reces : Dag) (meiVerhinderd : Bool) : Cyclusstuk → Dag
  | .begrotingswetten | .miljoenennota => Grondwet.art65_derdeDinsdag (jaar - 1)
  | .eersteWijziging | .voorjaarsnota => Datum.nr ⟨jaar, 6, 1⟩
  | .tweedeWijziging | .najaarsnota => Datum.nr ⟨jaar, 12, 1⟩
  | .decemberoverzicht => min (Datum.nr ⟨jaar, 12, 31⟩) (reces - 3)
  | .jaarverslagenVoorOnderzoek => Datum.nr ⟨jaar + 1, 3, 31⟩
  | .financieelJaarverslagVoorOnderzoek => Datum.nr ⟨jaar + 1, 4, 21⟩
  | .jaarverslagen | .financieelJaarverslag | .slotwetten => verantwoordingsdag (jaar + 1) meiVerhinderd
  | .rapportRekenkamer => Datum.nr ⟨jaar + 1, 6, 1⟩

/-- Verantwoordingsdag is echt een woensdag, en valt altijd op 15 tot en met 21 mei. -/
theorem derdeWoensdagMei_klopt (jaar : Nat) : weekdag (derdeWoensdagMei jaar) = .woensdag ∧ Datum.nr ⟨jaar, 5, 15⟩ ≤ derdeWoensdagMei jaar ∧ derdeWoensdagMei jaar ≤ Datum.nr ⟨jaar, 5, 21⟩ := by
  have h15 : Datum.nr ⟨jaar, 5, 15⟩ = Datum.nr ⟨jaar, 5, 1⟩ + 14 := by simp [Datum.nr]
  have h21 : Datum.nr ⟨jaar, 5, 21⟩ = Datum.nr ⟨jaar, 5, 1⟩ + 20 := by simp [Datum.nr]
  rw [h15, h21]
  unfold derdeWoensdagMei
  generalize Datum.nr ⟨jaar, 5, 1⟩ = e
  revert e
  intro (e : Nat)
  change weekdag (e + (9 - e % 7) % 7 + 14) = _ ∧ (e + 14 : Nat) ≤ e + (9 - e % 7) % 7 + 14 ∧ (e + (9 - e % 7) % 7 + 14 : Nat) ≤ e + 20
  refine ⟨?_, by omega, by omega⟩
  have h : (e + (9 - e % 7) % 7 + 14) % 7 = 2 := by omega
  simp [weekdag, h]

/-- **De uitzondering voor een feestdag is een dode letter.** Van 2018 tot en met 2100 valt de derde woensdag van mei nooit op een feestdag: Bevrijdingsdag en Koningsdag zijn eerder, Hemelvaart is een donderdag en tweede pinksterdag een maandag. Alleen het reces kan de dag verschuiven. -/
theorem verantwoordingsdag_nooitFeestdag : (List.range 83).all (fun n => !(AlgemeneTermijnenwet.art3_lid1_feestdagen (AlgemeneTermijnenwet.feestdagenVan (2018 + n))).contains (derdeWoensdagMei (2018 + n))) = true := by decide +kernel

/-- **De Rekenkamer mag klaar zijn nadat de Kamer haar oordeel al had moeten krijgen.** De minister biedt "de door de Algemene Rekenkamer onderzochte jaarverslagen" uiterlijk 21 mei aan, maar de Rekenkamer heeft voor haar rapport tot 1 juni. Zij heeft vanaf 31 maart, of voor het Financieel jaarverslag vanaf 21 april. -/
theorem rekenkamer_naVerantwoordingsdag (jaar : Nat) (r : Dag) : Cyclusstuk.jaarverslagen.uiterlijk jaar r false + 11 ≤ Cyclusstuk.rapportRekenkamer.uiterlijk jaar r false ∧ Cyclusstuk.jaarverslagen.uiterlijk jaar r true = Cyclusstuk.rapportRekenkamer.uiterlijk jaar r true ∧
    Cyclusstuk.financieelJaarverslagVoorOnderzoek.uiterlijk jaar r false = Cyclusstuk.jaarverslagenVoorOnderzoek.uiterlijk jaar r false + 21 := by
  have h := (derdeWoensdagMei_klopt (jaar + 1)).2.2
  have e : Datum.nr ⟨jaar + 1, 6, 1⟩ = Datum.nr ⟨jaar + 1, 5, 21⟩ + 11 := by
    change (beginJaar (jaar + 1) + dagenVoorMaand (jaar + 1) 6 + (1 - 1) : Nat) = beginJaar (jaar + 1) + dagenVoorMaand (jaar + 1) 5 + (21 - 1) + 11
    simp only [dagenVoorMaand]; split <;> omega
  refine ⟨?_, rfl, ?_⟩
  · show derdeWoensdagMei (jaar + 1) + 11 ≤ Datum.nr ⟨jaar + 1, 6, 1⟩
    rw [e]; exact Nat.add_le_add_right h 11
  · change (beginJaar (jaar + 1) + dagenVoorMaand (jaar + 1) 4 + (21 - 1) : Nat) = beginJaar (jaar + 1) + dagenVoorMaand (jaar + 1) 3 + (31 - 1) + 21
    simp only [dagenVoorMaand]; split <;> omega

/-- De cyclus voor begrotingsjaar 2027, met een kerstreces vanaf 18 december 2027: van 15 september 2026 tot 1 juni 2028. -/
theorem cyclus2027 : [Cyclusstuk.begrotingswetten, .eersteWijziging, .tweedeWijziging, .decemberoverzicht, .jaarverslagenVoorOnderzoek, .financieelJaarverslagVoorOnderzoek, .jaarverslagen, .rapportRekenkamer].map (fun s => datumVan (s.uiterlijk 2027 (Datum.nr ⟨2027, 12, 18⟩) false)) =
    [⟨2026, 9, 15⟩, ⟨2027, 6, 1⟩, ⟨2027, 12, 1⟩, ⟨2027, 12, 15⟩, ⟨2028, 3, 31⟩, ⟨2028, 4, 21⟩, ⟨2028, 5, 17⟩, ⟨2028, 6, 1⟩] := by decide +kernel

/-- Art. 2.28: het overzicht komt "in december", ook als het reces pas in januari begint. -/
theorem decemberoverzicht_inDecember : Cyclusstuk.decemberoverzicht.uiterlijk 2027 (Datum.nr ⟨2028, 1, 10⟩) false = Datum.nr ⟨2027, 12, 31⟩ ∧ Cyclusstuk.decemberoverzicht.uiterlijk 2027 (Datum.nr ⟨2027, 12, 25⟩) false = Datum.nr ⟨2027, 12, 22⟩ := by decide +kernel

/-- **Alleen voorstellen van wet komen van de Koning, en juist die gaan eerst alleen naar de Tweede Kamer.** De Eerste Kamer krijgt nota's en overzichten tegelijk, maar geen jaarverslagen van de ministers: die ziet zij pas als de Tweede Kamer decharge heeft verleend (art. 2.40 lid 3). -/
theorem stukken_routes (s : Cyclusstuk) : (s.machtigingMogelijk = true → s.naar = [.tweedeKamer]) ∧ (s.naar = [.tweedeKamer] → s.machtigingMogelijk = true ∨ s = .jaarverslagen) ∧ (s.naar = [.rekenkamer] → s.afzender = .ministerVanFinancien) ∧ Cyclusstuk.rapportRekenkamer.afzender = .rekenkamer ∧ Cyclusstuk.decemberoverzicht.afzender = .elkeMinister ∧
    Cyclusstuk.rapportRekenkamer.naar = [.tweedeKamer, .eersteKamer, .koning] ∧ Cyclusstuk.miljoenennota.naar = [.tweedeKamer, .eersteKamer] := by cases s <;> decide

/-- Art. 7.33: het eigen verslag van de Rekenkamer over een jaar: uiterlijk 1 april daarna. -/
@[artikel "7.33"]
def art7_33_uiterlijk (jaar : Nat) : Dag := Datum.nr ⟨jaar + 1, 4, 1⟩

/-- De Rekenkamer verantwoordt zich een dag nadat de ministers hun jaarverslagen moesten inleveren. -/
theorem art7_33_naJaarverslagen (jaar : Nat) (r : Dag) (m : Bool) : art7_33_uiterlijk jaar = Cyclusstuk.jaarverslagenVoorOnderzoek.uiterlijk jaar r m + 1 := by
  change (beginJaar (jaar + 1) + dagenVoorMaand (jaar + 1) 4 + (1 - 1) : Nat) = beginJaar (jaar + 1) + dagenVoorMaand (jaar + 1) 3 + (31 - 1) + 1
  simp only [dagenVoorMaand]; split <;> omega

/-! ## Wat in de nota's staat (art. 2.22, 2.23 lid 4 en 2.26 lid 4 en 5) -/

/-- De drie nota's. -/
@[artikel "2.23" 4, artikel "2.26" 4, artikel "2.26" 5]
inductive Nota where
  | miljoenennota | voorjaarsnota | najaarsnota
  deriving DecidableEq, Repr

/-- Over welke jaren het overzicht van uitgaven en ontvangsten gaat. -/
@[artikel "2.23" 4, artikel "2.26" 4, artikel "2.26" 5]
def Nota.overzichtJaren (jaar : Nat) : Nota → List Nat
  | .miljoenennota | .voorjaarsnota => [jaar, jaar + 1, jaar + 2, jaar + 3, jaar + 4]
  | .najaarsnota => [jaar]

/-- Art. 2.23 lid 4 onder a: voor hoeveel jaren het budgettaire totaalbeeld wordt gegeven; de andere nota's wijzigen datzelfde beeld. -/
@[artikel "2.23" 4, artikel "2.26" 4, artikel "2.26" 5]
def totaalbeeldJaren (jaar : Nat) (_ : Nota) : List Nat := [jaar, jaar + 1, jaar + 2, jaar + 3, jaar + 4]

/-- **De Najaarsnota kijkt per begroting niet verder dan het lopende jaar.** Het totaalbeeld loopt wel vijf jaar door. -/
theorem nota_vijfJaar (jaar : Nat) (n : Nota) : (n.overzichtJaren jaar = (if n = .najaarsnota then [jaar] else totaalbeeldJaren jaar n)) ∧ totaalbeeldJaren jaar n = [jaar, jaar + 1, jaar + 2, jaar + 3, jaar + 4] ∧ (∀ j ∈ n.overzichtJaren jaar, j ∈ totaalbeeldJaren jaar n) := by
  cases n <;> simp [Nota.overzichtJaren, totaalbeeldJaren]

/-- Art. 2.22: Europese programma's gaan elk jaar naar de Kamers, van de minister van Financiën samen met de minister die het mede aangaat. -/
@[artikel "2.22"]
def europeesProgrammaAangeboden (doorFinancien doorMedebetrokkene naarBeideKamers : Bool) : Bool := doorFinancien && doorMedebetrokkene && naarBeideKamers

/-- Financiën kan het niet alleen aanbieden, en niet alleen aan de Tweede Kamer. -/
theorem europeesProgramma_samen (a b c : Bool) : europeesProgrammaAangeboden a b c = true ↔ a = true ∧ b = true ∧ c = true := by cases a <;> cases b <;> cases c <;> decide

/-! ## Uitvoeren zonder vastgestelde begroting (art. 2.24, 2.25 en 2.27) -/

/-- Art. 2.24: de dag waarop de begrotingswet volgens haar eigen tekst in werking treedt. -/
@[artikel "2.24"]
def begrotingswetVanaf (jaar : Nat) : Datum := ⟨jaar, 1, 1⟩

/-- De inwerkingtreding valt in het begrotingsjaar zelf, ruim drie maanden na Prinsjesdag. -/
theorem begrotingswet_naPrinsjesdag (jaar : Nat) (r : Dag) (h : 2 ≤ jaar) : begrotingsjaar (begrotingswetVanaf jaar) = jaar ∧ Cyclusstuk.begrotingswetten.uiterlijk jaar r false + 102 ≤ (begrotingswetVanaf jaar).nr := by
  refine ⟨rfl, ?_⟩
  have h1 := (Grondwet.art65_derdeDinsdag_juist (jaar - 1)).2.2
  obtain ⟨p, rfl⟩ : ∃ p, jaar = p + 2 := ⟨jaar - 2, by omega⟩
  have hs := beginJaar_succ (p + 1) (by omega)
  have e : (Datum.nr ⟨p + 2, 1, 1⟩ : Nat) = Datum.nr ⟨p + 1, 9, 21⟩ + 102 := by
    change (beginJaar (p + 1 + 1) + 0 + (1 - 1) : Nat) = beginJaar (p + 1) + dagenVoorMaand (p + 1) 9 + (21 - 1) + 102
    rw [hs]
    simp only [jaarLengte, dagenVoorMaand]
    split <;> omega
  show Grondwet.art65_derdeDinsdag (p + 2 - 1) + 102 ≤ Datum.nr ⟨p + 2, 1, 1⟩
  rw [e]
  exact Nat.add_le_add_right h1 102

/-- Beleid dat steunt op een begrotingsvoorstel waarover nog geen wet geldt. -/
@[artikel "2.25" 1, artikel "2.25" 2, artikel "2.27" 1, artikel "2.27" 2]
structure Beleid where
  /-- `true`: het voorstel wijzigt een begroting (art. 2.27); `false`: het stelt haar vast (art. 2.25). -/
  suppletoir : Bool
  /-- De wet is aangenomen en in werking. -/
  wetGeldt : Bool
  nieuw : Bool
  /-- Uitstel is niet in het belang van het Rijk, vindt de minister. -/
  uitstelSchaadt : Bool
  /-- Dat oordeel is gemotiveerd (alleen art. 2.27 vraagt dat). -/
  gemotiveerd : Bool
  /-- De Staten-Generaal zijn geïnformeerd. -/
  geinformeerd : Bool
  /-- En wel deugdelijk, naar het onverwijlde oordeel van de Staten-Generaal zelf (alleen art. 2.27). -/
  deugdelijkVolgensKamers : Bool
  deriving DecidableEq, Repr

/-- Hoe beleid mag worden uitgevoerd. -/
@[artikel "2.25" 1, artikel "2.25" 2]
inductive Uitvoering where
  | vrij | terughoudend | niet
  deriving DecidableEq, Repr

/-- Art. 2.25 en 2.27. Interpretatiekeuze: nieuw beleid dat onder de uitzondering valt, is vrij; de wet vraagt daar geen terughoudendheid. -/
@[artikel "2.25" 1, artikel "2.25" 2, artikel "2.27" 1, artikel "2.27" 2]
def Beleid.uitvoering (b : Beleid) : Uitvoering :=
  if b.wetGeldt then .vrij
  else if !b.nieuw then .terughoudend
  else if b.uitstelSchaadt && b.geinformeerd && (!b.suppletoir || (b.gemotiveerd && b.deugdelijkVolgensKamers)) then .vrij
  else .niet

/-- **Bij een tussentijdse wijziging beoordelen de Kamers zelf of zij goed zijn ingelicht, bij de gewone begroting niet.** Eén briefje van de minister is in september genoeg om vooruit te lopen, in juni niet. -/
theorem vooruitlopen_verschil (s g d : Bool) : (Beleid.mk s false true true g true d).uitvoering = (if s && !(g && d) then .niet else .vrij) ∧ (Beleid.mk s false true true g false d).uitvoering = .niet ∧ (Beleid.mk s false true false g true d).uitvoering = .niet ∧
    (Beleid.mk s false false true g true d).uitvoering = .terughoudend ∧ (Beleid.mk s true true false false false d).uitvoering = .vrij := by cases s <;> cases g <;> cases d <;> decide

end Wetgeving.Comptabiliteitswet2016
