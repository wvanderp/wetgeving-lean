import Wetgeving.Rijk.Waterschapswet.H17.Watersysteemheffing
import Wetgeving.Rijk.WetNationaleOmbudsman.H01.EigenVoorziening
import Wetgeving.Rijk.WetNationaleOmbudsman.H04.Slotbepalingen

/-!
# Vergoedingenbesluit Wet Nationale ombudsman 2006: wat betaalt een gemeente? (art. 1–10)

Bron: BWBR0019082, toestand 2026-09-01.
<https://wetten.overheid.nl/BWBR0019082/2026-09-01>
-/

namespace Wetgeving.VergoedingenbesluitWNo2006

open WetNationaleOmbudsman (Decentraal Functie Melding vergoedingVerschuldigd)

/-! ## Het bedrag (art. 2 en 3) -/

/-- Een verzoekschrift dat de Nationale ombudsman over een gemeenschappelijke regeling ontving (art. 1 onder b en 3). -/
@[artikel "1", artikel "3" 1, artikel "3" 2]
structure Verzoekschrift where
  /-- Nummer van de gedraging waarover het gaat. -/
  gedraging : Nat
  /-- Behandeld door de Kinder- of Veteranenombudsman als zodanig (art. 1d van de wet). -/
  alsBijzondere : Option Functie := none
  deriving DecidableEq, Repr

/-- Art. 2 lid 1: het tarief per inwoner of ingezetene per jaar, in tienduizendste euro (voor de openbare lichamen: dollar), zoals het sinds 1 september 2026 geldt, met terugwerkende kracht tot 1 januari 2026. -/
@[artikel "2" 1]
def tarief2026 : Decentraal → Option Nat
  | .provincie => some 80
  | .gemeente => some 2945
  | .waterschap => some 152
  | .openbaarLichaam => some 2582
  | .gemeenschappelijkeRegeling _ => none

/-- Art. 3 lid 1: het bedrag per verzoekschrift over een gemeenschappelijke regeling in 2026, in hele euro's. -/
@[artikel "3" 1]
def bedragPerVerzoek2026 : Nat := 1490

/-- Art. 3: hoeveel verzoekschriften tellen. Gaan er meer over dezelfde gedraging, dan is de vergoeding één keer verschuldigd (lid 2, na besluit van de minister, de ombudsman gehoord). -/
@[artikel "3" 1, artikel "3" 2]
def tellende (l : List Verzoekschrift) : Nat := ((l.filter (·.alsBijzondere.isNone)).map (·.gedraging)).eraseDups.length

/-- De vergoeding over 2026, in tienduizendste van een euro of dollar (art. 1c van de wet, art. 2 en 3). `aantal`: inwoners op 1 januari volgens het CBS of, bij een waterschap, `ingezetenen`. -/
@[artikel "2" 1, artikel "2" 2, artikel "2" 3, artikel "3" 1]
def vergoeding2026 (register : List Melding) (d : Decentraal) (aantal : Nat) (verzoeken : List Verzoekschrift) : Nat :=
  if !vergoedingVerschuldigd register d none then 0 else match tarief2026 d with
    | some t => t * aantal
    | none => bedragPerVerzoek2026 * 10000 * tellende verzoeken

/-- Art. 2 lid 3 met art. 116 Waterschapswet: het aantal ingezetenen dat een waterschap opgeeft. Het gebruik van een woonruimte door een gezamenlijk huishouden geldt daar als gebruik door één aangewezen lid. -/
@[artikel "2" 3]
def ingezetenen (l : List Waterschapswet.Bewoner) : Nat := l.countP (·.heffingplichtig)

/-- **Een gemeente betaalt voor elke baby, een waterschap per huishouden.** Een gezin van vier telt voor de gemeente vier keer mee (art. 2 lid 2: het bevolkingscijfer) en voor het waterschap één keer, omdat art. 116 Waterschapswet
het hele huishouden als één ingezetene ziet. -/
theorem waterschap_perHuishouden : let gezin : List Waterschapswet.Bewoner := ⟨true, true, true, true⟩ :: List.replicate 3 ⟨true, true, true, false⟩
    ingezetenen gezin = 1 ∧ vergoeding2026 [] .waterschap (ingezetenen gezin) [] = 152 ∧ vergoeding2026 [] .gemeente gezin.length [] = 4 * 2945 ∧
      ingezetenen [⟨true, false, false, false⟩, ⟨false, true, false, false⟩] = 0 := by decide

/-- **Een gemeente betaalt per inwoner, ook als niemand klaagt; een samenwerkingsverband alleen per klacht.** Een gemeente met honderdduizend inwoners is 29.450 euro kwijt. -/
theorem gemeente_ookZonderKlachten (n : Nat) (v : List Verzoekschrift) (h : WetGemeenschappelijkeRegelingen.Hoofdstuk) :
    vergoeding2026 [] .gemeente n v = 2945 * n ∧ vergoeding2026 [] .gemeente 100000 [] = 29450 * 10000 ∧ vergoeding2026 [] (.gemeenschappelijkeRegeling h) n [] = 0 ∧
      vergoeding2026 [] (.gemeenschappelijkeRegeling h) n [⟨1, none⟩] = 1490 * 10000 := ⟨rfl, rfl, rfl, rfl⟩

/-- **Met een eigen ombudsman betaalt een gemeente het Rijk niets.** -/
theorem eigenOmbudsman_nihil (r : List Melding) (d : Decentraal) (n : Nat) (v : List Verzoekschrift) (h : d ∈ WetNationaleOmbudsman.register r) : vergoeding2026 r d n v = 0 := by
  simp [vergoeding2026, vergoedingVerschuldigd, h]

/-- **Tien klagers over hetzelfde kosten een samenwerkingsverband evenveel als één**, en een klacht die de Kinderombudsman behandelt, kost niets. -/
theorem tellende_zelfdeGedraging : tellende (List.replicate 10 ⟨7, none⟩) = 1 ∧ tellende [⟨1, none⟩, ⟨2, none⟩, ⟨1, none⟩] = 2 ∧ tellende [⟨1, some .kinderombudsman⟩] = 0 := by decide

/-- De tarieven staan zoals in de tekst; per hoofd is een gemeente het duurst uit en een provincie het goedkoopst. -/
theorem tarieven : [Decentraal.provincie, .waterschap, .gemeente].filterMap tarief2026 = [80, 152, 2945] ∧ tarief2026 .openbaarLichaam = some 2582 := by decide

/-! ## Wanneer (art. 2 lid 3, 4 en 5) -/

/-- Welke dag in een jaar waarover de vergoeding is verschuldigd (art. 2 lid 3, 4 en 5). -/
@[artikel "2" 3, artikel "4" 1, artikel "4" 2, artikel "5" 1]
inductive Stap where
  /-- Art. 2 lid 3: de waterschappen geven het aantal ingezetenen op. -/
  | opgaafWaterschap
  /-- Art. 4 lid 2: de minister stelt het bedrag vast. -/
  | vaststelling
  /-- Art. 4 lid 1: betaling door provincies, gemeenten, openbare lichamen en waterschappen. -/
  | betaling
  /-- Art. 5 lid 1: betaling door gemeenschappelijke regelingen, achteraf. Vaststelling volgt "terstond" na 31 december (lid 2). -/
  | betalingRegeling
  deriving DecidableEq, Repr

/-- De uiterste dag van elke stap voor het jaar `j`. -/
@[artikel "2" 3, artikel "4" 1, artikel "4" 2, artikel "5" 1, artikel "5" 2]
def Stap.uiterlijk (j : Nat) : Stap → Datum
  | .opgaafWaterschap => ⟨j, 7, 1⟩
  | .vaststelling => ⟨j, 8, 1⟩
  | .betaling => ⟨j, 11, 30⟩
  | .betalingRegeling => ⟨j + 1, 3, 1⟩

/-- Art. 6: de dag waarop de aangepaste tarieven in werking traden, telkens met terugwerkende kracht tot 1 januari van dat jaar. -/
@[artikel "6"]
def aanpassingInWerking : List Datum := [⟨2024, 9, 21⟩, ⟨2025, 9, 26⟩, ⟨2026, 9, 1⟩]

/-- **Drie jaar op rij kwam het nieuwe tarief pas nadat de minister het bedrag al had moeten vaststellen.** Uiterlijk 1 augustus is de vaststelling, in september kwamen de tarieven, wel steeds vóór de uiterste betaaldag. -/
theorem tarief_teLaatVoorVaststelling : aanpassingInWerking.all (fun d => decide ((Stap.uiterlijk d.jaar .vaststelling).nr < d.nr) && decide (d.nr < (Stap.uiterlijk d.jaar .betaling).nr)) = true ∧
    aanpassingInWerking.length = 3 := by decide +kernel

/-- De stappen volgen elkaar op: eerst de aantallen, dan het bedrag, dan betalen. Een gemeenschappelijke regeling betaalt pas na afloop van het jaar. -/
theorem stappen_volgorde : (Stap.uiterlijk 2026 .opgaafWaterschap).nr < (Stap.uiterlijk 2026 .vaststelling).nr ∧ (Stap.uiterlijk 2026 .vaststelling).nr + 121 = (Stap.uiterlijk 2026 .betaling).nr ∧
    Stap.uiterlijk 2026 .betalingRegeling = ⟨2027, 3, 1⟩ := by decide +kernel

/-! ## Opdracht, overgang en naam (art. 1c lid 2 van de wet, art. 7–10) -/

/-- Art. 2 tot en met 5 regelen alle drie de onderwerpen die art. 1c lid 2 van de wet opdraagt: berekening (2 en 3), betaling aan het ministerie en het tijdstip (4 en 5). -/
@[artikel "4" 1, artikel "5" 1]
def geregeld : WetNationaleOmbudsman.Vergoedingsregels := ⟨true, true, true⟩

/-- Art. 9 en 7: het besluit geldt vanaf deze dag en vervangt het oude Vergoedingenbesluit. -/
@[artikel "7", artikel "9"]
def ingang : Datum := ⟨2006, 1, 1⟩

/-- Art. 8: geldt nog het oude recht? Voor vergoedingen die vóór 2006 verschuldigd werden wel, behalve voor verzoekschriften uit september tot en met december 2005. -/
@[artikel "8" 1, artikel "8" 2]
def oudRecht (verschuldigdGeworden : Dag) (verzoekOntvangen : Option Dag) : Bool :=
  decide (verschuldigdGeworden < ingang.nr) && !verzoekOntvangen.any fun d => decide (Datum.nr ⟨2005, 9, 1⟩ ≤ d) && decide (d ≤ Datum.nr ⟨2005, 12, 31⟩)

/-- Sinds 1 september 2005 ontvangen verzoekschriften vallen al onder het nieuwe besluit, die van een dag eerder nog onder het oude. -/
theorem oudRecht_grens : let v := Datum.nr ⟨2005, 12, 31⟩
    oudRecht v (some (Datum.nr ⟨2005, 8, 31⟩)) = true ∧ oudRecht v (some (Datum.nr ⟨2005, 9, 1⟩)) = false ∧ oudRecht v (some v) = false ∧ oudRecht ingang.nr none = false ∧ oudRecht v none = true := by decide +kernel

/-- Art. 10: de citeertitel. -/
@[artikel "10"]
def citeertitel : String := "Vergoedingenbesluit Wet Nationale ombudsman 2006"

/-- De opdracht van de wet is uitgevoerd, en het besluit draagt de naam van de wet (art. 20 van de wet). -/
theorem opdracht_uitgevoerd : geregeld.volledig = true ∧ citeertitel = "Vergoedingenbesluit " ++ WetNationaleOmbudsman.art20_citeertitel ++ " 2006" ∧
    ∀ a b c, (WetNationaleOmbudsman.Vergoedingsregels.mk a b c).volledig = true → a = true ∧ b = true ∧ c = true := by decide

end Wetgeving.VergoedingenbesluitWNo2006
