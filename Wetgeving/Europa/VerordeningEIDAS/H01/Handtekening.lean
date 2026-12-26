import Basis.Looptijd
import Basis.Verwijzing

/-!
# eIDAS-verordening, art. 3, 25, 26, 27 en 51: de elektronische handtekening

Bron: geconsolideerde tekst van 18 oktober 2024 (CELEX 02014R0910-20241018).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02014R0910-20241018>

Verordening (EU) 2024/1183 liet de drie soorten handtekening van art. 3 onder 10 tot en met 12 en de eisen van art. 26 gelijk. Nieuw zijn
de einddatums in art. 51 voor middelen en certificaten uit de tijd van Richtlijn 1999/93/EG.
-/

namespace Wetgeving.VerordeningEIDAS

/-- Het middel waarmee de handtekening is aangemaakt. -/
@[artikel "3", artikel "51" 1]
inductive Middel where
  /-- Art. 3 onder 23: voldoet aan bijlage II. -/
  | bijlageII
  /-- Art. 51 lid 1: een veilig middel volgens Richtlijn 1999/93/EG. -/
  | richtlijn1999
  | ander
  deriving DecidableEq, Repr

/-- Het certificaat waarop de handtekening is gebaseerd. -/
@[artikel "3", artikel "51" 2]
inductive Certificaat where
  /-- Art. 3 onder 15: van een gekwalificeerde verlener, volgens bijlage I. -/
  | bijlageI
  /-- Art. 51 lid 2: een gekwalificeerd certificaat volgens Richtlijn 1999/93/EG, afgegeven aan een natuurlijke persoon. -/
  | richtlijn1999
  | geenOfAnder
  deriving DecidableEq, Repr

/-- Art. 51 lid 1: oude middelen tellen "tot en met 21 mei 2027" als gekwalificeerd. -/
@[artikel "51" 1]
def Middel.gekwalificeerdOp (op : Datum) : Middel → Bool
  | .bijlageII => true
  | .richtlijn1999 => decide (op.nr ≤ Datum.nr ⟨2027, 5, 21⟩)
  | .ander => false

/-- Art. 51 lid 2: oude certificaten tellen "tot en met 21 mei 2026" als gekwalificeerd. -/
@[artikel "51" 2]
def Certificaat.gekwalificeerdOp (op : Datum) : Certificaat → Bool
  | .bijlageI => true
  | .richtlijn1999 => decide (op.nr ≤ Datum.nr ⟨2026, 5, 21⟩)
  | .geenOfAnder => false

/-- Gegevens die als handtekening zijn bedoeld. -/
@[artikel "3", artikel "26"]
structure Handtekening where
  /-- Art. 3 onder 10: gehecht aan of logisch verbonden met andere elektronische gegevens. -/
  verbondenMetGegevens : Bool
  /-- Art. 3 onder 9 en 10: door een natuurlijke persoon gebruikt om te ondertekenen. -/
  omTeOndertekenen : Bool
  /-- Art. 26 lid 1 onder a. -/
  uniekVerbonden : Bool := false
  /-- Onder b. -/
  identificeert : Bool := false
  /-- Onder c: met een hoog vertrouwensniveau onder zijn uitsluitende controle. -/
  uitsluitendeControle : Bool := false
  /-- Onder d. -/
  wijzigingOpspoorbaar : Bool := false
  middel : Middel := .ander
  certificaat : Certificaat := .geenOfAnder
  deriving DecidableEq, Repr

/-- Art. 3 onder 10: een elektronische handtekening. -/
@[artikel "3"]
def Handtekening.elektronisch (h : Handtekening) : Bool := h.verbondenMetGegevens && h.omTeOndertekenen

/-- Art. 3 onder 11 en 26 lid 1: een geavanceerde elektronische handtekening. -/
@[artikel "3", artikel "26" 1]
def Handtekening.geavanceerd (h : Handtekening) : Bool :=
  h.elektronisch && h.uniekVerbonden && h.identificeert && h.uitsluitendeControle && h.wijzigingOpspoorbaar

/-- Art. 3 onder 12: een gekwalificeerde elektronische handtekening: geavanceerd, met een gekwalificeerd middel en certificaat. -/
@[artikel "3", artikel "51" 1, artikel "51" 2]
def Handtekening.gekwalificeerd (h : Handtekening) (op : Datum) : Bool :=
  h.geavanceerd && h.middel.gekwalificeerdOp op && h.certificaat.gekwalificeerdOp op

/-- Elke soort is ook een handtekening van de vorige soort. -/
theorem Handtekening.oplopend (h : Handtekening) (op : Datum) :
    (h.gekwalificeerd op = true → h.geavanceerd = true) ∧ (h.geavanceerd = true → h.elektronisch = true) := by
  constructor <;> intro hh
  · simp only [gekwalificeerd, Bool.and_eq_true] at hh; exact hh.1.1
  · simp only [geavanceerd, Bool.and_eq_true] at hh; exact hh.1.1.1.1

/-- Een geavanceerde handtekening met dit middel en certificaat. -/
def geavanceerdMet (m : Middel) (c : Certificaat) : Handtekening := ⟨true, true, true, true, true, true, m, c⟩

/-- **Een oud certificaat telt niet meer, een oud middel nog wel.** Op 21 mei 2026 was een handtekening met beide nog gekwalificeerd, een dag
later niet meer. Met een nieuw certificaat mag het oude middel tot en met 21 mei 2027 mee. -/
theorem oudeHandtekening :
    (geavanceerdMet .richtlijn1999 .richtlijn1999).gekwalificeerd ⟨2026, 5, 21⟩ = true ∧
    (geavanceerdMet .richtlijn1999 .richtlijn1999).gekwalificeerd ⟨2026, 5, 22⟩ = false ∧
    (geavanceerdMet .richtlijn1999 .bijlageI).gekwalificeerd ⟨2027, 5, 21⟩ = true ∧
    (geavanceerdMet .richtlijn1999 .bijlageI).gekwalificeerd ⟨2027, 5, 22⟩ = false := by decide

/-- Art. 25 lid 2: alleen een gekwalificeerde handtekening heeft zonder meer hetzelfde rechtsgevolg als een handgeschreven. -/
@[artikel "25" 2]
def art25_lid2_alsHandgeschreven (h : Handtekening) (op : Datum) : Bool := h.gekwalificeerd op

/-- Waarom iemand een elektronische handtekening niet wil laten gelden (art. 25 lid 1). -/
@[artikel "25" 1]
inductive Weigeringsgrond where
  | elektronisch | nietGekwalificeerd | onvoldoendeBetrouwbaar | anders
  deriving DecidableEq, Repr

/-- Art. 25 lid 1: het rechtsgevolg en de waarde als bewijs mogen niet worden ontkend "louter" omdat de handtekening elektronisch of niet
gekwalificeerd is. Een andere grond naast deze twee mag wel. -/
@[artikel "25" 1]
def art25_lid1_magOntkennen (gronden : List Weigeringsgrond) : Bool :=
  gronden.any fun g => g != .elektronisch && g != .nietGekwalificeerd

/-- "Dit is geen echte handtekening, want zij is digitaal en niet gekwalificeerd" is nooit genoeg. -/
theorem art25_lid1_louter : art25_lid1_magOntkennen [.elektronisch, .nietGekwalificeerd] = false ∧
    art25_lid1_magOntkennen [.nietGekwalificeerd, .onvoldoendeBetrouwbaar] = true := by decide

/-- Art. 27 lid 3: voor grensoverschrijdend gebruik van een onlinedienst van de overheid mag een lidstaat niet meer eisen dan een
gekwalificeerde handtekening. -/
@[artikel "27" 3]
def art27_lid3_toegestaan (eistGekwalificeerd extraEisen : Bool) : Bool := !(eistGekwalificeerd && extraEisen)

end Wetgeving.VerordeningEIDAS
