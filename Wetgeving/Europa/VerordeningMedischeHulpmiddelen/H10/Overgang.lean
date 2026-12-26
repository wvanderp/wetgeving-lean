import Basis.Looptijd
import Wetgeving.Europa.VerordeningMedischeHulpmiddelen.H02.CEMarkering

/-!
# Verordening (EU) 2017/745, art. 120: oude certificaten, en tot wanneer zij gelden

Bron: geconsolideerde Nederlandse tekst van 9 november 2026 (CELEX 02017R0745-20261109). Art. 120 lid 2, 3, 3 bis, 3 ter, 3 quater en 4.
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R0745-20261109>
-/

namespace Wetgeving.VerordeningMedischeHulpmiddelen

/-- Art. 120 lid 3 bis: de laatste dag waarop een hulpmiddel met een richtlijncertificaat in de handel mag komen. `alledaags`: een van de
uitgezonderde implantaten onder a, zoals hechtingen, vullingen en schroeven. Klasse I telt hier alleen als het steriel is of meet. -/
@[artikel "120" 3]
def art120_lid3bis_uiterlijk (k : Klasse) (implanteerbaar alledaags : Bool) : Datum :=
  match k with
  | .III => ⟨2027, 12, 31⟩
  | .IIb => if implanteerbaar && !alledaags then ⟨2027, 12, 31⟩ else ⟨2028, 12, 31⟩
  | .IIa | .I => ⟨2028, 12, 31⟩

/-- Een hulpmiddel met een certificaat op grond van Richtlijn 90/385/EEG of 93/42/EEG (art. 120 lid 3 quater). -/
@[artikel "120" 3]
structure OudHulpmiddel where
  /-- Het certificaat geldt nog op grond van lid 2. -/
  certificaatGeldig : Bool
  /-- a. -/
  voldoetAanRichtlijn : Bool
  /-- b. -/
  significanteWijziging : Bool
  /-- c. -/
  onaanvaardbaarRisico : Bool
  /-- d: uiterlijk op 26 mei 2024 een kwaliteitsmanagementsysteem. -/
  kwaliteitssysteemOpTijd : Bool
  /-- e: uiterlijk op 26 mei 2024 een aanvraag en uiterlijk op 26 september 2024 een overeenkomst met een aangemelde instantie. -/
  aanvraagEnOvereenkomstOpTijd : Bool
  deriving DecidableEq, Repr

/-- Art. 120 lid 3 quater: aan alle voorwaarden is voldaan. -/
@[artikel "120" 3]
def OudHulpmiddel.voorwaarden (o : OudHulpmiddel) : Bool :=
  o.certificaatGeldig && o.voldoetAanRichtlijn && !o.significanteWijziging && !o.onaanvaardbaarRisico && o.kwaliteitssysteemOpTijd &&
    o.aanvraagEnOvereenkomstOpTijd

/-- Waarom een condoom in de handel mag zijn. -/
@[artikel "20" 1, artikel "120" 3]
inductive Grondslag where
  /-- Het voldoet aan de verordening zelf. -/
  | verordening
  /-- Het overgangsrecht van art. 120. -/
  | overgang (o : OudHulpmiddel)
  deriving DecidableEq, Repr

/-- Art. 20 lid 1 en 120 lid 3 en 3 bis: mag een condoom op die dag in de handel worden gebracht? Een condoom is klasse IIb en geen
implantaat. -/
@[artikel "20" 1, artikel "120" 3]
def Grondslag.inDeHandelOp (op : Datum) : Grondslag → Bool
  | .verordening => true
  | .overgang o => o.voorwaarden && decide (op.nr ≤ (art120_lid3bis_uiterlijk .IIb false false).nr)

/-- Art. 120 lid 4: wat rechtmatig in de handel is gebracht, mag daarna op de markt blijven. `gebracht`: de dag waarop dat gebeurde. -/
@[artikel "120" 4]
def Grondslag.magOpDeMarkt (gebracht : Datum) (g : Grondslag) : Bool := g.inDeHandelOp gebracht

/-- **Condooms met een oud certificaat komen tot en met 31 december 2028 in de handel**, een jaar langer dan een spiraaltje of een ander
implantaat voor anticonceptie, dat klasse III is. -/
theorem condoom_overgang (o : OudHulpmiddel) (h : o.voorwaarden = true) :
    (Grondslag.overgang o).inDeHandelOp peildatum = true ∧ (Grondslag.overgang o).inDeHandelOp ⟨2028, 12, 31⟩ = true ∧
    (Grondslag.overgang o).inDeHandelOp ⟨2029, 1, 1⟩ = false ∧
    bijlageVIII_regel15 { condoom with implanteerbaarOfLangdurigInvasief := true } = some .III ∧
    art120_lid3bis_uiterlijk .III true false = ⟨2027, 12, 31⟩ := by
  simp only [Grondslag.inDeHandelOp, h]
  decide

/-- **Een voorraad van voor 2029 hoeft niet weg.** Voor de CE-markering in APV Nissewaard 3:15 telt de dag waarop het condoom in de handel
kwam, niet de dag van de controle. -/
theorem condoom_oudeVoorraad (o : OudHulpmiddel) (h : o.voorwaarden = true) (a : Aangebracht)
    (hm : condoomMetGeldigeCEMarkering { a with conformOfOvergangsrecht := true } = true) :
    condoomMetGeldigeCEMarkering { a with conformOfOvergangsrecht := (Grondslag.overgang o).magOpDeMarkt ⟨2028, 12, 31⟩ } = true ∧
    condoomMetGeldigeCEMarkering { a with conformOfOvergangsrecht := (Grondslag.overgang o).magOpDeMarkt ⟨2029, 1, 1⟩ } = false := by
  have h1 : (Grondslag.overgang o).magOpDeMarkt ⟨2028, 12, 31⟩ = true := (condoom_overgang o h).2.1
  have h2 : (Grondslag.overgang o).magOpDeMarkt ⟨2029, 1, 1⟩ = false := (condoom_overgang o h).2.2.1
  rw [h1, h2]
  exact ⟨hm, by simp [condoomMetGeldigeCEMarkering]⟩

end Wetgeving.VerordeningMedischeHulpmiddelen
