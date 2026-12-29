import Basis.Verwijzing
import Basis.Looptijd

/-!
# Implementatieregeling drinkwatercontactmaterialen en -chemicaliën

Bron: BWBR0053673, toestand 22 december 2026. <https://wetten.overheid.nl/BWBR0053673/2026-12-22>

De Europese eisen zelf (Richtlijn (EU) 2020/2184 en zes uitvoeringsteksten) staan niet in Lean. Of een materiaal daaraan voldoet, is
invoer. Uitgewerkt is wat de regeling daaraan verbindt: vanaf wanneer, voor welk materiaal en met welke uitzonderingen.
-/

namespace Wetgeving.RegelingDrinkwatercontactmaterialen

/-! ## Inwerkingtreding (art. 16) -/

/-- Art. 16: de eerste dag waarop een artikel geldt. Art. 9, 10, 13, 14 en 15 gelden pas vanaf 31 december 2026. -/
@[artikel "16"]
def art16_vanaf (artikel : Nat) : Datum := if [9, 10, 13, 14, 15].contains artikel then ⟨2026, 12, 31⟩ else ⟨2026, 12, 22⟩

/-- Geldt het artikel op die dag? -/
@[artikel "16"]
def art16_geldt (artikel : Nat) (d : Datum) : Bool := decide ((art16_vanaf artikel).nr ≤ d.nr)

/-- **Wie eisen stelt aan materiaal, moet nog wachten.** Op 30 december 2026 kan de minister al een instantie aanmelden (art. 6), maar het
handelsverbod (art. 10) en de zorgplichten (art. 13 en 14) gelden dan nog niet. -/
theorem art16_eerstInstanties : art16_geldt 6 ⟨2026, 12, 30⟩ = true ∧
    ∀ a ∈ [9, 10, 13, 14, 15], art16_geldt a ⟨2026, 12, 30⟩ = false ∧ art16_geldt a ⟨2026, 12, 31⟩ = true := by decide +kernel

/-! ## Reikwijdte (art. 2) -/

/-- Waarmee het water in aanraking komt. Art. 1 sluit chemicaliën en filtermaterialen uit van "drinkwatercontactmaterialen". -/
@[artikel "1"]
inductive Stof where
  | contactmateriaal | chemicalie | filtermateriaal
  deriving DecidableEq, Repr

/-- Waar het materiaal voor is bestemd (art. 2 lid 2). -/
@[artikel "2" 2]
inductive Bestemming where
  | nieuweInstallatie
  /-- In een bestaande installatie, bij herstel of verbouwing. -/
  | herstelOfVerbouwing
  /-- Het zit al in een bestaande installatie en er wordt niets aan gedaan. -/
  | bestaand
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: gelden art. 3 tot en met 13 en 15? -/
@[artikel "2" 2]
def art2_lid2_vanToepassing (s : Stof) (b : Bestemming) (inContact : Bool) : Bool := s == .contactmateriaal && b != .bestaand && inContact

/-- **Een oude leiding hoeft niet te worden vervangen.** De regeling geldt pas als er iets nieuws komt of iets wordt hersteld. -/
theorem art2_lid2_bestaand (s : Stof) (c : Bool) : art2_lid2_vanToepassing s .bestaand c = false := by cases s <;> cases c <;> rfl

/-- Art. 2 lid 4 en 5: een zeer kleine collectieve voorziening valt niet onder art. 11 van de richtlijn; de leverancier neemt dan wel
art. 3 lid 4 daarvan in acht. -/
@[artikel "2" 4, artikel "2" 5]
inductive Richtlijneis where
  | artikel11 | artikel3Lid4
  deriving DecidableEq, Repr

@[artikel "2" 4, artikel "2" 5]
def art2_geldendeEis (zeerKlein : Bool) : Richtlijneis := if zeerKlein then .artikel3Lid4 else .artikel11

vereist Drinkwaterwet art "1" lid 1 voor art2_geldendeEis omdat "collectieve voorzieningen van art. 1 lid 1 onder b"

/-- Er blijft altijd een eis uit de richtlijn over, ook voor de kleinste voorziening. -/
theorem art2_nooitVrij (k : Bool) : art2_geldendeEis k = .artikel3Lid4 ↔ k = true := by cases k <;> decide

/-! ## In de handel brengen (art. 10 en 15) -/

/-- Wat over een product bekend is. -/
@[artikel "10", artikel "15"]
structure Product where
  /-- Art. 10 lid 1: het voldoet aan art. 11 lid 1 van de richtlijn en aan Uitvoeringsbesluit (EU) 2024/367. -/
  voldoet : Bool
  /-- Art. 10 lid 2: rechtmatig vervaardigd en goedgekeurd in een andere lidstaat, of in een staat met een douane-unie. -/
  goedgekeurdElders : Bool := false
  /-- Art. 15: lood op het tappunt, in tienden van een microgram per liter. -/
  lood : Nat
  /-- Art. 15 onder a: de dag waarop de minister een erkende kwaliteitsverklaring afgaf, of van een gelijkwaardige verklaring. -/
  verklaring : Option Datum := none
  /-- Art. 15 onder b: voldeed op 31 december 2026 aantoonbaar aan art. 20 lid 2 onder b Drinkwaterbesluit. -/
  voldeedAanBesluit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 15: het overgangsrecht: tot en met 31 december 2032, met hooguit 5 µg/l lood en een oud bewijs van kwaliteit. -/
@[artikel "15"]
def art15_overgang (p : Product) (d : Datum) : Bool :=
  decide (d.nr ≤ Datum.nr ⟨2032, 12, 31⟩) && decide (p.lood ≤ 50) &&
    (p.verklaring.any (Looptijd.mk ⟨2021, 7, 13⟩ (some ⟨2026, 12, 31⟩)).geldtOp || p.voldeedAanBesluit)

/-- Art. 10 en 15: mag het product op die dag in de handel worden gebracht? Voor 31 december 2026 stelt deze regeling geen verbod. -/
@[artikel "10" 1, artikel "10" 2]
def art10_inDeHandel (p : Product) (d : Datum) : Bool := !art16_geldt 10 d || p.voldoet || p.goedgekeurdElders || art15_overgang p d

/-- **Vanaf 2033 is een oude kwaliteitsverklaring niets meer waard.** Dan telt alleen of het product aan de Europese eisen voldoet, hier of
in een andere lidstaat. -/
theorem art15_afgelopen (p : Product) (d : Datum) (h : Datum.nr ⟨2033, 1, 1⟩ ≤ d.nr) :
    art10_inDeHandel p d = (p.voldoet || p.goedgekeurdElders) := by
  have h1 : Datum.nr ⟨2032, 12, 31⟩ < d.nr := Nat.lt_of_lt_of_le (by decide +kernel) h
  have h2 : (art16_vanaf 10).nr ≤ d.nr := Nat.le_trans (by decide +kernel) h
  simp [art10_inDeHandel, art15_overgang, art16_geldt, h2, Nat.not_le.2 h1]

/-- Te veel lood is ook in de overgangstijd verboden: vanaf 31 december 2026 helpt een oude verklaring daar niet tegen. -/
theorem art15_lood (p : Product) (d : Datum) (h : 50 < p.lood) (hv : p.voldoet = false) (he : p.goedgekeurdElders = false)
    (hd : Datum.nr ⟨2026, 12, 31⟩ ≤ d.nr) : art10_inDeHandel p d = false := by
  have h2 : (art16_vanaf 10).nr ≤ d.nr := Nat.le_trans (by decide +kernel) hd
  simp [art10_inDeHandel, art15_overgang, art16_geldt, h2, hv, he, Nat.not_le.2 h]

/-- De grenzen van art. 15: een verklaring van 13 juli 2021 telt en een van een dag eerder niet; 2032 telt nog helemaal mee. -/
theorem art15_grenzen :
    let p (v : Datum) : Product := { voldoet := false, lood := 50, verklaring := some v }
    art15_overgang (p ⟨2021, 7, 13⟩) ⟨2032, 12, 31⟩ = true ∧ art15_overgang (p ⟨2021, 7, 12⟩) ⟨2032, 12, 31⟩ = false ∧
      art15_overgang (p ⟨2027, 1, 1⟩) ⟨2028, 1, 1⟩ = false ∧ art15_overgang (p ⟨2021, 7, 13⟩) ⟨2033, 1, 1⟩ = false := by decide +kernel

/-! ## Zorgplicht van de waterleverancier (art. 13 en 14) -/

/-- Wat het gebruik van een stof met het water doet. -/
@[artikel "13" 1, artikel "14" 1]
structure Gevolg where
  /-- Onder a: er blijft meer in het water achter dan nodig is. -/
  concentratieTeHoog : Bool := false
  /-- Onder b. -/
  nadeligVoorGezondheid : Bool := false
  kleurGeurSmaakSlechter : Bool := false
  /-- Onder b: meer groei van micro-organismen in het drinkwater. -/
  microbieelDrinkwater : Bool := false
  /-- Hetzelfde in het warme tapwater. -/
  microbieelWarmTapwater : Bool := false
  deriving DecidableEq, Repr

/-- Art. 13 lid 1 en 3: voldoet het contactmateriaal? In een gebouw in de zin van de Omgevingswet geldt lid 1 niet. -/
@[artikel "13" 1, artikel "13" 3]
def art13_voldaan (g : Gevolg) (inGebouw : Bool) : Bool :=
  inGebouw || !(g.concentratieTeHoog || g.nadeligVoorGezondheid || g.kleurGeurSmaakSlechter || g.microbieelDrinkwater || g.microbieelWarmTapwater)

vereist Omgevingswet art "1.1" voor art13_voldaan omdat "gebouw (bijlage bij art. 1.1)"

/-- Art. 14 lid 1: voldoen de chemicaliën en filtermaterialen? Voor de groei van micro-organismen noemt dit artikel alleen drinkwater. -/
@[artikel "14" 1]
def art14_voldaan (g : Gevolg) : Bool :=
  !(g.concentratieTeHoog || g.nadeligVoorGezondheid || g.kleurGeurSmaakSlechter || g.microbieelDrinkwater)

/-- **Art. 14 zwijgt over bacteriën in warm tapwater, art. 13 niet.** Buiten gebouwen is dat het enige verschil tussen de twee zorgplichten:
waar die groei ontbreekt, eisen zij hetzelfde. -/
theorem art13_14_verschil (g : Gevolg) :
    art13_voldaan g false = (art14_voldaan g && !g.microbieelWarmTapwater) := by
  obtain ⟨a, b, c, d, e⟩ := g
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

/-- Voor chemicaliën bestaat de uitzondering voor gebouwen niet: hetzelfde gevolg mag bij een leiding in huis wel en bij een chemicalie niet. -/
theorem art14_geenGebouwuitzondering :
    ∃ g : Gevolg, art13_voldaan g true = true ∧ art14_voldaan g = false := ⟨{ nadeligVoorGezondheid := true }, by decide⟩

/-- Art. 13 lid 2 en 14 lid 2: van wat volgens de Europese minimumvereisten over hygiëne is goedgekeurd, "wordt vermoed" dat het voldoet.
`gebleken`: wat is vastgesteld. Interpretatiekeuze: het vermoeden is te weerleggen; de tekst zegt niet dat het onweerlegbaar is. -/
@[artikel "13" 2, artikel "14" 2]
def aangenomenDatVoldoet (goedgekeurd : Bool) (gebleken : Option Bool) : Bool := gebleken.getD goedgekeurd

/-- Een goedkeuring helpt zolang niets is vastgesteld, maar gaat niet voor op een gebleken gebrek. -/
theorem vermoeden_weerlegbaar (g : Gevolg) (h : art14_voldaan g = false) :
    aangenomenDatVoldoet true none = true ∧ aangenomenDatVoldoet true (some (art14_voldaan g)) = false := by
  simp [aangenomenDatVoldoet, h]

/-! ## Aangemelde instanties (art. 6 en 7) -/

/-- Art. 6 lid 1: voldoet de instantie aan de eisen en vraagt zij erom, dan besluit de minister tot aanmelding. -/
@[artikel "6" 1]
def art6_lid1_aanmelden (voldoetAanEisen verzocht : Bool) : Bool := voldoetAanEisen && verzocht

/-- Wat de minister met een aanmelding kan doen (art. 7 lid 1). -/
@[artikel "7" 1]
inductive Maatregel where
  | beperken | schorsen | intrekken
  deriving DecidableEq, Repr

/-- Art. 7 lid 1: de bevoegdheid ontstaat als de instantie niet meer aan de eisen voldoet of haar verplichtingen niet nakomt. -/
@[artikel "7" 1]
def art7_lid1_bevoegd (voldoetAanEisen komtNa : Bool) (_ : Maatregel) : Bool := !voldoetAanEisen || !komtNa

/-- **Aanmelden moet, intrekken mag.** Een instantie die net terecht is aangemeld, kan alleen worden geraakt als zij haar verplichtingen niet
nakomt. -/
theorem art7_naTerechteAanmelding (v komtNa : Bool) (m : Maatregel) (h : art6_lid1_aanmelden v true = true) :
    art7_lid1_bevoegd v komtNa m = true ↔ komtNa = false := by
  simp only [art6_lid1_aanmelden, Bool.and_true] at h
  subst h; cases komtNa <;> simp [art7_lid1_bevoegd]

end Wetgeving.RegelingDrinkwatercontactmaterialen
