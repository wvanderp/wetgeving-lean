import Basis.Kalender
import Basis.Verwijzing

/-!
# Postwet 2009, art. 24 en 27: tarieven en voorwaarden

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>

De verlener stelt zelf vast wat een brief kost, wat een postzegel waard is en welke voorwaarden gelden. De wet stelt daar alleen
grenzen aan.
-/

namespace Wetgeving.Postwet2009

/-- Een besluit van de verlener over tarieven. Of een tarief aan elke eis voldoet, is een oordeel. -/
@[artikel "24" 1, artikel "24" 2, artikel "24" 3]
structure Tariefbesluit where
  bekendgemaakt : Bool
  uniform : Bool
  opKostenGebaseerd : Bool
  nonDiscriminatoir : Bool
  transparant : Bool
  /-- De dag waarop de tarieven aan de Autoriteit Consument en Markt zijn gestuurd. -/
  naarACM : Datum
  vastgesteld : Datum
  deriving DecidableEq, Repr

/-- Art. 27 lid 1: "niet eerder vastgesteld dan een maand na het tijdstip waarop zij aan de Autoriteit Consument en Markt zijn
toegezonden". -/
@[artikel "27" 1]
def art27_lid1_opTijd (naarACM vastgesteld : Datum) : Bool := decide ((naarACM.plusMaanden 1).nr ≤ vastgesteld.nr)

/-- Art. 24 lid 1–3 en 27 lid 1: voldoet het tariefbesluit? De tariefruimte van art. 25 is niet uitgerekend. -/
@[artikel "24" 1, artikel "24" 2, artikel "24" 3, artikel "27" 1]
def art24_voldoet (t : Tariefbesluit) : Bool :=
  t.bekendgemaakt && t.uniform && t.opKostenGebaseerd && t.nonDiscriminatoir && t.transparant &&
    art27_lid1_opTijd t.naarACM t.vastgesteld

vereist Postregeling2009 art "15" voor art24_voldoet omdat "de tariefruimte waarbinnen de tarieven moeten blijven"

/-- **Een tarief dat op 1 januari wordt vastgesteld, moet uiterlijk 1 december bij de ACM liggen.** Een dag later is te laat, hoe goed het
tarief verder ook is. -/
theorem art27_nieuwjaar (t : Tariefbesluit) (h : t.vastgesteld = ⟨2027, 1, 1⟩) :
    art27_lid1_opTijd ⟨2026, 12, 1⟩ t.vastgesteld = true ∧ (t.naarACM = ⟨2026, 12, 2⟩ → art24_voldoet t = false) := by
  refine ⟨by rw [h]; decide, fun hn => ?_⟩
  have : art27_lid1_opTijd t.naarACM t.vastgesteld = false := by rw [hn, h]; decide
  simp [art24_voldoet, this]

end Wetgeving.Postwet2009
