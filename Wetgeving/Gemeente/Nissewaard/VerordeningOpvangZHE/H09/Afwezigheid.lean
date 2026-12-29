import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Gemeente.Nissewaard.VerordeningOpvangZHE.H04.Voorzieningen

/-!
# Verordening opvang en beschermde woonvormen Zuid-Hollandse Eilanden 2027, art. 9.1 en 9.2: afwezigheid

Bron: CVDR772586, versie 1, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR772586/1>
-/

namespace Wetgeving.VerordeningOpvangZHE

/-! ## Maatschappelijke opvang (art. 9.1) -/

/-- Wat er met de plek in de opvang gebeurt. -/
inductive Gevolg where
  | plekBlijft | herbeoordeling | beeindiging
  deriving DecidableEq, Repr

/-- Art. 9.1 lid 3, 5 en 7: na zoveel dagen aaneengesloten afwezigheid. Zonder afstemming eindigt de opvang meteen; anders blijft de plek een
week vrij en volgt daarna een herbeoordeling. -/
@[artikel "9.1" 3, artikel "9.1" 5, artikel "9.1" 7]
def art9_1_gevolg (dagen : Nat) (afgestemd : Bool) : Gevolg :=
  if !afgestemd && decide (0 < dagen) then .beeindiging else if 7 < dagen then .herbeoordeling else .plekBlijft

/-- **Eén nacht wegblijven zonder iets te zeggen is genoeg om de plek te verliezen.** Lid 7 geeft geen ruimte voor een afweging ("wordt per
direct beëindigd"), anders dan lid 6 ("kan"). -/
theorem art9_1_eenNacht (n : Nat) (h : 0 < n) :
    art9_1_gevolg n false = .beeindiging ∧ art9_1_gevolg n true ≠ .beeindiging := by
  constructor
  · simp [art9_1_gevolg, h]
  · unfold art9_1_gevolg; simp; split <;> decide

/-! ## Beschermde woonvormen (art. 9.2) -/

/-- Art. 9.2 lid 9: bij individuele begeleiding plus en uitstroombegeleiding gelden lid 1 tot en met 7 niet. -/
@[artikel "9.2" 9]
def art9_2_lid9_geldt (w : Woonvorm) : Bool := w != .begeleidingPlus && w != .uitstroombegeleiding

/-- Art. 9.2 lid 4: de dagen die samen tellen: een tweede afwezigheid binnen veertien dagen na de eerste telt erbij op. -/
@[artikel "9.2" 4]
def art9_2_lid4_dagen (eerste tussen tweede : Nat) : Nat := if tussen ≤ 14 then eerste + tweede else tweede

/-- Art. 9.2 lid 2 en 3: wordt de beschikking opgeschort bij opname of detentie? Na zes weken, of met een tijdig en gemotiveerd verzoek na drie
maanden. Drie maanden rekenen wij hier als dertien weken. -/
@[artikel "9.2" 2, artikel "9.2" 3]
def art9_2_opgeschort (w : Woonvorm) (dagen : Nat) (verlenging : Bool) : Bool :=
  art9_2_lid9_geldt w && decide ((if verlenging then 13 * 7 else 6 * 7) < dagen)

/-- **Tussendoor kort terugkomen helpt niet.** Wie na vier weken opname een week terug is en dan weer drie weken wordt opgenomen, komt boven de
zes weken. Zit er meer dan twee weken tussen, dan begint de telling opnieuw. -/
theorem art9_2_kortTerug :
    art9_2_opgeschort .regulier (art9_2_lid4_dagen 28 7 21) false = true ∧
      art9_2_opgeschort .regulier (art9_2_lid4_dagen 28 15 21) false = false ∧
      art9_2_opgeschort .regulier (art9_2_lid4_dagen 28 7 21) true = false := by decide

/-- Zonder vaste plek is er niets om vrij te houden: bij begeleiding plus en uitstroombegeleiding is er nooit opschorting. -/
theorem art9_2_nooitOpgeschort (w : Woonvorm) (h : w = .begeleidingPlus ∨ w = .uitstroombegeleiding) (n : Nat) (v : Bool) :
    art9_2_opgeschort w n v = false := by rcases h with h | h <;> subst h <;> rfl

/-- Art. 9.2 lid 6: vakantie: ten hoogste vier weken per kalenderjaar. -/
@[artikel "9.2" 6]
def art9_2_lid6_vakantieGoed (dagenDitJaar : Nat) : Bool := decide (dagenDitJaar ≤ 28)

/-- Vier weken vakantie mag, maar een opname mag langer duren voordat de plek weg is. -/
theorem art9_2_vakantieKorter (n : Nat) (h : 28 < n) (h2 : n ≤ 42) :
    art9_2_lid6_vakantieGoed n = false ∧ art9_2_opgeschort .regulier n false = false := by
  simp [art9_2_lid6_vakantieGoed, art9_2_opgeschort, art9_2_lid9_geldt]; omega

end Wetgeving.VerordeningOpvangZHE
