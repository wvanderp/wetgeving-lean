import Basis.Verwijzing
import Basis.Kalender

/-!
# Procedureverordening, art. 78 en 79: vanaf wanneer zij geldt

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227).

De datum van het verzoek beslist. Wie vóór 12 juni 2026 asiel vroeg, houdt de Procedurerichtlijn, hoe laat er ook wordt beslist. Een klein
deel over veilige landen geldt al vanaf 27 februari 2026 (Verordening (EU) 2026/464).
-/

namespace Wetgeving.Procedureverordening

/-- Art. 79 lid 2: "Deze verordening is van toepassing met ingang van 12 juni 2026." -/
@[artikel "79" 2]
def art79_lid2_vanaf : Datum := ⟨2026, 6, 12⟩

/-- Art. 79 lid 2, tweede alinea: art. 59 lid 2, art. 61 lid 2 en art. 61 lid 5 onder b gelden al eerder, naast de richtlijn. -/
@[artikel "79" 2]
def art79_lid2_veiligeLandenVanaf : Datum := ⟨2026, 2, 27⟩

/-- Welke Europese procedureregels gelden. -/
inductive Procedurerecht where
  | richtlijn2013_32
  | verordening
  deriving DecidableEq, Repr

/-- Art. 79 lid 3: de verordening geldt voor "verzoeken die worden ingediend vanaf 12 juni 2026. Vóór die datum ingediende
verzoeken om internationale bescherming vallen onder Richtlijn 2013/32/EU." Bij een intrekking telt op dezelfde manier de dag waarop het
onderzoek daarnaar begon; geef dan die dag. -/
@[artikel "79" 3]
def art79_lid3_procedurerecht (indieningOfBeginOnderzoek : Dag) : Procedurerecht :=
  if indieningOfBeginOnderzoek < art79_lid2_vanaf.nr then .richtlijn2013_32 else .verordening

/-- Art. 79 lid 2, tweede alinea: mag een land met uitzondering van een deel of een groep als veilig worden aangewezen op grond van deze
verordening? Ook voor een verzoek waarop verder nog de richtlijn van toepassing is. -/
@[artikel "79" 2]
def art79_lid2_uitzonderingenMogelijk (op : Dag) : Bool := decide (art79_lid2_veiligeLandenVanaf.nr ≤ op)

/-- **Tussen 27 februari en 12 juni 2026 lopen twee stelsels door elkaar**: de procedure volgt de richtlijn, maar een veilig land kan al
met uitzonderingen worden aangewezen volgens de verordening. -/
theorem art79_tussenperiode (d : Dag) (h1 : art79_lid2_veiligeLandenVanaf.nr ≤ d) (h2 : d < art79_lid2_vanaf.nr) :
    art79_lid3_procedurerecht d = .richtlijn2013_32 ∧ art79_lid2_uitzonderingenMogelijk d = true := by
  simp [art79_lid3_procedurerecht, art79_lid2_uitzonderingenMogelijk, h1, h2]

/-- Art. 78 lid 1: de richtlijn is ingetrokken vanaf 12 juni 2026, "onverminderd artikel 79, lid 3". Zij doet dus nog mee voor oude
verzoeken. -/
@[artikel "78" 1]
def art78_lid1_richtlijnGeldt (indiening op : Dag) : Bool :=
  decide (op < art79_lid2_vanaf.nr) || art79_lid3_procedurerecht indiening == .richtlijn2013_32

/-- Voor een oud verzoek blijft de ingetrokken richtlijn gelden, op welke dag er ook wordt beslist. -/
theorem art78_oudVerzoek (indiening op : Dag) (h : indiening < art79_lid2_vanaf.nr) : art78_lid1_richtlijnGeldt indiening op = true := by
  simp [art78_lid1_richtlijnGeldt, art79_lid3_procedurerecht, h]

/-- Voor een nieuw verzoek geldt de richtlijn niet meer. -/
theorem art78_nieuwVerzoek (indiening op : Dag) (h : art79_lid2_vanaf.nr ≤ indiening) (ho : indiening ≤ op) :
    art78_lid1_richtlijnGeldt indiening op = false := by
  simp [art78_lid1_richtlijnGeldt, art79_lid3_procedurerecht, Nat.not_lt.2 h, Nat.not_lt.2 (Nat.le_trans h ho)]

end Wetgeving.Procedureverordening
