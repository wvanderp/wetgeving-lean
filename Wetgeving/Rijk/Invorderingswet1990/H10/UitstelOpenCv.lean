import Basis.Looptijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Termijnen
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.BezwaarEnBeroep
import Wetgeving.Rijk.Invorderingswet1990.H02.Aanmaning

/-!
# Invorderingswet 1990, art. 70h: uitstel voor een open commanditaire vennootschap

Bron: BWBR0004770, toestand 2026-10-01. In werking sinds 1 januari 2026, met terugwerkende kracht tot en met 1 januari 2025
(Stb. 2025, 445). <https://wetten.overheid.nl/BWBR0004770/2026-10-01>

De open commanditaire vennootschap wordt sinds 2025 niet meer zelf belast. Zij wordt geacht haar vermogen te hebben overgedragen (art. IX
lid 1 Wet fiscaal kwalificatiebeleid rechtsvormen); de belasting daarover mag in tien jaar worden betaald. Die wet staat niet in Lean.
-/

namespace Wetgeving.Invorderingswet1990

open Kalender

/-- Vanaf wanneer art. 70h werkt. -/
def art70h_werking : Looptijd := { van := ⟨2025, 1, 1⟩ }

/-- Een verzoek om uitstel op grond van art. 70h. -/
@[artikel "70h" 1]
structure Uitstelverzoek where
  schriftelijk : Bool
  /-- "voldoende zekerheid" (open norm). -/
  voldoendeZekerheid : Bool
  /-- De aanslag bevat vennootschapsbelasting over een overdracht op grond van art. IX lid 1. -/
  overdrachtArtIX : Bool
  /-- Aannemelijk gemaakt: art. X lid 1 en 2 van die wet helpt niet. -/
  geenBeroepOpArtX : Bool
  deriving DecidableEq, Repr

/-- Art. 70h lid 1: de ontvanger "verleent" het uitstel; er is geen beleidsruimte als aan de eisen is voldaan. -/
@[artikel "70h" 1]
def Uitstelverzoek.verleend (v : Uitstelverzoek) : Bool :=
  v.schriftelijk && v.voldoendeZekerheid && v.overdrachtArtIX && v.geenBeroepOpArtX

/-- Art. 70h lid 3: tien jaarlijkse termijnen, de eerste zes weken na de dagtekening van het aanslagbiljet. -/
@[artikel "70h" 3]
def art70h_lid3_termijnen (dagtekening : Dag) : List Dag :=
  (List.range 10).map fun i => jarenLater (dagtekening + weken 6) i

/-- Art. 70h lid 1 en 4: het uitstel loopt zolang de belastingschuldige niet failliet is. Een faillissement moet hij onverwijld melden. -/
@[artikel "70h" 4]
def art70h_uitstelLoopt (v : Uitstelverzoek) (failliet : Bool) : Bool := v.verleend && !failliet

/-- Art. 70h lid 3 en 9 lid 1: wat er op een dag betaald moet zijn, in tienden van de belasting. Zonder uitstel is dat na zes weken alles. -/
@[artikel "70h" 3, artikel "9" 1]
def tiendenVerschuldigd (uitstel : Bool) (dagtekening op : Dag) : Nat :=
  if uitstel then ((art70h_lid3_termijnen dagtekening).filter (· ≤ op)).length
  else if art9_lid1_invorderbaar dagtekening ≤ op then 10 else 0

/-- Er is nooit meer verschuldigd dan het geheel. -/
theorem tiendenVerschuldigd_hoogstens (u : Bool) (d op : Dag) : tiendenVerschuldigd u d op ≤ 10 := by
  simp only [tiendenVerschuldigd]
  split
  · exact Nat.le_trans (List.length_filter_le _ _) (by simp [art70h_lid3_termijnen])
  · split <;> omega

/-- **Uitstel verschuift de eerste betaaldag niet.** Van een aanslag van 30 januari 2026 moet op 13 maart 2026 een tiende zijn betaald, op
dezelfde dag waarop zonder uitstel alles moet zijn betaald. De laatste termijn valt op 13 maart 2035, binnen de tien jaar van lid 1. Na
een faillissement is meteen het geheel verschuldigd. -/
theorem art70h_termijnen_2026 (v : Uitstelverzoek) (h : v.verleend = true) :
    let d := Datum.nr ⟨2026, 1, 30⟩
    let eerste := Datum.nr ⟨2026, 3, 13⟩
    tiendenVerschuldigd (art70h_uitstelLoopt v false) d eerste = 1 ∧
    tiendenVerschuldigd (art70h_uitstelLoopt v true) d eerste = 10 ∧
    tiendenVerschuldigd (art70h_uitstelLoopt v false) d (eerste - 1) = 0 ∧
    (art70h_lid3_termijnen d).getLast? = some (Datum.nr ⟨2035, 3, 13⟩) ∧ Datum.nr ⟨2035, 3, 13⟩ < jarenLater d 10 := by
  simp only [art70h_uitstelLoopt, h]
  decide

/-- Een aanslag van januari 2025 valt onder art. 70h, hoewel het artikel toen nog niet bestond. -/
theorem art70h_terugwerkend :
    art70h_werking.geldtOp ⟨2025, 1, 31⟩ = true ∧ art70h_werking.geldtOp ⟨2024, 12, 31⟩ = false := by decide

/-- Art. 70h lid 6: de laatste dag voor bezwaar tegen de beschikking, volgens hoofdstuk V van de Algemene wet inzake rijksbelastingen: zes
weken vanaf de dag na de dagtekening. -/
@[artikel "70h" 6]
def art70h_lid6_laatsteBezwaardag (dagtekening bekendgemaakt : Dag) : Option Dag :=
  Awb.art6_8_laatsteDag (AlgemeneWetInzakeRijksbelastingen.art22j_beginpunt dagtekening bekendgemaakt)

set_option maxRecDepth 8000 in
/-- **Bezwaar tegen een weigering houdt de betaling niet tegen.** Is het uitstel geweigerd op de dag van de aanslag, dan eindigt de
bezwaartermijn op de dag waarop alles al betaald moet zijn. -/
theorem weigering_zelfdeDag :
    let d := Datum.nr ⟨2026, 1, 30⟩
    art70h_lid6_laatsteBezwaardag d d = some (art9_lid1_invorderbaar d) ∧
    tiendenVerschuldigd false d (art9_lid1_invorderbaar d) = 10 := by decide

end Wetgeving.Invorderingswet1990
