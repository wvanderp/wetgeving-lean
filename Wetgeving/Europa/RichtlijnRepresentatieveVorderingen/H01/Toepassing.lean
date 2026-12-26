import Basis.Looptijd
import Basis.Verwijzing

/-!
# Richtlijn representatieve vorderingen, art. 2 lid 1, 22 en bijlage I: om welk consumentenrecht het gaat

Bron: geconsolideerde tekst van 2 augustus 2026 (CELEX 02020L1828-20260802).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02020L1828-20260802>

De artikelen luiden nog als in 2020; alleen bijlage I groeide. De begindatums hieronder komen uit de wijzigende regelingen en uit de
opeenvolgende geconsolideerde teksten.
-/

namespace Wetgeving.RichtlijnRepresentatieveVorderingen

/-- De regels van Unierecht uit bijlage I, voor zover zij er later bij kwamen of zijn vervangen. -/
@[artikel "2" 1]
inductive Bijlageregel where
  /-- Een van de regels die er vanaf het begin in staan, zoals de richtlijn oneerlijke bedingen. -/
  | oorspronkelijk
  /-- Punt 67: Verordening (EU) 2022/1925, digitale markten. -/
  | digitaleMarkten
  /-- Punt 68: Verordening (EU) 2022/2065, digitale diensten. -/
  | digitaleDiensten
  /-- Verordening (EU) 2024/1781, ecologisch ontwerp; in de plaats van Richtlijn 2009/125/EG. -/
  | ecologischOntwerp
  /-- Verordening (EU) 2023/988, productveiligheid; in de plaats van Richtlijn 2001/95/EG. -/
  | productveiligheid
  /-- Punt 69: Verordening (EU) 2023/2854, de dataverordening. -/
  | dataverordening
  /-- Punt 70: Richtlijn (EU) 2024/1799, reparatie van goederen. -/
  | reparatie
  /-- Nog een punt 68: Verordening (EU) 2024/1689, artificiële intelligentie. -/
  | artificieleIntelligentie
  /-- Punt 72: Verordening (EU) 2024/2847, cyberweerbaarheid. Dit punt geldt nog niet. -/
  | cyberweerbaarheid
  /-- Unierecht dat niet in bijlage I staat. -/
  | nietInBijlage
  deriving DecidableEq, Repr

/-- De eerste dag waarop de lidstaten de richtlijn moeten toepassen (art. 22 lid 1 en 24 lid 1). -/
@[artikel "22" 1]
def eersteDag : Datum := ⟨2023, 6, 25⟩

/-- Vanaf wanneer bijlage I de regel noemt; `none`: niet. -/
@[artikel "2" 1]
def Bijlageregel.vanaf : Bijlageregel → Option Datum
  | .oorspronkelijk => some eersteDag
  | .digitaleMarkten => some ⟨2023, 5, 2⟩
  | .digitaleDiensten => some ⟨2024, 2, 17⟩
  | .ecologischOntwerp => some ⟨2024, 7, 18⟩
  | .productveiligheid => some ⟨2024, 12, 13⟩
  | .dataverordening => some ⟨2025, 9, 12⟩
  | .reparatie => some ⟨2026, 7, 31⟩
  | .artificieleIntelligentie => some ⟨2026, 8, 2⟩
  | .cyberweerbaarheid => some ⟨2027, 12, 11⟩
  | .nietInBijlage => none

/-- Een vordering namens consumenten. -/
@[artikel "2" 1]
structure Inbreukvordering where
  regel : Bijlageregel
  /-- De inbreuk is van een handelaar (art. 3 onder 2). -/
  doorHandelaar : Bool := true
  /-- Zij schaadt de collectieve belangen van consumenten, of kan dat doen. -/
  collectiefBelang : Bool := true
  ingesteld : Datum
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 22 lid 1: valt de vordering onder de richtlijn? Leeskeuze: de dag waarop zij is ingesteld beslist, zoals in art. 22 lid
1, ook voor een regel die later in bijlage I kwam. -/
@[artikel "2" 1, artikel "22" 1]
def Inbreukvordering.onderRichtlijn (v : Inbreukvordering) : Bool :=
  v.doorHandelaar && v.collectiefBelang && decide (eersteDag.nr ≤ v.ingesteld.nr) &&
    v.regel.vanaf.any fun d => decide (d.nr ≤ v.ingesteld.nr)

/-- **Sinds 2 augustus 2026 kunnen consumenten ook samen optreden tegen verboden of gevaarlijke AI.** Een dag eerder viel dat er nog buiten.
Over cyberveiligheid van producten kan het pas vanaf 11 december 2027. -/
theorem ai_sindsAugustus2026 :
    (Inbreukvordering.mk .artificieleIntelligentie true true ⟨2026, 8, 1⟩).onderRichtlijn = false ∧
    (Inbreukvordering.mk .artificieleIntelligentie true true ⟨2026, 8, 2⟩).onderRichtlijn = true ∧
    (Inbreukvordering.mk .cyberweerbaarheid true true peildatum).onderRichtlijn = false := by decide

/-- Vóór 25 juni 2023 gold de richtlijn nergens voor, ook niet voor digitale markten, die al op 2 mei 2023 in de bijlage kwamen. -/
theorem nietVoor2023 (v : Inbreukvordering) (h : v.ingesteld.nr < eersteDag.nr) : v.onderRichtlijn = false := by
  simp [Inbreukvordering.onderRichtlijn, Nat.not_le.2 h]

end Wetgeving.RichtlijnRepresentatieveVorderingen
