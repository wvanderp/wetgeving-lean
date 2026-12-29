import Wetgeving.Rijk.BesluitVergoedingIncassokosten.H01.Vergoeding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H02.Registratie

/-!
# Wet kwaliteit incassodienstverlening: wat de schuldenaar merkt (art. 18)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>

Art. 18 geldt pas sinds 1 oktober 2026 (Stb. 2024, 44), de rest van de wet sinds 1 april 2024. Er is geen overgangsrecht. Wij lezen dat zo: het artikel werkt
vanaf die dag, ook voor een schuld die al liep, maar niet voor de tijd ervoor.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

open BesluitVergoedingIncassokosten (art2_vergoeding)
open BurgerlijkWetboek (art6_119_rente renteInJaar)

/-- De eerste dag waarop art. 18 geldt. -/
@[artikel "18"]
def art18_inwerking : Dag := Datum.nr ⟨2026, 10, 1⟩

/-- **Interpretatiekeuze.** Art. 18 spreekt over een verrichter "die niet is geregistreerd". Een deurwaarder of advocaat hoeft zich niet te registreren (art. 4
lid 2), maar art. 18 zondert hen niet uit. -/
inductive Lezing18 where
  /-- Het artikel treft alleen wie zich had moeten registreren. -/
  | strekking
  /-- Ook een deurwaarder of advocaat is "niet geregistreerd". -/
  | letterlijk
  deriving DecidableEq, Repr

/-- Is deze verrichter er een "die niet is geregistreerd of wiens registratie is geschorst"? -/
@[artikel "18" 1]
def Verrichter.getroffenDoorArt18 (v : Verrichter) (l : Lezing18 := .strekking) : Bool :=
  match l with
  | .strekking => !v.bevoegd
  | .letterlijk => !v.stand.inOrde

/-- **Bevinding: letterlijk gelezen hoeft niemand een deurwaarder te betalen** die een vordering buiten de rechter om int. De twee lezingen verschillen alleen voor
deurwaarders en advocaten. -/
theorem art18_letterlijk (v : Verrichter) : (⟨.gerechtsdeurwaarder, .nooitGeregistreerd⟩ : Verrichter).getroffenDoorArt18 .letterlijk = true ∧
    (⟨.gerechtsdeurwaarder, .nooitGeregistreerd⟩ : Verrichter).getroffenDoorArt18 = false ∧
    (v.beroep = .incassobureau → v.getroffenDoorArt18 .letterlijk = v.getroffenDoorArt18) := by
  refine ⟨by decide, by decide, fun h => ?_⟩
  obtain ⟨b, s⟩ := v
  subst h
  cases s <;> decide

/-- Een periode waarin iemand de vordering int. -/
structure Inzet where
  verrichter : Verrichter
  /-- De wet geldt voor dit werk (art. 2). -/
  valtOnderWet : Bool := true
  begin : Dag
  deriving DecidableEq, Repr

/-- Art. 18: treft het artikel deze inzet? -/
@[artikel "18" 1, artikel "18" 2]
def Inzet.getroffen (i : Inzet) (l : Lezing18 := .strekking) : Bool :=
  i.valtOnderWet && i.verrichter.getroffenDoorArt18 l && decide (art18_inwerking ≤ i.begin)

/-- **Art. 18 lid 1, eerste zin**: moet de schuldenaar aan deze verrichter betalen? De schuld zelf blijft bestaan. -/
@[artikel "18" 1]
def art18_lid1_moetAanHemBetalen (i : Inzet) : Bool := !i.getroffen

/-- Wie zonder registratie werkt terwijl dat niet mag, krijgt sinds 1 oktober 2026 ook niet betaald. Het verbod en het gevolg treffen dezelfde bureaus. -/
theorem art18_volgtArt4 (i : Inzet) (h : art18_inwerking ≤ i.begin) : art18_lid1_moetAanHemBetalen i = !art4_verboden i.valtOnderWet i.verrichter := by
  simp [art18_lid1_moetAanHemBetalen, Inzet.getroffen, Verrichter.getroffenDoorArt18, art4_verboden, h]

/-- **Art. 18 lid 1, tweede zin**: de wettelijke rente (art. 6:119 BW). Vanaf de dag van een schriftelijk verzoek door een getroffen bureau loopt er geen rente meer.
De tekst noemt geen dag waarop zij weer gaat lopen. Voor een zakelijke schuld van een natuurlijke persoon geldt hetzelfde voor art. 6:119a. -/
@[artikel "18" 1]
def art18_lid1_rente (voet : Dag → Nat) (hoofdsom : Nat) (verzuimVan tot : Dag) (verzoek : Option Dag) : Nat :=
  art6_119_rente voet hoofdsom verzuimVan (match verzoek with
    | none => tot
    | some v => min tot (max verzuimVan (max v art18_inwerking)))

/-- **Na de brief van een ongeregistreerd bureau staat de teller stil**, hoe lang de schuldenaar ook wacht. -/
theorem art18_lid1_tellerStil (voet : Dag → Nat) (s : Nat) (van v t u : Nat) (ht : max van (max v art18_inwerking) ≤ t) (hu : t ≤ u) :
    art18_lid1_rente voet s van u (some v) = art18_lid1_rente voet s van t (some v) := by
  simp only [art18_lid1_rente]
  rw [Nat.min_eq_right ht, Nat.min_eq_right (Nat.le_trans ht hu)]

/-- **Art. 18 lid 2**: is er een vergoeding voor incassokosten verschuldigd? De lijst bevat wie de vordering inde, op volgorde. Het werk van een getroffen bureau
levert niets op, en dat van iedere volgende ook niet. Alleen wat vóór het eerste getroffen bureau is gedaan, telt. -/
@[artikel "18" 2]
def art18_lid2_vergoedingMogelijk (inzetten : List Inzet) : Bool := !(inzetten.takeWhile fun i => !i.getroffen).isEmpty

/-- Art. 18 lid 2 met het Besluit vergoeding voor buitengerechtelijke incassokosten: de kosten in centen. Of aan de eisen van art. 6:96 BW is voldaan, zegt
`verschuldigdVolgensBW`. -/
@[artikel "18" 2]
def art18_lid2_incassokosten (inzetten : List Inzet) (verschuldigdVolgensBW : Bool) (hoofdsom : Nat) : Nat :=
  if verschuldigdVolgensBW && art18_lid2_vergoedingMogelijk inzetten then art2_vergoeding hoofdsom else 0

/-- **Eén fout bureau aan het begin en de incassokosten zijn voorgoed weg**, ook als de schuldeiser daarna een keurig bureau inschakelt. -/
theorem art18_lid2_besmet (i : Inzet) (rest : List Inzet) (b : Bool) (s : Nat) (h : i.getroffen = true) : art18_lid2_incassokosten (i :: rest) b s = 0 := by
  simp [art18_lid2_incassokosten, art18_lid2_vergoedingMogelijk, h]

/-- **Andersom blijft de vergoeding bestaan.** Deed een goed bureau eerst het werk, dan verandert een fout bureau daarna daar niets aan. -/
theorem art18_lid2_eerstGoed (i : Inzet) (rest : List Inzet) (s : Nat) (h : i.getroffen = false) :
    art18_lid2_incassokosten (i :: rest) true s = art2_vergoeding s ∧ 4000 ≤ art18_lid2_incassokosten (i :: rest) true s := by
  have he : art18_lid2_incassokosten (i :: rest) true s = art2_vergoeding s := by simp [art18_lid2_incassokosten, art18_lid2_vergoedingMogelijk, h]
  exact ⟨he, he ▸ Nat.le_max_left _ _⟩

/-- **Tot 1 oktober 2026 was werken zonder registratie wel verboden, maar moest de schuldenaar gewoon betalen.** -/
theorem art18_vanaf : let i (d : Datum) : Inzet := { verrichter := {}, begin := d.nr }
    art4_verboden true {} = true ∧ art18_lid1_moetAanHemBetalen (i ⟨2026, 9, 30⟩) = true ∧ art18_lid1_moetAanHemBetalen (i ⟨2026, 10, 1⟩) = false := by
  decide +kernel

end Wetgeving.WetKwaliteitIncassodienstverlening
