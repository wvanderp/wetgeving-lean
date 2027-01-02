import Basis.Verwijzing
import Wetgeving.Europa.AVG.H02.Rechtmatigheid
import Wetgeving.Europa.AVG.H03.Informatie

/-!
# Uitvoeringswet AVG, art. 43: journalistiek, kunst, literatuur en wetenschap

Bron: BWBR0040940, toestand 1 januari 2027. <https://wetten.overheid.nl/BWBR0040940/2027-01-01>
-/

namespace Wetgeving.UitvoeringswetAVG

/-- Art. 43 lid 2: geldt dit artikel van de AVG nog voor verwerking voor uitsluitend journalistieke doeleinden of ten behoeve van academische,
artistieke of literaire uitdrukkingsvormen? Weg zijn hoofdstuk III (art. 12–23), hoofdstuk IV (art. 24–43) op vijf artikelen na, en de hoofdstukken V
tot en met VII (art. 44–76). Van art. 7 en 11 is één lid weg (`art43_lid2_lidWeg`). -/
@[artikel "43" 2]
def art43_lid2_blijft (avgArtikel : Nat) : Bool :=
  decide (avgArtikel < 12) || [24, 25, 28, 29, 32].contains avgArtikel || decide (76 < avgArtikel)

/-- Art. 43 lid 2 onder a: art. 7 lid 3 (toestemming intrekken) en art. 11 lid 2 van de AVG gelden niet. -/
@[artikel "43" 2]
def art43_lid2_lidWeg (avgArtikel lid : Nat) : Bool := (avgArtikel, lid) == (7, 3) || (avgArtikel, lid) == (11, 2)

/-- Art. 43 lid 3: het verbod van art. 9 en 10 van de AVG geldt niet "voor zover" de verwerking noodzakelijk is voor het journalistieke doel. De
grondslag van art. 6 blijft nodig. -/
@[artikel "43" 3]
def art43_rechtmatig (grondslag : Option AVG.Grondslag) (bijzonder noodzakelijkVoorDoel : Bool) : Bool :=
  AVG.rechtmatig grondslag bijzonder (uitzonderingArt9 := noodzakelijkVoorDoel)

/-- Art. 43 lid 2 onder b: is de filmer de informatie van art. 13 of 14 AVG schuldig gebleven? Een journalist is die niet schuldig. -/
@[artikel "43" 2]
def informatieplichtGeschonden (uitsluitendJournalistiek : Bool) (i : AVG.Inlichting) : Bool :=
  (!uitsluitendJournalistiek || art43_lid2_blijft 13) && !i.voldaan

/-- **Een journalist hoeft niet te vertellen dat hij filmt, maar moet er wel een goede reden voor hebben.** De informatieplicht vervalt, de grondslag,
het ontwerp en de beveiliging niet. Schadevergoeding (art. 82) blijft ook mogelijk. -/
theorem art43_journalist (i : AVG.Inlichting) : informatieplichtGeschonden true i = false ∧
    (∀ b n, art43_rechtmatig none b n = false) ∧ [5, 6, 25, 32, 82].all art43_lid2_blijft = true ∧
    [12, 13, 14, 15, 17, 21, 33, 34, 44, 58].any art43_lid2_blijft = false := by
  refine ⟨by simp [informatieplichtGeschonden, art43_lid2_blijft], fun b n => by simp [art43_rechtmatig, AVG.rechtmatig], by decide, by decide⟩

/-- **Spijt na een interview werkt niet.** Toestemming kan hier niet worden ingetrokken, terwijl dat anders altijd kan. -/
theorem art43_geenIntrekking : art43_lid2_lidWeg 7 3 = true ∧ art43_lid2_blijft 7 = true ∧ art43_lid2_lidWeg 7 1 = false ∧
    ({ ingetrokken := true } : AVG.Toestemming).geldig = false := by decide

/-- **Van de 65 artikelen van hoofdstuk III tot en met VII van de AVG blijven er voor de pers vijf over**: verantwoordelijkheid (24), ontwerp (25), verwerkers (28 en 29) en beveiliging (32). Alles daarvoor en daarna blijft gelden, op twee leden na. -/
theorem art43_lid2_watBlijft : (List.range 100).filter (fun a => decide (12 ≤ a ∧ a ≤ 76) && art43_lid2_blijft a) = [24, 25, 28, 29, 32] ∧
    (List.range 100).all (fun a => decide (12 ≤ a ∧ a ≤ 76) || art43_lid2_blijft a) = true ∧
    ((List.range 100).flatMap fun a => ((List.range 10).filter (art43_lid2_lidWeg a)).map (a, ·)) = [(7, 3), (11, 2)] := by decide +kernel

end Wetgeving.UitvoeringswetAVG
