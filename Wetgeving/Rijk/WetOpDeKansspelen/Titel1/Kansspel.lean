import Basis.Verwijzing
/-!
# Wet op de kansspelen, art. 1, 2 en 27g: kansspel en speelcasino

Bron: BWBR0002469, toestand 1 oktober 2022 (`BWBR0002469_2022-10-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002469/2024-02-09>

De wet definieert "kansspel" niet als los begrip. APV 2:24 lid 1 onder d ("kansspelen als bedoeld
in de Wet op de kansspelen") lezen we als de gelegenheid van art. 1 lid 1 onder a: meedingen naar
prijzen of premies waarbij een kansbepaling de winnaars aanwijst.
-/

namespace Wetgeving.WetOpDeKansspelen

/-- De feiten over een gelegenheid tot spelen. -/
structure Gelegenheid where
  /-- Deelnemers kunnen meedingen naar prijzen of premies. -/
  prijzenOfPremies : Bool
  /-- De winnaars worden aangewezen door enige kansbepaling. -/
  kansbepaling : Bool
  /-- De deelnemers kunnen in het algemeen overwegende invloed uitoefenen op de kansbepaling. -/
  overwegendeInvloed : Bool
  /-- Voor het publiek opengesteld. -/
  publiekOpengesteld : Bool := true
  bedrijfsmatig : Bool := true
  /-- Art. 2 onder b en c: levensverzekering of premielening van een publiekrechtelijk lichaam. -/
  levensverzekeringOfPremielening : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 2:24 lid 1 onder d**: een kansspel als omschreven in art. 1 lid 1 onder a. -/
@[artikel "1"]
def art1_kansspel (g : Gelegenheid) : Bool :=
  g.prijzenOfPremies && g.kansbepaling && !g.overwegendeInvloed

/-- Art. 2: gelegenheden waarop art. 1 niet van toepassing is. -/
@[artikel "2"]
def art2_uitgezonderd (g : Gelegenheid) : Bool :=
  (!g.publiekOpengesteld && !g.bedrijfsmatig) || g.levensverzekeringOfPremielening

/-- Art. 1 lid 1 onder a met art. 2: gelegenheid geven zonder vergunning is verboden. Titel Va
(speelautomaten) gaat voor. -/
@[artikel "1" 1]
def art1_lid1_a_verboden (g : Gelegenheid) (vergunning : Bool) : Bool :=
  art1_kansspel g && !art2_uitgezonderd g && !vergunning

/-- Art. 1 lid 1 onder a: de wet regelt deze gelegenheid, met of zonder vergunning. -/
@[artikel "1" 1]
def art1_voorziet (g : Gelegenheid) : Bool := art1_kansspel g && !art2_uitgezonderd g

/-- Art. 27g lid 2: speelcasino, een voor het publiek opengestelde of bedrijfsmatige inrichting met
gemeenschappelijk beoefende kansspelen. -/
@[artikel "27g" 2]
def art27g_speelcasino (g : Gelegenheid) (inrichting gemeenschappelijkBeoefend : Bool) : Bool :=
  inrichting && gemeenschappelijkBeoefend && art1_kansspel g &&
    (g.publiekOpengesteld || g.bedrijfsmatig)

/-- Een speelcasino valt altijd onder art. 1, behalve als het om een premielening e.d. gaat. -/
theorem art27g_onderArt1 (g : Gelegenheid) (i b : Bool)
    (h : art27g_speelcasino g i b = true) (hl : g.levensverzekeringOfPremielening = false) :
    art1_voorziet g = true := by
  simp only [art27g_speelcasino, Bool.and_eq_true, Bool.or_eq_true] at h
  obtain ⟨⟨_, hk⟩, hp⟩ := h
  rcases hp with hp | hp <;> simp [art1_voorziet, art2_uitgezonderd, hk, hp, hl]

/-- Een bingo is een kansspel, een schaaktoernooi om een prijs niet. -/
example : art1_kansspel ⟨true, true, false, true, true, false⟩ = true ∧
    art1_kansspel ⟨true, false, true, true, true, false⟩ = false := by decide

end Wetgeving.WetOpDeKansspelen
