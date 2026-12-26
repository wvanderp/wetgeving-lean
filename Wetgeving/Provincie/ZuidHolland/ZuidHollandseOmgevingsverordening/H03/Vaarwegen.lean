import Basis.Verwijzing
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties

/-!
# Zuid-Hollandse Omgevingsverordening, afdeling 3.7: activiteiten rond provinciale vaarwegen

Bron: CVDR730926 versie 5 (geldend vanaf 1 september 2026), art. 3.157–3.169, met de begrippen ligplaats en kort verblijf uit
bijlage I. Voor APV 5:24 lid 4, 5:25 lid 3, 5:28 lid 2 en 5:30 lid 2.
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Feiten over het innemen van een ligplaats (art. 3.169). -/
@[artikel "3.169"]
structure Art3_169_Ligplaats where
  /-- De locatie is toegestaan krachtens een verkeersbesluit. -/
  verkeersbesluit : Bool := false
  minuten : Nat
  /-- Bijlage I, kort verblijf: passagiers in- of uitlaten, pleziervaartgerelateerde goederen laden of lossen, of
  een pleziervaartuig te water laten of uit het water halen. -/
  doelKortVerblijf : Bool := false
  /-- Lid 2: aan een particuliere oever. Tot 1 september 2026 moest die ook in een vaarstrook of veiligheidsstrook liggen. -/
  particuliereOever : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.165 lid 1: de activiteiten van paragraaf 3.7.2. -/
@[artikel "3.165" 1]
inductive Vaarwegactiviteit where
  /-- Onder a: de vorm, loop, constructie of het profiel van de vaarweg veranderen. -/
  | vaarwegVeranderen
  /-- Onder b: werken maken, behouden, veranderen of verwijderen. -/
  | werk
  /-- Onder c: vaste stoffen of voorwerpen op, in, over of onder de vaarweg. -/
  | voorwerp
  /-- Onder d. -/
  | houtgewas
  /-- Onder e: het verkeer geheel of gedeeltelijk stremmen of belemmeren. -/
  | stremmen
  /-- Onder f: ligplaats innemen, meren of ankeren met een schip of drijvend bouwsel. -/
  | ligplaats (l : Art3_169_Ligplaats)
  /-- Een activiteit die niet in de lijst staat, zoals zwemmen zonder het verkeer te hinderen. -/
  | andere
  deriving DecidableEq, Repr

/-- Feiten over een activiteit op het water. -/
@[artikel "3.157"]
structure Art3_157_Feiten where
  /-- Het nummer in bijlage VII; `none` voor water dat niet op de lijst staat. -/
  vaarweg : Option Vaarwegnummer
  /-- Art. 2.6: binnen het beperkingengebied volgens de kaart. -/
  binnenBeperkingengebied : Bool
  activiteit : Vaarwegactiviteit
  /-- Art. 3.165 lid 2. -/
  doorGedeputeerdeStaten : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt.** De verordening stelt regels voor deze beperkingengebiedactiviteit bij een
waterstaatswerk. Net als bij wegen geldt de zorgplicht (art. 3.160) voor elke activiteit. -/
@[artikel "3.157"]
def art3_157_regelsGesteld (f : Art3_157_Feiten) : Bool :=
  f.vaarweg.any art2_4_provincialeVaarweg && f.binnenBeperkingengebied

/-- Art. 3.169 lid 1 en 2: ligplaats zonder omgevingsvergunning is niet toegestaan. -/
@[artikel "3.169"]
def art3_169_vergunningplicht (l : Art3_169_Ligplaats) : Bool :=
  !l.verkeersbesluit &&
    !(decide (l.minuten ≤ 15) && l.doelKortVerblijf && l.particuliereOever)

/-- Art. 3.166–3.169: vergunningplicht. -/
@[artikel "3.166"]
def art3_166_vergunningplicht (f : Art3_157_Feiten) : Bool :=
  art3_157_regelsGesteld f && !f.doorGedeputeerdeStaten &&
    match f.activiteit with
    | .andere => false
    | .ligplaats l => art3_169_vergunningplicht l
    | _ => true

/-- Afdeling 3.7 geldt niet op regionale vaarwegen van lijst A.2 en niet op water dat niet op de
lijst staat. Het Voedingskanaal en het Brielse Meer (B-7 en B-8) vallen er dus buiten: de
verwijzing naar deze verordening in APV 5:24, 5:25, 5:28 en 5:30 heeft daar geen gevolg. -/
theorem art3_157_niet_op_b (n : Nat) (f : Art3_157_Feiten)
    (h : f.vaarweg = none ∨ f.vaarweg = some (.b n)) : art3_157_regelsGesteld f = false := by
  rcases h with h | h <;> simp [art3_157_regelsGesteld, h, art2_4_provincialeVaarweg]

/-- **Een kwartier passagiers uitlaten mag zonder vergunning, maar alleen aan een particuliere oever.** Aan een openbare kade is een vergunning of een
verkeersbesluit nodig, en na zestien minuten overal. -/
theorem art3_169_kwartier : art3_169_vergunningplicht ⟨false, 15, true, true⟩ = false ∧
    art3_169_vergunningplicht ⟨false, 15, true, false⟩ = true ∧
    art3_169_vergunningplicht ⟨false, 16, true, true⟩ = true := by decide

end Wetgeving.ZuidHollandseOmgevingsverordening
