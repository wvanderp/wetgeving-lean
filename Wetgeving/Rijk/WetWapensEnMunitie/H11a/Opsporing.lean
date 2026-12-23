import Basis.Verwijzing

/-!
# Wet wapens en munitie, § 11a: onderzoek van verpakkingen, vervoermiddelen en kleding

Bron: BWBR0008804, toestand 1 januari 2024 (`BWBR0008804_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0008804/2024-02-09>

Art. 50 lid 1–3 en 5, 51 lid 1–3 en 5 en 52 lid 2–4. Of een plek op een dag in een
veiligheidsrisicogebied ligt, volgt uit art. 151b of 174b Gemeentewet. Die wet gebruikt deze
module (`Gemeentewet.Art151b_Aanwijzing.bevelGeldigOp`), dus hier is het gebied invoer.
-/

namespace Wetgeving.WetWapensEnMunitie

/-- Art. 50, 51 en 52: wat een opsporingsambtenaar mag onderzoeken. -/
@[artikel "50", artikel "51", artikel "52"]
inductive Onderzoek where
  /-- Art. 50: verpakkingen van goederen, met inbegrip van reisbagage. -/
  | verpakking
  /-- Art. 51: vervoermiddelen. -/
  | vervoermiddel
  /-- Art. 52: personen aan hun kleding. -/
  | kleding
  deriving DecidableEq, Repr

/-- Art. 50 lid 1, 51 lid 1 en 52 lid 2: waarop de aanleiding voor een gewoon onderzoek berust. -/
@[artikel "50" 1, artikel "51" 1, artikel "52" 2]
inductive Aanleiding where
  /-- a: een gepleegd strafbaar feit waarbij wapens zijn gebruikt. -/
  | feitMetWapens
  /-- b: een gepleegde overtreding van art. 13, 26 of 27. -/
  | overtredingArt13_26_27
  /-- c: aanwijzingen dat zo'n feit zal worden gepleegd. -/
  | aanwijzingen
  deriving DecidableEq, Repr

/-- Art. 50 lid 2 en 51 lid 2, tweede zin: de officier van justitie kan het gewone onderzoek tegenover
een ieder of elk vervoermiddel gelasten. Voor onderzoek aan de kleding ontbreekt die zin in art. 52. -/
@[artikel "50" 2, artikel "51" 2]
def art50_51_lid2_algemeneLastMogelijk : Onderzoek → Bool
  | .verpakking | .vervoermiddel => true
  | .kleding => false

/-- Art. 50 lid 1–2, 51 lid 1–2 en 52 lid 2: onderzoek buiten een bevel van lid 3. Er is
redelijkerwijs aanleiding, en die bestaat tegen deze persoon of dit vervoermiddel, of de officier heeft
het onderzoek tegenover een ieder gelast. -/
@[artikel "50", artikel "51", artikel "52" 2]
def art50_52_gewoonOnderzoek (o : Onderzoek) (aanleiding : Option Aanleiding)
    (tegenDezePersoon algemeneLast : Bool) : Bool :=
  aanleiding.isSome && (tegenDezePersoon || (algemeneLast && art50_51_lid2_algemeneLastMogelijk o))

/-- Een bevel van de officier van justitie op grond van art. 50 lid 3, 51 lid 3 of 52 lid 3. -/
@[artikel "50" 3, artikel "51" 3, artikel "52" 3]
structure Bevel where
  onderzoek : Onderzoek
  /-- Het bevel omschrijft het aangewezen gebied. -/
  gebiedOmschreven : Bool
  /-- De geldigheidsduur in minuten. -/
  duurMinuten : Nat
  /-- Het bevel noemt de feiten en omstandigheden die het onderzoek noodzakelijk maken. -/
  feitenVermeld : Bool
  /-- Art. 50 lid 5, 51 lid 5 en 52 lid 4: schriftelijk gegeven. -/
  schriftelijk : Bool := true
  /-- Zelfde leden: schriftelijk geven was door de spoed niet mogelijk; het bevel is of wordt zo
  spoedig mogelijk op schrift gesteld. -/
  spoed : Bool := false
  deriving DecidableEq, Repr

/-- Art. 50 lid 3, 51 lid 3 en 52 lid 3: de geldigheidsduur is ten hoogste twaalf uur. -/
@[artikel "50" 3, artikel "51" 3, artikel "52" 3]
def lid3_maximumMinuten : Nat := 12 * 60

/-- Art. 50 lid 3, 51 lid 3 en 52 lid 3: het bevel voldoet en het gebied is een
veiligheidsrisicogebied (art. 151b lid 1 of 174b lid 1 Gemeentewet). -/
@[artikel "50" 3, artikel "51" 3, artikel "52" 3]
def Bevel.geldig (b : Bevel) (inVeiligheidsrisicogebied : Bool) : Bool :=
  inVeiligheidsrisicogebied && b.gebiedOmschreven && b.feitenVermeld &&
    decide (b.duurMinuten ≤ lid3_maximumMinuten) && (b.schriftelijk || b.spoed)

/-- Preventief fouilleren kan alleen in een veiligheidsrisicogebied: daarbuiten vraagt onderzoek aan de
kleding altijd een aanleiding tegen de persoon zelf, ook als de officier een algemene last geeft. -/
theorem art52_fouillerenBuitenGebied (a : Option Aanleiding) (last : Bool) :
    art50_52_gewoonOnderzoek .kleding a false last = false := by
  simp [art50_52_gewoonOnderzoek, art50_51_lid2_algemeneLastMogelijk]

/-- Een geldig bevel duurt nooit langer dan twaalf uur en geldt nooit buiten het gebied. -/
theorem lid3_grenzen (b : Bevel) (g : Bool) (h : b.geldig g = true) :
    b.duurMinuten ≤ 720 ∧ g = true := by
  simp only [Bevel.geldig, Bool.and_eq_true] at h
  exact ⟨of_decide_eq_true h.1.2, h.1.1.1.1⟩

end Wetgeving.WetWapensEnMunitie
