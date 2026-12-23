import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Bal, afdeling 11.3: vellen van houtopstanden

Toestand `BWBR0041330_2024-01-01_1`. Naast de gemeentelijke kapvergunning van APV 4:11 kan een
melding bij gedeputeerde staten nodig zijn. De APV verwijst er in haar artikeltekst niet naar: de
twee regimes gelden naast elkaar.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- Feiten over een te vellen houtopstand. -/
structure HoutFeiten where
  /-- Is een houtopstand in de zin van bijlage A Ow. -/
  beplanting : Omgevingswet.Beplanting
  zelfstandigeEenheid : Bool := true
  /-- Art. 11.111 lid 2 onder a: binnen de bebouwingscontour houtkap van het omgevingsplan. -/
  binnenBebouwingscontour : Bool
  /-- Onder b: op een erf of in een tuin. -/
  opErfOfInTuin : Bool := false
  /-- Onder c–g en i: fruitbomen, windschermen, kerstbomen, kweekgoed, populieren of wilgen langs
  wegen en water, en biomassateelt. -/
  uitgezonderdeTeeltOfBeplanting : Bool := false
  /-- Onder h: dunnen ter bevordering van de groei. -/
  dunnen : Bool := false
  /-- Onder j: oppervlakte in are … -/
  oppervlakteAre : Nat
  /-- … en, als het een rijbeplanting is, het aantal bomen over alle rijen. -/
  bomenInRij : Option Nat := none
  /-- Art. 11.126 lid 2 en 11.129 lid 1: periodiek vellen van griend- of hakhout. -/
  periodiekGriendOfHakhout : Bool := false
  /-- Art. 11.131 lid 1: Natura 2000-maatregel, brandgang, gedragscode of tijdelijk bos. -/
  uitgezonderdArt11_131 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 11.111 lid 1 en 2: valt het vellen onder afdeling 11.3? Onder j is gelezen als: een
oppervlakte kleiner dan 10 are, of een rijbeplanting van 20 of minder bomen. -/
@[artikel "11.111"]
def art11_111_vanToepassing (h : HoutFeiten) : Bool :=
  Omgevingswet.art1_1_houtopstand h.beplanting h.zelfstandigeEenheid &&
    !h.binnenBebouwingscontour && !h.opErfOfInTuin && !h.uitgezonderdeTeeltOfBeplanting &&
    !h.dunnen && !decide (h.oppervlakteAre < 10) && !h.bomenInRij.any (fun n => decide (n ≤ 20))

/-- Art. 11.126: meldplicht. -/
@[artikel "11.126"]
def art11_126_meldplicht (h : HoutFeiten) : Bool :=
  art11_111_vanToepassing h && !h.periodiekGriendOfHakhout && !h.uitgezonderdArt11_131

/-- Art. 11.126 lid 1: ten minste vier weken en niet eerder dan een jaar vooraf. `jaarEerder` is de
dag een jaar vóór het begin (kalenderberekening als invoer). -/
@[artikel "11.126" 1]
def art11_126_tijdig (melding begin jaarEerder : Dag) : Bool :=
  decide (melding + weken 4 ≤ begin) && decide (jaarEerder ≤ melding)

/-- Art. 11.129 lid 1: herbeplanten binnen drie jaar. De plicht geldt van rechtswege, anders dan de
herplantplicht van APV 4:11 lid 4, die het bevoegd gezag oplegt. -/
@[artikel "11.129" 1]
def art11_129_herplantplicht (h : HoutFeiten) : Bool :=
  art11_111_vanToepassing h && !h.periodiekGriendOfHakhout && !h.uitgezonderdArt11_131

/-- Eén boom is nooit meldplichtig: de oppervlakte is kleiner dan 10 are. Voor een dikke
vrijstaande boom geldt alleen APV 4:11. -/
theorem art11_111_kleine_oppervlakte (h : HoutFeiten) (ho : h.oppervlakteAre < 10) :
    art11_126_meldplicht h = false := by
  simp [art11_126_meldplicht, art11_111_vanToepassing, ho]

/-- Een bosje van 30 are buiten de bebouwingscontour is meldplichtig, ook als alle bomen dunner
zijn dan de 70 centimeter van APV 4:10. -/
example : art11_126_meldplicht { beplanting := .bomen, binnenBebouwingscontour := false,
                                 oppervlakteAre := 30 } = true := by decide

end Wetgeving.BesluitActiviteitenLeefomgeving
