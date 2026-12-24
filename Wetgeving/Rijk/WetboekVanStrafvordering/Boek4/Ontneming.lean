import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.HogerBeroep

/-!
# Wetboek van Strafvordering, Boek 4, titel IIIb: ontneming van wederrechtelijk verkregen voordeel (art. 511b–511i)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- De vordering van art. 36e Sr en haar tijdstip, in dagen na de uitspraak in eerste aanleg. -/
@[artikel "511b" 1]
structure Ontnemingsvordering where
  aanhangigNa : Nat
  /-- Tussen sluiting en heropening van het financieel onderzoek (art. 126f lid 2), in dagen. -/
  onderbreking : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 511b lid 1: uiterlijk twee jaar na de uitspraak in eerste aanleg, verlengd met de onderbreking. Een jaar als 365 dagen. -/
@[artikel "511b" 1]
def Ontnemingsvordering.opTijd (v : Ontnemingsvordering) : Bool := decide (v.aanhangigNa ≤ 2 * 365 + v.onderbreking)

/-- **De twee jaar lopen vanaf het vonnis in eerste aanleg, ook als hoger beroep langer duurt.** De ontneming kan dus al beslist zijn voordat de
veroordeling onherroepelijk is; valt die weg, dan vervalt de ontneming (art. 511i). -/
@[artikel "511b" 1, artikel "511i"]
def art511i_vervalt (veroordelingBlijftUitOnherroepelijk : Bool) : Bool := veroordelingBlijftUitOnherroepelijk

/-- Art. 511b lid 2–4: betekend met de stukken en een oproeping voor de zitting; bij een financieel onderzoek tegelijk met de sluiting daarvan. -/
@[artikel "511b" 2, artikel "511b" 3, artikel "511b" 4]
def art511b_betekend (stukkenBijRechtbank betekend rechtOpStukkenVermeld oproeping : Bool) : Bool :=
  stukkenBijRechtbank && betekend && rechtOpStukkenVermeld && oproeping

/-- Art. 511c: schikken kan zolang het onderzoek op de zitting niet is gesloten, schriftelijk. -/
@[artikel "511c"]
def art511c_schikken (onderzoekGesloten schriftelijk : Bool) : Bool := !onderzoekGesloten && schriftelijk

/-- Art. 511d en 511e lid 2: de gewone zittingsregels, eventueel met schriftelijke voorbereiding; aanvullend financieel onderzoek doet de officier. -/
@[artikel "511d" 1, artikel "511d" 2, artikel "511d" 3, artikel "511e" 2]
def art511d_aanvullendOnderzoek (noodzakelijk : Bool) : Bool := noodzakelijk

/-- Art. 511e lid 1 onder b: de uitspraak uiterlijk zes weken na de sluiting. -/
@[artikel "511e" 1]
def art511e_uitspraakTot (gesloten : Dag) : Dag := uitersteDag gesloten (weken 6)

/-- Art. 511e lid 1 onder a: opleggen en het geschatte voordeel, in euro. -/
@[artikel "511e" 1]
def art511e_beslissing (opleggen : Bool) (schatting : Nat) : Option Nat := if opleggen then some schatting else none

/-- Art. 511f: de schatting alleen op wettige bewijsmiddelen. -/
@[artikel "511f"]
def art511f_schatting (l : List Bewijsmiddel) : Bool := !l.isEmpty && l.all (·.wettig)

/-- **Voor de schatting gelden de minimumregels niet**: een verklaring van één getuige is genoeg om het voordeel te schatten, niet om het feit bewezen te
verklaren. -/
theorem art511f_eenGetuige : art511f_schatting [.getuige 1 true .gewoon] = true ∧ wettigBewijs {} false [.getuige 1 true .gewoon] = false := by decide

/-- Art. 511g en 511h: hoger beroep en cassatie volgens Boek 3; hoger beroep via een oproeping, met zes weken voor de uitspraak. Hoger beroep kan ook
los van de strafzaak. -/
@[artikel "511g" 1, artikel "511g" 2, artikel "511h"]
def art511g_uitspraakTot (gesloten : Dag) : Dag := art511e_uitspraakTot gesloten

end Wetgeving.WetboekVanStrafvordering
