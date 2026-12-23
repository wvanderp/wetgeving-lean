import Wetgeving.Rijk.RijkswetNederlanderschap.H03.Optie

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 8 en 9: slot- en overgangsbepalingen

Bron: zie `H01/Begrippen.lean`. Art. 26 staat in `H03/Optie.lean`, art. 27 in `H02/VanRechtswege.lean`.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-- Art. 23 lid 2: de woorden van de verklaring van verbondenheid, als eed of als belofte. -/
@[artikel "23" 2]
def art23_lid2_verklaring (eed : Bool) : String :=
  let (zweer, beloof) := if eed then ("zweer", "zweer") else ("verklaar", "beloof")
  s!"Ik {zweer} dat ik de grondwettelijke orde van het Koninkrijk der Nederlanden, haar vrijheden en rechten respecteer \
en {beloof} de plichten die het staatsburgerschap met zich meebrengt getrouw te vervullen. " ++
    if eed then "Zo waarlijk helpe mij God almachtig." else "Dat verklaar en beloof ik."

/-- Art. 24 lid 1: citeertitel. -/
@[artikel "24" 1]
def art24_lid1_citeertitel : String := "Rijkswet op het Nederlanderschap"

/-- Art. 25: wie bij de inwerkingtreding Nederlander was, is dat ook voor deze wet. -/
@[artikel "25"]
def art25_nederlander (bezitVolgensOudRecht : Bezit) : Bool := bezitVolgensOudRecht.op inwerkingtreding

/-- Art. 28 lid 1: de vrouw die het Nederlanderschap door een huwelijk van voor 1985 verloor. -/
@[artikel "28" 1]
structure GehuwdeVrouw where
  huwelijk : Dag
  ontbonden : Dag
  /-- De dag waarop zij van de ontbinding kennis kon nemen. -/
  kennis : Dag
  verklaring : Dag
  deriving DecidableEq, Repr

/-- Art. 28 lid 1: binnen een jaar na de ontbinding, of nadat zij die kon kennen, krijgt zij het Nederlanderschap terug
vanaf de dag van de ontbinding. De bevestiging volgt art. 6 lid 3–6 (lid 2). -/
@[artikel "28" 1, artikel "28" 2]
def art28_lid1_nederlanderVanaf (v : GehuwdeVrouw) (bevestigd : Bool) : Option Dag :=
  if v.huwelijk < inwerkingtreding ∧ v.ontbonden ≤ v.verklaring ∧
      v.verklaring ≤ Kalender.jarenLater (max v.ontbonden v.kennis) 1 ∧ bevestigd then some v.ontbonden else none

/-- Art. 28 lid 3: haar kind deelt daarin zonder eis van verblijf. -/
@[artikel "28" 3]
def art28_lid3_deelt (k : Medeoptant) (verklaring : Dag) : Bool :=
  art6_lid8_deelt { k with verblijfSindsVerklaring := true } .f verklaring

/-- Art. 29: hoofdverblijf in de voormalige Nederlandse Antillen telt als hoofdverblijf in het Koninkrijk. -/
@[artikel "29"]
def art29_telt (p : Plaats) (voormaligeAntillen : Bool) : Bool := p.koninkrijk || voormaligeAntillen

end Wetgeving.RijkswetNederlanderschap
