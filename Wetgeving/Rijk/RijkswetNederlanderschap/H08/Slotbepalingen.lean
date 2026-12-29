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

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Een jaar na de scheiding, en dan met terugwerkende kracht.** Zij trouwde in 1980 en scheidde op 1 maart 2025. Op 1 maart 2026 kan zij het nog verklaren, een dag later niet, tenzij zij pas later van de ontbinding
hoorde. Een huwelijk van na 1 januari 1985 telt niet. -/
theorem art28_eenJaar : let v : GehuwdeVrouw := { huwelijk := Datum.nr ⟨1980, 5, 1⟩, ontbonden := Datum.nr ⟨2025, 3, 1⟩, kennis := Datum.nr ⟨2025, 3, 1⟩, verklaring := Datum.nr ⟨2026, 3, 1⟩ }
    art28_lid1_nederlanderVanaf v true = some (Datum.nr ⟨2025, 3, 1⟩) ∧ art28_lid1_nederlanderVanaf { v with verklaring := Datum.nr ⟨2026, 3, 2⟩ } true = none ∧
      art28_lid1_nederlanderVanaf { v with verklaring := Datum.nr ⟨2026, 3, 2⟩, kennis := Datum.nr ⟨2025, 4, 1⟩ } true = some (Datum.nr ⟨2025, 3, 1⟩) ∧
      art28_lid1_nederlanderVanaf { v with huwelijk := Datum.nr ⟨1985, 1, 1⟩ } true = none ∧ art28_lid1_nederlanderVanaf v false = none := by decide +kernel

/-- Haar kind deelt onder dezelfde voorwaarden als dat van een oud-Nederlander: het hoeft hier niet te wonen (art. 26 lid 3). -/
theorem art28_lid3_alsArt26 (k : Medeoptant) (d : Dag) : art28_lid3_deelt k d = art26_lid3_deelt k d ∧ art28_lid3_deelt k d = art28_lid3_deelt { k with verblijfSindsVerklaring := false } d := ⟨rfl, rfl⟩

/-- **Jaren op Curaçao van voor 2010 tellen mee**, ook al bestaat het land waar zij zijn doorgebracht niet meer. Jaren elders niet. -/
theorem art29_voormaligeAntillen (p : Plaats) : art29_telt p true = true ∧ art29_telt p false = p.koninkrijk ∧ art29_telt .elders false = false := by cases p <;> decide

/-- Wie op 1 januari 1985 Nederlander was, bleef dat. Wie het de dag ervoor verloor, niet. -/
theorem art25_opDeDag : let b : Bezit := [{ vanaf := Datum.nr ⟨1950, 1, 1⟩ }]
    art25_nederlander b = true ∧ art25_nederlander (b.verlies (Datum.nr ⟨1984, 12, 31⟩)) = false ∧ art25_nederlander (b.verlies (Datum.nr ⟨1985, 1, 2⟩)) = true := by decide +kernel

/-- Al op de dag van de ontbinding kan zij de verklaring afleggen, en niet eerder. -/
theorem art28_vanafOntbinding : let v : GehuwdeVrouw := { huwelijk := Datum.nr ⟨1980, 5, 1⟩, ontbonden := Datum.nr ⟨2025, 3, 1⟩, kennis := Datum.nr ⟨2025, 3, 1⟩, verklaring := Datum.nr ⟨2025, 3, 1⟩ }
    art28_lid1_nederlanderVanaf v true = some (Datum.nr ⟨2025, 3, 1⟩) ∧ art28_lid1_nederlanderVanaf { v with verklaring := Datum.nr ⟨2025, 2, 28⟩ } true = none := by decide +kernel

end Wetgeving.RijkswetNederlanderschap
