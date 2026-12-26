import Wetgeving.Rijk.Gemeentewet.H13.Jaarrekening
import Wetgeving.Rijk.Waterschapswet.H14.Begroting

/-!
# Waterschapswet, hoofdstuk XIV § 2: de jaarrekening (art. 103–107a)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Art. 103 lid 1–3: komt het stuk van het dagelijks bestuur? De accountantsverklaring en het verslag van bevindingen (art. 109) niet. Alles ligt ter inzage; de beraadslaging volgt na twee weken (`beraadslagingToegestaan`). -/
@[artikel "103" 1, artikel "103" 2, artikel "103" 3]
def vanDagelijksBestuur : Gemeentewet.Verantwoordingsstuk → Bool
  | .jaarrekening | .jaarverslag | .verslag213a => true
  | .accountantsverklaring | .verslagVanBevindingen => false

/-- Art. 104 lid 2 en 3: de laatste dag voor het voorstel voor een indemniteitsbesluit: twee maanden nadat het dagelijks bestuur het standpunt van het algemeen bestuur ontving. -/
@[artikel "104" 2, artikel "104" 3]
def indemniteitsvoorstelUiterlijk (j : Gemeentewet.Jaarrekeningbehandeling) : Option Dag := j.bezwaar.bind (AlgemeneTermijnenwet.einddag · (.maanden 2))

/-- Art. 104 lid 1 en 4: mag het algemeen bestuur de jaarrekening op deze dag vaststellen? In het jaar na het begrotingsjaar, en niet voordat het over een liggend voorstel voor een indemniteitsbesluit heeft besloten. -/
@[artikel "104" 1, artikel "104" 4]
def magVaststellen (j : Gemeentewet.Jaarrekeningbehandeling) (dag : Datum) : Bool := dag.jaar == j.boekjaar + 1 && (j.indemniteitsvoorstel.isNone || j.besluitOverVoorstel.any (· ≤ dag.nr))

/-- Art. 105: stemmen leden van het dagelijks bestuur mee over dit lid van art. 104? Niet over vaststelling, bezwaar en indemniteit. -/
@[artikel "105"]
def art105_dagelijksBestuurStemtMee (lidVanArt104 : Nat) : Bool := ![1, 2, 4].contains lidVanArt104

/-- Art. 105 met 38b: een stemming over de jaarrekening: de leden van het dagelijks bestuur onthouden zich en tellen niet mee voor de geldigheid. -/
@[artikel "105", artikel "38b" 1]
def stemmingJaarrekening (leden dagelijksBestuurders voor tegen : Nat) : Gemeentewet.Stemming := { leden := leden, zitting := leden, onthouden := dagelijksBestuurders, voor := voor, tegen := tegen }

/-- **Wie bestuurde, keurt zijn eigen rekening niet goed.** In een gemeente zit de wethouder niet in de raad; hier moet de wet het verbieden. Van dertig leden met vijf bestuurders zijn er dertien stemmen nodig om geldig te stemmen. -/
theorem art105_eigenRekening : [1, 2, 3, 4].map art105_dagelijksBestuurStemtMee = [false, false, true, false] ∧ beslissingGenomen (stemmingJaarrekening 30 5 13 0) = true ∧ beslissingGenomen (stemmingJaarrekening 30 5 12 0) = false ∧ beslissingGenomen (stemmingJaarrekening 30 0 13 0) = false := by decide

/-- Art. 106: de vaststelling ontlast de leden van het dagelijks bestuur voor het verantwoorde beheer, behalve bij onregelmatigheden die later in rechte blijken. -/
@[artikel "106"]
def art106_ontlast (vastgesteld inJaarrekeningVerantwoord laterInRechteGeblekenOnregelmatig : Bool) : Bool := vastgesteld && inJaarrekeningVerantwoord && !laterInRechteGeblekenOnregelmatig

/-- Art. 107: op tijd aan gedeputeerde staten gezonden: binnen twee weken na de vaststelling, en in elk geval vóór 15 juli van het jaar na het begrotingsjaar. -/
@[artikel "107"]
def art107_tijdig (boekjaar : Nat) (vaststelling inzending : Dag) : Bool := decide (vaststelling ≤ inzending) && decide (inzending ≤ vaststelling + weken 2) && decide (inzending < Datum.nr ⟨boekjaar + 1, 7, 15⟩)

/-- Art. 107a: stellen gedeputeerde staten de jaarrekening of het indemniteitsbesluit vast? Als het algemeen bestuur dat niet of niet naar behoren doet. -/
@[artikel "107a"]
def art107a_doorGedeputeerdeStaten (bestuurStelderVast naarBehoren : Bool) : Bool := !(bestuurStelderVast && naarBehoren)

/-- 14 juli is op tijd, 15 juli niet; twee weken na de vaststelling is de uiterste grens. Doet het algemeen bestuur niets, dan doet de provincie het. -/
theorem jaarrekening_grenzen (v n o : Bool) : let d (m g : Nat) := Datum.nr ⟨2026, m, g⟩
    art107_tijdig 2025 (d 7 10) (d 7 14) = true ∧ art107_tijdig 2025 (d 7 10) (d 7 15) = false ∧ art107_tijdig 2025 (d 6 1) (d 6 15) = true ∧ art107_tijdig 2025 (d 6 1) (d 6 16) = false ∧ art107_tijdig 2025 (d 6 2) (d 6 1) = false ∧
    magVaststellen { boekjaar := 2025 } ⟨2026, 12, 31⟩ = true ∧ magVaststellen { boekjaar := 2025 } ⟨2027, 1, 1⟩ = false ∧ magVaststellen { boekjaar := 2025, indemniteitsvoorstel := some (d 5 1) } ⟨2026, 6, 1⟩ = false ∧
    magVaststellen { boekjaar := 2025, indemniteitsvoorstel := some (d 5 1), besluitOverVoorstel := some (d 6 1) } ⟨2026, 6, 1⟩ = true ∧ indemniteitsvoorstelUiterlijk { boekjaar := 2025, bezwaar := some (d 4 1) } = some (d 6 1) ∧
    art107a_doorGedeputeerdeStaten v n = (!v || !n) ∧ art106_ontlast v n o = (v && n && !o) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, rfl⟩
  cases v <;> cases n <;> rfl

end Wetgeving.Waterschapswet
