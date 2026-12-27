import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H13.Jaarrekening
import Wetgeving.Rijk.Provinciewet.H13.Begroting

/-!
# Provinciewet, hoofdstuk XIII: de jaarrekening (art. 201–205)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 201 lid 1–3: komt het stuk van gedeputeerde staten? De accountantsverklaring en het verslag van bevindingen (art. 217) niet. Alles ligt ter inzage; de beraadslaging volgt na twee weken (`beraadslagingToegestaan`). -/
@[artikel "201" 1, artikel "201" 2, artikel "201" 3]
def vanGedeputeerdeStaten : Gemeentewet.Verantwoordingsstuk → Bool
  | .jaarrekening | .jaarverslag | .verslag213a => true
  | .accountantsverklaring | .verslagVanBevindingen => false

/-- Art. 202 lid 2 en 3: de laatste dag voor het voorstel voor een indemniteitsbesluit: twee maanden nadat gedeputeerde staten het standpunt van provinciale staten ontvingen. -/
@[artikel "202" 2, artikel "202" 3]
def indemniteitsvoorstelUiterlijk (j : Gemeentewet.Jaarrekeningbehandeling) : Option Dag := j.bezwaar.bind (AlgemeneTermijnenwet.einddag · (.maanden 2))

/-- Art. 202 lid 1 en 4: mogen provinciale staten de jaarrekening op deze dag vaststellen? In het jaar na het begrotingsjaar, en niet voordat zij over een liggend voorstel voor een indemniteitsbesluit hebben besloten. -/
@[artikel "202" 1, artikel "202" 4]
def magVaststellen (j : Gemeentewet.Jaarrekeningbehandeling) (dag : Datum) : Bool :=
  dag.jaar == j.boekjaar + 1 && match j.indemniteitsvoorstel with
    | none => true
    | some _ => j.besluitOverVoorstel.any (· ≤ dag.nr)

/-- Art. 203: de vaststelling ontlast de leden van gedeputeerde staten voor het verantwoorde beheer, behalve bij onregelmatigheden die later in rechte blijken. -/
@[artikel "203"]
def art203_ontlast (vastgesteld inJaarrekeningVerantwoord laterInRechteGeblekenOnregelmatig : Bool) : Bool := vastgesteld && inJaarrekeningVerantwoord && !laterInRechteGeblekenOnregelmatig

/-- Art. 204: op tijd aan de minister gezonden: binnen twee weken na de vaststelling, en in elk geval vóór 15 juli van het jaar na het begrotingsjaar. -/
@[artikel "204"]
def art204_tijdig (boekjaar : Nat) (vaststelling inzending : Dag) : Bool :=
  decide (vaststelling ≤ inzending) && decide (inzending ≤ vaststelling + weken 2) && decide (inzending < Datum.nr ⟨boekjaar + 1, 7, 15⟩)

/-- Het lid van art. 204 waar art. 207 lid 2 onder b naar verwijst. -/
@[artikel "207" 2]
def art207_verwijstNaarLid : Nat := 1

/-- Het aantal leden van art. 204. -/
@[artikel "204"]
def art204_aantalLeden : Nat := 0

/-- **Art. 207 lid 2 onder b verwijst naar een lid dat niet bestaat**: "artikel 204, eerste lid", terwijl art. 204 geen leden heeft. In art. 203 Gemeentewet staat dezelfde fout. -/
@[verkeerdeVerwijzing in "207" lid 2 onder "b", staat "204" lid 1, bedoeld "204"]
theorem art207_lidBestaatNiet : art204_aantalLeden < art207_verwijstNaarLid := by decide

/-- 14 juli is op tijd, 15 juli niet, en twee weken na de vaststelling is de uiterste grens. Vaststellen mag tot en met 31 december, maar na 14 juli is inzenden altijd te laat. -/
theorem art204_grenzen : let d (m g : Nat) := Datum.nr ⟨2026, m, g⟩
    art204_tijdig 2025 (d 7 10) (d 7 14) = true ∧ art204_tijdig 2025 (d 7 10) (d 7 15) = false ∧ art204_tijdig 2025 (d 6 1) (d 6 15) = true ∧ art204_tijdig 2025 (d 6 1) (d 6 16) = false ∧ art204_tijdig 2025 (d 6 2) (d 6 1) = false ∧
    magVaststellen { boekjaar := 2025 } ⟨2026, 12, 31⟩ = true ∧ magVaststellen { boekjaar := 2025 } ⟨2027, 1, 1⟩ = false := by decide +kernel

/-- Art. 205: stelt de minister de jaarrekening of het indemniteitsbesluit vast? Als provinciale staten dat niet of niet naar behoren doen. -/
@[artikel "205"]
def art205_doorMinister (statenStelderVast naarBehoren : Bool) : Bool := !statenStelderVast || !naarBehoren

end Wetgeving.Provinciewet
