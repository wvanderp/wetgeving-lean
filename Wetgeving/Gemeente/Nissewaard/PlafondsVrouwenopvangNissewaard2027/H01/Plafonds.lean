import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidies

/-!
# Besluit subsidieplafonds 2027, Subsidieregeling Vrouwenopvang Nissewaard 2025

Bron: CVDR775325, versie 1, geldig vanaf 25 december 2026. <https://lokaleregelgeving.overheid.nl/CVDR775325/1>

De subsidieregeling zelf en de Algemene subsidieverordening Nissewaard 2022 staan niet in Lean.
-/

namespace Wetgeving.PlafondsVrouwenopvangNissewaard2027

/-- De artikelen van de subsidieregeling waarvoor een plafond geldt. -/
@[artikel "1"]
inductive Onderdeel where
  /-- Art. 2.3 van de subsidieregeling. -/
  | artikel2_3
  /-- Art. 3.3 van de subsidieregeling. -/
  | artikel3_3
  deriving DecidableEq, Repr

/-- Art. 1: het plafond voor 2027, in hele euro's. -/
@[artikel "1" 1, artikel "1" 2]
def art1_bedrag : Onderdeel → Nat
  | .artikel2_3 => 1658582
  | .artikel3_3 => 81976

/-- Art. 2: in werking op de dag na bekendmaking in het Gemeenteblad. Het register noemt 25 december 2026. -/
@[artikel "2"]
def art2_inWerking : Datum := ⟨2026, 12, 25⟩

/-- Art. 1 en 2 als plafond in de zin van art. 4:22 Awb, voor het kalenderjaar 2027. `verdeling`: of de wijze van verdelen is bepaald en
vermeld; het besluit zelf zegt daar niets over. -/
@[artikel "1"]
def art1_plafond (o : Onderdeel) (verdeling : Bool) : Awb.Subsidieplafond where
  bedrag := art1_bedrag o
  begin_ := Datum.nr ⟨2027, 1, 1⟩
  eind := Datum.nr ⟨2027, 12, 31⟩
  bijOfKrachtensVoorschrift := true
  bekendgemaakt := art2_inWerking.nr - 1
  verdelingBepaald := verdeling
  verdelingVermeld := verdeling

/-- **Dit plafond is op tijd bekendgemaakt**, op 24 december 2026, een week voor het begin van het jaar (art. 4:27 lid 1 Awb). Of het in orde
is, hangt alleen nog af van de verdeling (art. 4:26 Awb). -/
theorem art1_opTijd (o : Onderdeel) (v : Bool) : (art1_plafond o v).inOrde = v := by cases o <;> cases v <;> decide +kernel

/-- Daarom werkt het tegen elke aanvraag, ook een vroege. -/
theorem art1_werktAltijd (o : Onderdeel) (v : Bool) (ingediend : Dag) :
    Awb.art4_27_werktTegenAanvraag (art1_plafond o v).begin_ (art1_plafond o v).bekendgemaakt ingediend ⟨false, false, false⟩ = true := by
  have h : (art1_plafond o v).bekendgemaakt < (art1_plafond o v).begin_ := by cases o <;> cases v <;> decide +kernel
  simp [Awb.art4_27_werktTegenAanvraag, h]

/-- Samen is er € 1.740.558, waarvan nog geen twintigste voor het tweede onderdeel. -/
theorem art1_samen : art1_bedrag .artikel2_3 + art1_bedrag .artikel3_3 = 1740558 ∧ 20 * art1_bedrag .artikel3_3 < 1740558 := by decide

end Wetgeving.PlafondsVrouwenopvangNissewaard2027
