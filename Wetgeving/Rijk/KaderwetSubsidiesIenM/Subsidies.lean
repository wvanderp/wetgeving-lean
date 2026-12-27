import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidies
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Subsidievaststelling

/-!
# Kaderwet subsidies I en M, art. 2, 4 lid 2 en 6: afwijkingen van de Awb

Bron: BWBR0032789, toestand van 1 januari 2024.
<https://wetten.overheid.nl/BWBR0032789/2024-01-01>

De Waterwet verklaart art. 2 en 4 tot en met 7 van toepassing op de subsidies uit het deltafonds (art. 7.22d lid 3 en 7.23 lid 3 van die wet).
-/

namespace Wetgeving.KaderwetSubsidiesIenM

/-- Art. 2: geldt titel 4.2 Awb? Ook als het voorschrift alleen subsidie geeft aan publiekrechtelijke rechtspersonen, zoals waterschappen. `opGrondVanArt4`: de subsidie berust op een algemene maatregel van bestuur of ministeriële regeling van art. 4. -/
@[artikel "2"]
def art2_titel4_2_geldt (a : Awb.Art4_21_Aanspraak) (opGrondVanArt4 : Bool) : Bool :=
  Awb.titel4_2_geldt (if opGrondVanArt4 then { a with alleenPubliekrechtelijkeRechtspersonen := false } else a)

/-- **Een subsidieregeling alleen voor overheden valt buiten de Awb, behalve via deze wet.** Voor het overige verandert art. 2 niets. -/
theorem art2_overheden (a : Awb.Art4_21_Aanspraak) (h : a.alleenPubliekrechtelijkeRechtspersonen = true) :
    Awb.titel4_2_geldt a = false ∧ art2_titel4_2_geldt a false = false ∧ art2_titel4_2_geldt a true = ((Awb.art4_21_lid1_subsidie a || a.bekostigingOnderwijsOfOnderzoek) && !a.belastingOfPremie) := by
  simp [art2_titel4_2_geldt, Awb.titel4_2_geldt, Awb.art4_21_lid1_subsidie, h]

/-- Art. 4 lid 2: moet de regeling een subsidieplafond en een wijze van verdelen hebben? Tenzij de minister van Financiën met het achterwege laten instemt. -/
@[artikel "4" 2]
def art4_lid2_plafondNodig (financienStemtIn : Bool) : Bool := !financienStemtIn

/-- Art. 6 lid 1, 3 en 4: kan de vaststelling op dag `nu` worden ingetrokken? Bij strijd met een verdrag altijd: de vijf jaar van art. 4:49 lid 3 Awb gelden dan niet. -/
@[artikel "6" 1, artikel "6" 4]
def art6_magIntrekken (strijdMetVerdrag : Bool) (v : Awb.Subsidievaststelling) (g : Option Awb.Art4_49_Grond) (nu : Dag) : Bool := strijdMetVerdrag || Awb.art4_49_magIntrekken v g nu

/-- Art. 6 lid 1, 2 en 4: kan te veel betaalde subsidie op dag `nu` worden teruggevorderd? Bij strijd met een verdrag ook na de vijf jaar van art. 4:57 lid 4 Awb. -/
@[artikel "6" 1, artikel "6" 4]
def art6_magTerugvorderen (strijdMetVerdrag : Bool) (betaald verschuldigd : Nat) (vastgesteld : Dag) (schending : Option Dag) (nu : Dag) : Bool :=
  if strijdMetVerdrag then decide (verschuldigd < betaald) else Awb.art4_57_magTerugvorderen betaald verschuldigd vastgesteld schending nu

/-- **Verboden staatssteun kan het Rijk ook na vijf jaar nog terughalen.** Zonder strijd met een verdrag gelden de grenzen van de Awb. -/
theorem art6_zonderTermijn (v : Awb.Subsidievaststelling) (g : Option Awb.Art4_49_Grond) (b s : Nat) (d nu : Dag) (x : Option Dag) (f : Bool) :
    art6_magIntrekken true v g nu = true ∧ art6_magIntrekken false v g nu = Awb.art4_49_magIntrekken v g nu ∧ art6_magTerugvorderen true b s d x nu = decide (s < b) ∧
    art6_magTerugvorderen false b s d x nu = Awb.art4_57_magTerugvorderen b s d x nu ∧ (Awb.art4_57_lid4_laatsteDag d x < nu → Awb.art4_57_magTerugvorderen b s d x nu = false) ∧ art4_lid2_plafondNodig f = !f := by
  refine ⟨by simp [art6_magIntrekken], by simp [art6_magIntrekken], by simp [art6_magTerugvorderen], by simp [art6_magTerugvorderen], fun h => ?_, rfl⟩
  have : ¬ nu ≤ Awb.art4_57_lid4_laatsteDag d x := Nat.not_le.2 h
  simp [Awb.art4_57_magTerugvorderen, this]

end Wetgeving.KaderwetSubsidiesIenM
