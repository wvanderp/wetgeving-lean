import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vereniging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Begunstigden

/-!
# Samenhang: wat een fusie (art. 2:309 en 2:311 BW) elders in het Burgerlijk Wetboek betekent

Art. 3:80 lid 2 noemt fusie een verkrijging onder algemene titel. Art. 2:34 lid 2 laat een lidmaatschap meegaan, art. 2:18 lid 6 het beklemde vermogen van een
omgezette stichting, en art. 4:56 lid 1 een making aan een rechtspersoon die in een ander opging.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Fusie is verkrijging onder algemene titel: er blijft geen goed en geen schuld achter.** Alles van elke partij is daarna van de verkrijger, en wie verdwijnt heeft
niets meer (art. 2:309, 2:311 lid 1 en 3:80 lid 2). -/
theorem fusie_algemeneTitel (f : Fusie) (vermogen : Nat → List String) (p : Fusiepartij) (hp : p ∈ f.partijen) :
    Verkrijgingswijze.fusie.algemeneTitel = true ∧ (∀ x ∈ vermogen p.nummer, x ∈ f.vermogenNa vermogen f.verkrijger.nummer) ∧ (p ∈ f.verdwijnend → f.vermogenNa vermogen p.nummer = []) := by
  refine ⟨rfl, fun x hx => ?_, fun hv => ?_⟩
  · simp only [Fusie.vermogenNa, beq_self_eq_true, ite_true, List.mem_flatMap]
    exact ⟨p, hp, hx⟩
  · have hn : (p.nummer == f.verkrijger.nummer) = false := by simpa [Fusie.verdwijnend, hp] using hv
    have hm : f.partijen.any (·.nummer == p.nummer) = true := List.any_eq_true.2 ⟨p, hp, by simp⟩
    simp [Fusie.vermogenNa, hn, hm]

/-- **Was de verdwenen bv lid van een vereniging, dan is de verkrijger dat nu, tenzij de statuten van die vereniging anders bepalen** (art. 2:34 lid 2). `statuten`: wat zij daarover zeggen, als zij dat doen. De verkrijger zelf houdt zijn eigen lidmaatschap gewoon; zijn bestaan
eindigt niet (art. 2:311 lid 1). -/
theorem fusie_lidmaatschap (f : Fusie) (p : Fusiepartij) (hp : p ∈ f.partijen) (statuten : Option (Option Nat)) :
    art2_34_overgang (.fusieOfSplitsing (f.verdwijnend.contains p)) f.verkrijger.nummer statuten =
      statuten.getD (if p.nummer = f.verkrijger.nummer then none else some f.verkrijger.nummer) := by
  by_cases h : p.nummer = f.verkrijger.nummer <;> simp [art2_34_overgang, Fusie.verdwijnend, hp, h]

/-- Art. 2:18 lid 6, tweede zin: bij deze fusie gaat beklemd vermogen over op de verkrijger: een verdwijnende partij was eerder zelf een stichting die zich omzette. Beklemd is alleen dat vermogen met zijn
vruchten ("voor zover"), niet de rest. `omzetting`: de eerdere omzetting van elke partij, als die er was. Vermogen dat een partij zelf al door een eerdere fusie beklemd
verkreeg, telt deze regel niet mee. -/
@[artikel "2:18" 6]
def Fusie.beklemdVermogenGaatOver (f : Fusie) (omzetting : Nat → Option OmzettingRechtspersoon) : Bool :=
  f.verdwijnend.any fun p => (omzetting p.nummer).any (·.vermogenBeklemd false)

/-- **Verdwijnt een omgezette stichting in een fusie, dan blijft haar geld voor haar doel bestemd, en een fusie met gewone rechtspersonen maakt niets beklemd.** Het gaat om een verkrijgende bv die zelf nooit stichting was. Neemt zij
een omgezette stichting over, dan mag zij dat vermogen alleen met toestemming van de rechter anders besteden (art. 2:18 lid 6). Was geen van de verdwenen partijen een omgezette stichting, dan komt er door deze fusie geen beklemd vermogen bij.
Dit zegt niets over een verkrijger die zelf een omgezette stichting is, en ook niet over een verdwenen bv die eerder door een andere fusie beklemd vermogen kreeg: dat blijft beklemd, maar deze regel ziet het niet. -/
theorem fusie_beklemdVermogen (f : Fusie) (omzetting : Nat → Option OmzettingRechtspersoon) (b : Bool) :
    let verkrijger : OmzettingRechtspersoon := { oud := .beslotenVennootschap, nieuw := .beslotenVennootschap }
    let beklemd := verkrijger.vermogenBeklemd (f.beklemdVermogenGaatOver omzetting)
    (∀ p ∈ f.verdwijnend, ∀ o, omzetting p.nummer = some o → o.oud = .stichting → o.vormNa ≠ .stichting →
      beklemd = true ∧ (art2_18_lid6_besteding beklemd b true false).2 = false ∧ (art2_18_lid6_besteding beklemd b true true).2 = true) ∧
    ((∀ p ∈ f.verdwijnend, ∀ o, omzetting p.nummer = some o → o.oud ≠ .stichting) → beklemd = false ∧ (art2_18_lid6_besteding beklemd b true false).2 = true) := by
  refine ⟨fun p hp o ho hs hn => ?_, fun h => ?_⟩
  · have : f.beklemdVermogenGaatOver omzetting = true := List.any_eq_true.2 ⟨p, hp, by simp [ho, OmzettingRechtspersoon.vermogenBeklemd, hs, hn]⟩
    simp [this, OmzettingRechtspersoon.vermogenBeklemd, art2_18_lid6_besteding]
  · have : f.beklemdVermogenGaatOver omzetting = false := by
      simp only [Fusie.beklemdVermogenGaatOver, List.any_eq_false]
      intro p hp
      cases ho : omzetting p.nummer with
      | none => simp
      | some o => simp [OmzettingRechtspersoon.vermogenBeklemd, h p hp o ho]
    simp [this, OmzettingRechtspersoon.vermogenBeklemd, art2_18_lid6_besteding]

/-- **Liet oma geld na aan een asiel dat in een ander asiel is opgegaan, dan krijgt dat andere asiel het.** Het asiel dat verdween bestaat niet meer, maar via de verkrijger
van de fusie kan er toch een recht aan de making worden ontleend (art. 4:56 lid 1). `naam`: de naam van elke rechtspersoon. -/
theorem fusie_making (f : Fusie) (naam : Nat → String) (p : Fusiepartij) (hp : p ∈ f.verdwijnend) (making : Nat) :
    let opvolging := if f.verdwijnend.contains p then some (Rechtsopvolging.fusie (naam f.verkrijger.nummer)) else none
    (Bevoordeelde.rechtspersoon false opvolging).kanKrijgen = true ∧ opvolging.map (·.verdeling making) = some [(naam f.verkrijger.nummer, making)] := by
  simp [hp, Bevoordeelde.kanKrijgen, Rechtsopvolging.verdeling]

end Wetgeving.BurgerlijkWetboek
