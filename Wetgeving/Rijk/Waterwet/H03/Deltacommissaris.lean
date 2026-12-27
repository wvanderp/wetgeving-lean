import Basis.Kalender
import Basis.Verwijzing

/-!
# Waterwet, hoofdstuk 3: de deltacommissaris (art. 3.6a–3.6e)

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>
-/

namespace Wetgeving.Waterwet

/-- Een aanwijzing tot deltacommissaris (art. 3.6a). -/
@[artikel "3.6a" 2, artikel "3.6a" 3]
structure Aanwijzing where
  begin_ : Dag
  /-- De eerste dag waarop de aanwijzing niet meer geldt. -/
  einde : Dag
  /-- Lid 2: bij koninklijk besluit, in overeenstemming met het gevoelen van de ministerraad. -/
  bijKoninklijkBesluit : Bool := true
  ministerraadStemtIn : Bool := true
  /-- Lid 3: hoe vaak deze persoon al eerder is aangewezen. -/
  eerdereAanwijzingen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 3.6a lid 2 en 3: is de aanwijzing geldig? Hoogstens zeven jaar, en hoogstens één keer opnieuw. -/
@[artikel "3.6a" 2, artikel "3.6a" 3]
def Aanwijzing.geldig (a : Aanwijzing) : Bool :=
  a.bijKoninklijkBesluit && a.ministerraadStemtIn && decide (a.einde ≤ Kalender.jarenLater a.begin_ 7) && decide (a.eerdereAanwijzingen ≤ 1)

/-- Art. 3.6a lid 3: is hij op dag `nu` deltacommissaris? De aanwijzing eindigt ook vanzelf op de dag dat de functie geen deel meer is van zijn werk als ambtenaar. -/
@[artikel "3.6a" 3]
def Aanwijzing.loopt (a : Aanwijzing) (functieVervalt : Option Dag) (nu : Dag) : Bool := a.geldig && decide (a.begin_ ≤ nu) && decide (nu < a.einde) && !functieVervalt.any (· ≤ nu)

/-- **Na twee keer zeven jaar is het klaar.** Een aanwijzing van een dag langer dan zeven jaar geldt niet, en zonder ministerraad kan het ook niet. -/
theorem aanwijzing_grenzen (k m : Bool) (nu : Dag) : let d (j : Nat) := Datum.nr ⟨j, 1, 1⟩
    (Aanwijzing.mk (d 2026) (d 2033) k m 1).geldig = (k && m) ∧ (Aanwijzing.mk (d 2026) (d 2033 + 1) k m 0).geldig = false ∧ (Aanwijzing.mk (d 2026) (d 2033) k m 2).geldig = false ∧
    (Aanwijzing.mk (d 2026) (d 2033) true true 0).loopt none (d 2033) = false ∧ (Aanwijzing.mk (d 2026) (d 2033) true true 0).loopt none (d 2033 - 1) = true ∧ (Aanwijzing.mk (d 2026) (d 2033) true true 0).loopt none (d 2026) = true ∧
    (Aanwijzing.mk (d 2026) (d 2033) true true 0).loopt (some nu) nu = false := by
  refine ⟨?_, ?_, ?_, by decide +kernel, by decide +kernel, by decide +kernel, by simp [Aanwijzing.loopt]⟩ <;> cases k <;> cases m <;> decide +kernel

/-- Een bestuursorgaan in het overleg over het deltaprogramma (art. 3.6d). -/
@[artikel "3.6d" 1, artikel "3.6d" 2]
inductive Overlegpartij where
  | provincie | waterschap | gemeente
  /-- Lid 2: een ander betrokken bestuursorgaan, zoals een veiligheidsregio. -/
  | ander (uitgenodigd : Bool)
  deriving DecidableEq, Repr

/-- Art. 3.6d lid 1 en 2: zit dit betrokken bestuursorgaan aan tafel? -/
@[artikel "3.6d" 1, artikel "3.6d" 2]
def Overlegpartij.neemtDeel : Overlegpartij → Bool
  | .provincie | .waterschap | .gemeente => true
  | .ander uitgenodigd => uitgenodigd

/-- Art. 3.6d lid 3: is besproken wat in ieder geval moet worden besproken? -/
@[artikel "3.6d" 3]
def art3_6d_lid3_volledig (voortgang voorstellenMaatregelen : Bool) : Bool := voortgang && voorstellenMaatregelen

/-- Art. 3.6c: krijgt de deltacommissaris deze gegevens van de ministers? Alleen als hij erom vraagt, voor het deltaprogramma, en als zij wettelijk aan de ministers moeten worden verstrekt. -/
@[artikel "3.6c"]
def art3_6c_krijgt (gevraagd voorDeltaprogramma wettelijkAanMinisters : Bool) : Bool := gevraagd && voorDeltaprogramma && wettelijkAanMinisters

/-- **De deltacommissaris kan een gemeente niet zelf om gegevens dwingen**: hij krijgt alleen wat de ministers al moeten krijgen. Gemeente, provincie en waterschap praten altijd mee, anderen op uitnodiging. -/
theorem overleg_enGegevens (g p v m u : Bool) (o : Overlegpartij) : (art3_6c_krijgt g p false = false) ∧ (art3_6c_krijgt g p true = (g && p)) ∧ (o.neemtDeel = false ↔ o = .ander false) ∧ (Overlegpartij.ander u).neemtDeel = u ∧ art3_6d_lid3_volledig v m = (v && m) := by
  refine ⟨by simp [art3_6c_krijgt], by simp [art3_6c_krijgt], ?_, rfl, rfl⟩
  rcases o with _ | _ | _ | u <;> simp [Overlegpartij.neemtDeel]

/-- Het terrein van een nevenfunctie (art. 3.6e). -/
@[artikel "3.6e"]
inductive Terrein where
  | waterbeheer | natuur | milieu | ruimtelijkeKwaliteit | ander
  deriving DecidableEq, Repr

/-- Art. 3.6e: mag de deltacommissaris op dit terrein een andere functie hebben, in bestuur, ambtenarij of bedrijfsleven? -/
@[artikel "3.6e"]
def Terrein.nevenfunctieMag (t : Terrein) : Bool := t == .ander

/-- Hij mag geen dijkgraaf, natuurbestuurder of milieuadviseur zijn, wel bestuurder van een voetbalclub. -/
theorem nevenfunctie_grens : [Terrein.waterbeheer, .natuur, .milieu, .ruimtelijkeKwaliteit, .ander].map (·.nevenfunctieMag) = [false, false, false, false, true] := by decide

/-- Wat de deltacommissaris op grond van art. 3.6b doet voor het deltaprogramma van een jaar. -/
@[artikel "3.6b"]
structure Taakvervulling where
  voorstelAanMinisters : Bool
  overlegBevorderd : Bool
  voortgangBewaaktEnGerapporteerd : Bool
  deriving DecidableEq, Repr

/-- Art. 3.6b: heeft hij dat jaar alles gedaan? -/
@[artikel "3.6b"]
def Taakvervulling.volledig (t : Taakvervulling) : Bool := t.voorstelAanMinisters && t.overlegBevorderd && t.voortgangBewaaktEnGerapporteerd

/-- Een voorstel doen is niet genoeg: hij moet ook het overleg bevorderen en de voortgang bewaken. -/
theorem taakvervulling_elkeEis (a b c : Bool) : (Taakvervulling.mk a b c).volledig = true ↔ a = true ∧ b = true ∧ c = true := by simp [Taakvervulling.volledig, and_assoc]

end Wetgeving.Waterwet
