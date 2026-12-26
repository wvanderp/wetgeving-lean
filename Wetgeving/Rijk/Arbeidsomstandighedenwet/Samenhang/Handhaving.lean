import Wetgeving.Rijk.Arbeidsomstandighedenwet.H07.Overtredingen
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# Samenhang: boete, straf en de Wet op de economische delicten

Deze wet kent twee sporen: een bestuurlijke boete (art. 33 en 34) en strafrecht. Wat strafbaar is, staat niet hier maar in art. 1 onder 1° van de Wet op de economische delicten. Art. 33 lid 3 moet
voorkomen dat beide sporen voor hetzelfde feit openstaan.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open WetEconomischeDelicten (Nummer Strafmaximum art6_maximum)

/-- Een bepaling van deze wet als voorschrift in de Wet op de economische delicten. `aangewezen`: een algemene maatregel van bestuur wijst haar aan als strafbaar feit (art. 6 lid 3 en 16 lid 11). -/
def alsDelict (artikel : Nummer) (lid : Option Nat := none) (aangewezen : Bool := false) : WetEconomischeDelicten.Voorschrift :=
  { wet := .arbeidsomstandighedenwet, artikel, lid
    vervuld := if aangewezen then ["voor zover aangewezen als strafbare feiten", "tweede volzin, voor zover aangewezen als strafbare feiten"] else ["eerste volzin"] }

/-- Is het niet naleven strafbaar? -/
def strafbaar (artikel : Nummer) (lid : Option Nat := none) (aangewezen : Bool := false) : Bool := !(alsDelict artikel lid aangewezen).categorieen.isEmpty

/-- Art. 33 lid 3: kan er een boete komen? Niet voor een strafbaar feit, behalve voor art. 6 lid 1 en de feiten van art. 6 lid 3. -/
@[artikel "33" 3]
def boeteMogelijk (artikel : Nummer) (lid : Option Nat := none) (onder : Option Char := none) (aangewezenAlsOvertreding : Bool := false) (aangewezenAlsStrafbaar : Bool := false) : Bool :=
  beboetbaar artikel lid onder aangewezenAlsOvertreding && (!strafbaar artikel lid aangewezenAlsStrafbaar || (artikel == nr!"6" && lid == some 1))

/-- **Alleen bij zware ongevallen zijn beide sporen open.** Wie geen maatregelen tegen een zwaar ongeval neemt (art. 6 lid 1), kan een boete krijgen of worden vervolgd; daarom staat juist dat artikel als uitzondering
in art. 33 lid 3. Bij alle andere plichten uit hoofdstuk 2 tot en met 4 bestaat er hoogstens één spoor. -/
theorem tweeSporen : verplichtingen.filter (fun (a, l) => strafbaar a l) = [(nr!"6", some 1)] ∧ boeteMogelijk nr!"6" (some 1) = true ∧
    verplichtingen.filter (fun (a, l) => beboetbaar a l && !boeteMogelijk a l) = [] := by decide +kernel

/-- **Een bevel negeren is een misdrijf en geen boete waard**: op doorwerken na stillegging (art. 28 lid 6 en 28a lid 6) en op het in gevaar brengen van werknemers (art. 32) staat hoogstens zes jaar gevangenis of een boete van
de vijfde categorie. Zonder opzet is het een overtreding met hoogstens een jaar hechtenis. -/
theorem bevelNegeren_straf (a : Nummer × Option Nat) (h : a ∈ [(nr!"28", some 6), (nr!"28a", some 6), (nr!"32", none)]) (g : Bool) :
    art6_maximum (alsDelict a.1 a.2) true g false = some ⟨.gevangenisstraf, 72, .vijfde⟩ ∧ art6_maximum (alsDelict a.1 a.2) false g false = some ⟨.hechtenis, 12, .vierde⟩ ∧
      boeteMogelijk a.1 a.2 = false := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> cases g <;> decide +kernel

/-- **Een geldboete van de strafrechter en een bestuurlijke boete hebben voor een mens hetzelfde plafond**, behalve bij zware ongevallen: daar kan de minister tien keer zo hoog gaan als de strafrechter bij opzet (zonder de
verhogingen van art. 6 lid 1 Wet op de economische delicten). -/
theorem plafond_vergeleken : (art6_maximum (alsDelict nr!"32") true false false).map (WetboekVanStrafrecht.art23_lid4_bedrag ·.geldboete) = some (maximumBoete false) ∧
    (art6_maximum (alsDelict nr!"6" (some 1)) true false false).map (fun s => 10 * WetboekVanStrafrecht.art23_lid4_bedrag s.geldboete) = some (maximumBoete true) := by decide +kernel

/-- **Regels uit het besluit zijn strafbaar of beboetbaar, al naargelang het besluit ze aanwijst** (art. 16 lid 10 en 11). Wijst het ze voor allebei aan, dan wint het strafrecht en vervalt de boete. -/
theorem besluitregel_strafrechtWint : boeteMogelijk nr!"16" (some 10) none true false = true ∧ boeteMogelijk nr!"16" (some 10) none true true = false ∧
    boeteMogelijk nr!"16" (some 10) none false false = false ∧ strafbaar nr!"16" (some 10) true = true := by decide +kernel

/-- Doet een werkgever iets wat art. 32 verbiedt, dan is dat altijd strafbaar; ontbreekt een van de drie eisen, dan rest hoogstens de boete voor de onderliggende bepaling. -/
theorem gevaarzetting_strafbaar (g : Gevaarzetting) (h : g.verboden = true) (o : Bool) : g.inStrijdMetWet = true ∧ ((alsDelict nr!"32").feitsoort o).isSome = true := by
  refine ⟨((gevaarzetting_drieEisen _ _ _).1 h).1, ?_⟩
  cases o <;> decide +kernel

end Wetgeving.Arbeidsomstandighedenwet
