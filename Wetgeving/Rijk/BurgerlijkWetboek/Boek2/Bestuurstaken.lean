import Basis.Looptijd
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vereniging

/-!
# Burgerlijk Wetboek Boek 2: één bestuur met uitvoerende en niet uitvoerende bestuurders (art. 2:44a en 2:129a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:44a (vereniging, coöperatie en onderlinge) heeft in de bron de status "nog niet" zonder datum (Stb. 2020, 507). Art. 2:129a (nv) geldt al. De bv kent dezelfde verdeling
in art. 2:239a.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een taak binnen het bestuur. -/
@[artikel "2:129a" 1, artikel "2:129a" 2, artikel "2:44a" 1, artikel "2:44a" 4]
inductive Bestuurstaak where
  /-- "toezicht te houden op de taakuitoefening door bestuurders" -/
  | toezicht
  | voorzitterschap
  /-- "het doen van voordrachten voor benoeming van een bestuurder" -/
  | voordrachtBestuurder
  /-- "het vaststellen van de bezoldiging van uitvoerende bestuurders" -/
  | bezoldigingUitvoerenden
  /-- De opdracht aan de externe accountant, als de algemene vergadering die niet gaf. -/
  | accountantsopdracht
  /-- Elke andere taak, zoals de dagelijkse leiding. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 2:44a lid 1 en 2:129a lid 1: deze taak kan aan een uitvoerende bestuurder worden gegeven. -/
@[artikel "2:129a" 1, artikel "2:44a" 1]
def Bestuurstaak.aanUitvoerende (t : Bestuurstaak) : Bool := !([Bestuurstaak.voorzitterschap, .voordrachtBestuurder, .bezoldigingUitvoerenden].contains t)

/-- Art. 2:44a lid 1 en 2:129a lid 1: de verdeling van taken is geldig: de statuten maken haar mogelijk, er is van beide soorten ten minste één bestuurder, de niet uitvoerende zijn mensen en
houden als groep het toezicht (wie van hen dat doet, zegt de lijst niet), en de uitvoerende krijgen niets wat hun niet kan worden gegeven. -/
@[artikel "2:129a" 1, artikel "2:44a" 1]
def taakverdelingGeldig (inStatuten : Bool) (uitvoerend nietUitvoerend : Nat) (nietUitvoerendenNatuurlijk : Bool) (takenUitvoerend takenNietUitvoerend : List Bestuurstaak) : Bool :=
  inStatuten && decide (1 ≤ uitvoerend ∧ 1 ≤ nietUitvoerend) && nietUitvoerendenNatuurlijk && takenNietUitvoerend.contains .toezicht &&
    takenUitvoerend.all (·.aanUitvoerende)

/-- Art. 2:129a lid 2: een uitvoerende bestuurder beraadslaagt en besluit hierover mee. -/
@[artikel "2:129a" 2]
def art2_129a_lid2_besluitMee : Bestuurstaak → Bool
  | .bezoldigingUitvoerenden | .accountantsopdracht => false
  | _ => true

vereist WetToezichtAccountantsorganisaties art "27" voor art2_129a_lid2_besluitMee omdat "art. 2:129a lid 2: wat een externe accountant is"

/-- Art. 2:129a lid 3 (en 2:44a lid 2 zodra dat geldt, zie `art2_44a_lid2_alleenBesluiten`): een of meer bestuurders kunnen rechtsgeldig alleen besluiten over een zaak die tot hun taak hoort. `bijStatuten`: de statuten zeggen het zelf;
anders moet een regeling krachtens de statuten schriftelijk zijn. -/
@[artikel "2:129a" 3]
def alleenBesluiten (bijStatuten krachtensStatuten schriftelijk hoortBijTaak : Bool) : Bool := (bijStatuten || (krachtensStatuten && schriftelijk)) && hoortBijTaak

/-- **De directeur kan niet de voorzitter zijn die op hem let, en ook niet zijn eigen loon bepalen.** Een bv als niet uitvoerende bestuurder kan niet, en het toezicht blijft bij de
niet uitvoerende bestuurders. Over de accountant praat de directeur niet mee, al kan die taak hem wel worden toebedeeld. -/
theorem art2_129a_scheiding (n : Bool) : taakverdelingGeldig true 1 1 true [.overig] [.toezicht, .voorzitterschap] = true ∧
    taakverdelingGeldig true 1 1 true [.overig, .voorzitterschap] [.toezicht] = false ∧ taakverdelingGeldig true 1 1 true [.overig, .bezoldigingUitvoerenden] [.toezicht] = false ∧
    taakverdelingGeldig true 1 1 true [.voordrachtBestuurder] [.toezicht] = false ∧ taakverdelingGeldig true 1 1 false [.overig] [.toezicht] = false ∧
    taakverdelingGeldig true 1 1 n [.toezicht] [.voorzitterschap] = false ∧ taakverdelingGeldig true 0 2 true [] [.toezicht] = false ∧ taakverdelingGeldig true 2 0 true [] [.toezicht] = false ∧
    Bestuurstaak.accountantsopdracht.aanUitvoerende = true ∧ art2_129a_lid2_besluitMee .accountantsopdracht = false ∧ art2_129a_lid2_besluitMee .bezoldigingUitvoerenden = false ∧
    art2_129a_lid2_besluitMee .voorzitterschap = true := by cases n <;> decide

/-- **Een mondelinge afspraak dat één bestuurder alleen beslist, bindt niet**, tenzij het in de statuten zelf staat. Buiten zijn eigen taak beslist hij nooit alleen. -/
theorem alleenBesluiten_schriftelijk (s : Bool) : alleenBesluiten false true false true = false ∧ alleenBesluiten false true true true = true ∧
    alleenBesluiten true false s true = true ∧ alleenBesluiten true true s false = false := by cases s <;> decide

/-! ## Vereniging, coöperatie en onderlinge (art. 2:44a, nog niet in werking) -/

/-- De dag waarop art. 2:44a en 2:63k in werking treden; `none`: nog niet bepaald. -/
@[artikel "2:44a", artikel "2:63k"]
def art2_44a_inwerking : Option Datum := none

/-- Art. 2:44a geldt op deze dag. -/
@[artikel "2:44a"]
def art2_44a_geldt (op : Datum) : Bool := art2_44a_inwerking.any (·.nr ≤ op.nr)

/-- Art. 2:44a lid 1: de vereniging kan de taken op deze dag zo verdelen. -/
@[artikel "2:44a" 1]
def art2_44a_magVerdelen (op : Datum) (inStatuten : Bool) (uitvoerend nietUitvoerend : Nat) (natuurlijk : Bool) (tu tn : List Bestuurstaak) : Bool :=
  art2_44a_geldt op && taakverdelingGeldig inStatuten uitvoerend nietUitvoerend natuurlijk tu tn

/-- Art. 2:44a lid 2: een bestuurder van een vereniging kan op deze dag alleen besluiten over een zaak die tot zijn taak hoort. -/
@[artikel "2:44a" 2]
def art2_44a_lid2_alleenBesluiten (op : Datum) (bijStatuten krachtensStatuten schriftelijk hoortBijTaak : Bool) : Bool :=
  art2_44a_geldt op && alleenBesluiten bijStatuten krachtensStatuten schriftelijk hoortBijTaak

/-- Art. 2:44a lid 4, zodra het geldt: een uitvoerende bestuurder besluit hierover mee. Anders dan art. 2:129a lid 2 noemt het lid de accountantsopdracht niet. -/
@[artikel "2:44a" 4]
def art2_44a_lid4_besluitMee (t : Bestuurstaak) : Bool := t != .bezoldigingUitvoerenden

/-- Art. 2:134 lid 1, tweede zin (en 2:44a lid 3 zodra dat geldt): het bestuur mag te allen tijde een uitvoerende bestuurder schorsen, naast wie hem benoemde. -/
@[artikel "2:134" 1]
def bestuurKanSchorsen (takenVerdeeld betrokkeneUitvoerend : Bool) : Bool := takenVerdeeld && betrokkeneUitvoerend

/-- Art. 2:44a lid 3: het bestuur van een vereniging kan op deze dag een uitvoerende bestuurder schorsen. -/
@[artikel "2:44a" 3]
def art2_44a_lid3_kanSchorsen (op : Datum) (takenVerdeeld betrokkeneUitvoerend : Bool) : Bool :=
  art2_44a_geldt op && bestuurKanSchorsen takenVerdeeld betrokkeneUitvoerend

/-- **Vandaag kan een vereniging nog geen toezichthouders in het bestuur zetten**, wat de statuten ook zeggen. Een raad van commissarissen kan wel (art. 2:47). Ook
alleen besluiten en schorsen door het bestuur kunnen nog niet op art. 2:44a steunen; bij een nv kan dat al wel. -/
theorem art2_44a_nogNiet (s n k : Bool) (u v : Nat) (tu tn : List Bestuurstaak) : art2_44a_magVerdelen peildatum s u v n tu tn = false ∧
    art2_44a_lid2_alleenBesluiten peildatum true k n true = false ∧ alleenBesluiten true k n true = true ∧
    art2_44a_lid3_kanSchorsen peildatum true true = false ∧ bestuurKanSchorsen true true = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Bij een vereniging mag de directeur straks wel meebeslissen over de accountant, bij een nv niet.** Over zijn loon in geen van beide. Schorsen kan het bestuur alleen een uitvoerende. -/
theorem art2_44a_accountant (t : Bestuurstaak) : (art2_44a_lid4_besluitMee t = art2_129a_lid2_besluitMee t ↔ t ≠ .accountantsopdracht) ∧
    art2_44a_lid4_besluitMee .bezoldigingUitvoerenden = false ∧ bestuurKanSchorsen true false = false ∧ bestuurKanSchorsen true true = true ∧
    bestuurKanSchorsen false true = false := by cases t <;> decide

/-! ## Verbintenissen aan het lidmaatschap (art. 2:34a) -/

/-- Waar een verplichting voor de leden op berust. -/
@[artikel "2:34a"]
inductive GrondLidverplichting where
  | statuten
  /-- Een besluit of reglement van een orgaan dat de statuten daartoe bevoegd maken. -/
  | krachtensStatuten
  /-- Een besluit zonder grondslag in de statuten, of een gewoonte. -/
  | zonderGrondslag
  deriving DecidableEq, Repr

/-- Art. 2:34a: "Verbintenissen kunnen slechts bij of krachtens de statuten aan het lidmaatschap worden verbonden." -/
@[artikel "2:34a"]
def GrondLidverplichting.bindt (g : GrondLidverplichting) : Bool := g != .zonderGrondslag

/-- **De ledenvergadering kan niet zomaar een klusdag verplichten.** Staat de bevoegdheid in de statuten, dan wel; een besluit zonder die grondslag is in strijd met de wet en nietig
(art. 2:14). Voor een coöperatie geldt hetzelfde via art. 2:53a. -/
theorem art2_34a_klusdag (g : GrondLidverplichting) : (Besluitgebreken.geldigheid { materieleStrijdMetWetOfStatuten := !g.bindt } = .nietig ↔ g = .zonderGrondslag) := by
  cases g <;> decide

end Wetgeving.BurgerlijkWetboek
