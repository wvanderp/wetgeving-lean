import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Intrekking
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Prostitutie
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Artikellijst

/-!
# APV Nissewaard, hoofdstuk 3: verbanden tussen de artikelen

Stellingen over losse regels. Geen ander bestand hangt hiervan af.
-/

namespace Wetgeving.APVNissewaard2020.H3

open Wetgeving
open Wetgeving.APVNissewaard2020

/-- Het nummer zoals de artikellijst van hoofdstuk 6 het schrijft. -/
def nummerVan (a : H6.ArtId) : ArtNr := ⟨a.hoofdstuk, a.nummer, a.suffix.ctorIdx⟩

/-- **De twee tabellen over hoofdstuk 3 zijn het eens**: elk geldend artikel uit de artikellijst (`H6.artikelen`) heeft in `opbouw` evenveel leden.
Een artikel zonder genummerde leden telt daar als één lid. -/
theorem opbouw_volgtArtikellijst :
    ((H6.vanHoofdstuk 3).filter (·.status == .geldend)).all (fun x =>
      (opbouw (nummerVan x.id)).map List.length == some (max 1 x.leden.length)) = true := by
  decide +kernel

/-- Hoofdstuk 3 telt 89 onderdelen met een letter en 4 met een cijfer, geteld in de tekst van versie 9. -/
theorem opbouw_telling :
    let leden := ((H6.vanHoofdstuk 3).filterMap (opbouw <| nummerVan ·.id)).flatten
    (leden.map List.length).sum = 89 ∧ (leden.map List.sum).sum = 4 := by
  decide +kernel

/-- Art. 3:9 verwijst in lid 1 zestien keer (onder c zes, onder e negen, onder g één) en in lid 2 één keer; 3:10 één keer. -/
theorem art3_verwijzingen_uit3_9En3_10 :
    [p3 9 (lid := some 1), p3 9 (lid := some 2), p3 10].map (fun v =>
      (art3_verwijzingen.filter fun w => w.van.art == v.art && w.van.lid == v.lid).length) = [16, 1, 1] := by
  decide +kernel

/-- **Voor alles wat 3:1 uitschakelt, komen maar drie artikelen in de plaats**: 3:3, 3:9 en 3:7. -/
theorem art3_1_drieVervangers :
    (art3_1_nietVanToepassing.filterMap art3_1_vervanger).eraseDups = [⟨3, 3, 0⟩, ⟨3, 9, 0⟩, ⟨3, 7, 0⟩] := by
  decide +kernel

/-- **Zolang de maxima van 3:5 niet zijn vastgesteld, kan niemand worden geweigerd omdat zij bereikt zijn** (3:7 lid 1 onder j), hoeveel bedrijven er
ook zijn. Een maximum van nul sluit elk seksbedrijf met een inrichting of met prostitutie uit. -/
theorem art3_5_zonderMaximum (s : art3_5_Stand) (k : art3_5_Soort) :
    art3_5_maximaVastgesteld ⟨none, none⟩ = false ∧ art3_5_maximumBereikt ⟨none, none⟩ s k = false ∧
    art3_5_maximaVastgesteld ⟨some 0, none⟩ = false ∧ art3_5_maximaVastgesteld ⟨some 0, some 0⟩ = true ∧
    art3_5_maximumBereikt ⟨some 0, some 0⟩ s k = (k.heeftInrichting || k.prostitutie) := by
  simp [art3_5_maximaVastgesteld, art3_5_maximumBereikt]

/-- **Een klant thuis overtreedt 3:21 lid 2 niet**, en een klant op straat wel: zonder openbare of voor publiek toegankelijke plaats is er geen
overtreding. -/
theorem art3_21_lid2_thuis (vs : Vergunningenregister) (t : Dag) (p : H1.Plaats) :
    (¬ H1.art1_1_openbarePlaats p → art3_21_lid2_overtreding vs t { gebruiktDiensten := true, plaats := p, opOfAanPlaats := true } = false) ∧
    (H1.art1_1_openbarePlaats p → art3_21_lid2_overtreding vs t { gebruiktDiensten := true, plaats := p, opOfAanPlaats := true } = true) := by
  constructor <;> intro h <;> simp [art3_21_lid2_overtreding, h]

/-- **Een vergunning die ten onrechte is verleend, moet weg** (3:9 lid 1 onder b), om welke reden zij ook onrechtmatig was; voor raamprostitutie is
zij dat altijd (3:5 lid 3). -/
theorem art3_9_lid1_b_elkeReden (f : art3_9_Feiten) :
    (f.anderszinsOnrechtmatigVerleend = true → art3_9_lid1_b f = true) ∧
    (art3_5_lid3_verleenbaar f.vergunning.gegevens.activiteit = false → art3_9_lid1_b f = true) := by
  constructor <;> intro h <;> simp [art3_9_lid1_b, h]

/-- **Een brave beheerder redt een exploitant niet**: elke grond van 3:7 lid 1 die zonder beheerder geldt, geldt ook met een beheerder erbij, wie dat
ook is. Eén van beiden is genoeg. -/
theorem art3_7_lid1_beheerderHelptNiet (s : art3_7_Situatie) (o : art3_7_lid1_Onderdeel) (b : Option Persoon)
    (h : art3_7_lid1_geldt { s with beheerder := none } o = true) : art3_7_lid1_geldt { s with beheerder := b } o = true := by
  cases o <;> first
    | exact h
    | (simp only [art3_7_lid1_geldt, art3_7_Situatie.personen, Option.toList_none, List.any_cons, List.any_nil, Bool.or_false] at h ⊢
       rw [h]; rfl)

/-- **Een oude veroordeling kan bij de aanvraag nog tellen en bij de intrekking niet meer**: lid 3 telt dan terug vanaf de intrekking. Een maand
detentie schuift het einde een maand op (lid 4). -/
theorem art3_7_lid3_verjaartTussentijds :
    let veroordeling := (⟨2020, 3, 2⟩ : Datum).nr
    let aanvraag := (⟨2025, 2, 3⟩ : Datum).nr
    let intrekking := (⟨2025, 3, 3⟩ : Datum).nr
    art3_7_binnenVijfJaar (art3_7_lid3_peildatum aanvraag none) veroordeling 0 = true ∧
    art3_7_binnenVijfJaar (art3_7_lid3_peildatum aanvraag (some intrekking)) veroordeling 0 = false ∧
    art3_7_binnenVijfJaar (art3_7_lid3_peildatum aanvraag (some intrekking)) veroordeling 30 = true := by
  decide +kernel

/-- **Een gewijzigd bedrijfsplan telt pas mee als het bevoegde orgaan het goedkeurt én het aan 3:15 voldoet**: goedkeuring maakt een slecht plan
niet goed. -/
theorem art3_15_lid4_goedkeuringAlleenNietGenoeg (plan : art3_15_Bedrijfsplan) :
    art3_15_lid4_wijzigingOnderdeel plan false = false ∧
    (art3_15_planVoldoet (some plan) = false → art3_15_lid4_wijzigingOnderdeel plan true = false) := by
  simp [art3_15_lid4_wijzigingOnderdeel]

/-- **Vraagt het college om ontbrekende stukken, dan schuift de beslistermijn van 3:3 op.** Twaalf weken na 8 januari 2024 is tweede paasdag, dus 2 april. Vraagt
het college op 15 januari om stukken en komen die op 25 januari, dan telt de tijd vanaf de dag erna niet mee: negen dagen, dus 10 april. Op 1 april is er
nog geen termijn verstreken. -/
theorem art3_3_lid3_wachtenOpStukken :
    let ontvangen := (⟨2024, 1, 8⟩ : Datum).nr
    let uiterste (o : List Awb.Opschorting) (d : Datum) :=
      art3_3_lid3_uitersteBeslisdatumMetOpschorting ontvangen art3_3_geenVerlenging o d.nr
    uiterste [] ⟨2024, 5, 1⟩ = some (⟨2024, 4, 2⟩ : Datum).nr ∧ uiterste [] ⟨2024, 4, 1⟩ = none ∧
    art3_3_lid3_uitersteBeslisdatum ontvangen = (⟨2024, 4, 2⟩ : Datum).nr ∧
    uiterste [.aanvulling (ontvangen + 7) (some (ontvangen + 17))] ⟨2024, 5, 1⟩ = some (⟨2024, 4, 10⟩ : Datum).nr := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H3
