import Wetgeving.Rijk.Gemeentewet.H01.Begripsbepalingen
import Wetgeving.Rijk.Provinciewet.H01.Provinciebestuur

/-!
# Provinciewet, Titel I: begripsbepalingen (art. 1–3 en 5) en de citeertitel (art. 297)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Artikel 4 is vervallen.
-/

namespace Wetgeving.Provinciewet

/-- Art. 1 lid 1: het aantal inwoners is dat volgens de cijfers van het CBS "per 1 januari". -/
@[artikel "1" 1]
def art1_lid1_telt (i : Gemeentewet.Inwonertal) : Bool := i.per.maand == 1 && i.per.dag == 1

/-- Art. 1 lid 2, eerste zin: voor art. 8 geldt 1 januari van het jaar vóór het verkiezingsjaar. -/
@[artikel "1" 2]
def art1_lid2_peildatum (verkiezing : Datum) : Datum := ⟨verkiezing.jaar - 1, 1, 1⟩

/-- Art. 1 lid 2, tweede zin: "de eerste dag van de vierde maand voorafgaande aan de maand van kandidaatstelling". -/
@[artikel "1" 2]
def art1_lid2_latere (kandidaatstelling : Datum) : Datum :=
  if 4 < kandidaatstelling.maand then ⟨kandidaatstelling.jaar, kandidaatstelling.maand - 4, 1⟩
  else ⟨kandidaatstelling.jaar - 1, kandidaatstelling.maand + 8, 1⟩

/-- Art. 1 lid 2: het inwonertal voor art. 8. Het CBS "kan" op schriftelijk verzoek van provinciale staten een later cijfer vaststellen, als
aannemelijk is dat een grens van art. 8 is overschreden. -/
@[artikel "1" 2]
def art1_lid2_inwonertal (opPeildatum : Nat) (verzoekVanStaten grensAannemelijkOverschreden : Bool) (later : Option Nat) : Nat :=
  if verzoekVanStaten && grensAannemelijkOverschreden then later.getD opPeildatum else opPeildatum

/-- Art. 3: het vermoeden uit de basisregistratie personen: wie met een adres in een gemeente is ingeschreven, woont "behoudens bewijs van het
tegendeel" in de provincie waarin die gemeente ligt. `G`: gemeenten, `P`: provincies. `tegenbewijs`: de provincie waar iemand werkelijk blijkt te
wonen, of `some none` als dat in geen provincie is. -/
@[artikel "3"]
def art3_woonplaats {G P : Type} (provincieVan : G → P) (inschrijving : Option (WetBasisregistratiePersonen.Persoonslijststatus × G))
    (tegenbewijs : Option (Option P)) : Option P :=
  match tegenbewijs with
  | some w => w
  | none => inschrijving.bind fun (s, g) =>
      if WetBasisregistratiePersonen.art1_1_f_ingezetene s then some (provincieVan g) else none

/-- Art. 2: ingezetenen zijn "zij die hun werkelijke woonplaats in de provincie hebben". -/
@[artikel "2"]
def art2_ingezetene {P : Type} [DecidableEq P] (werkelijkeWoonplaats : Option P) (provincie : P) : Bool :=
  werkelijkeWoonplaats == some provincie

/-- **Wie binnen de provincie verhuist, blijft ingezetene van de provincie**, ook al is hij dat niet meer van zijn gemeente. Blijkt hij in een andere
provincie te wonen, dan telt de inschrijving niet. -/
theorem art3_verhuizing {G P : Type} [DecidableEq P] (provincieVan : G → P) (s : WetBasisregistratiePersonen.Persoonslijststatus) (g h : G)
    (p : P) (hp : provincieVan g = provincieVan h) (hn : p ≠ provincieVan g) :
    art3_woonplaats provincieVan (some (s, g)) none = art3_woonplaats provincieVan (some (s, h)) none ∧
      art2_ingezetene (art3_woonplaats provincieVan (some (s, g)) (some (some p))) (provincieVan g) = false := by
  simp [art3_woonplaats, art2_ingezetene, hp, hp ▸ hn]

/-- **Tegenbewijs gaat altijd voor de inschrijving**, ook als alleen vaststaat dat iemand in geen enkele provincie woont, bijvoorbeeld omdat hij is geëmigreerd: dan is hij nergens ingezetene. -/
theorem art3_tegenbewijs {G P : Type} [DecidableEq P] (provincieVan : G → P) (i : Option (WetBasisregistratiePersonen.Persoonslijststatus × G)) (w : Option P) (p : P) :
    art3_woonplaats provincieVan i (some w) = w ∧ art2_ingezetene (art3_woonplaats provincieVan i (some none)) p = false := by
  refine ⟨rfl, by simp [art3_woonplaats, art2_ingezetene]⟩

/-- Art. 5 onder a: het provinciebestuur is "ieder bevoegd orgaan van de provincie": niet alleen de drie van art. 6. -/
@[artikel "5"]
inductive Provinciebestuur where
  | orgaan (o : Orgaan)
  /-- Een ander orgaan met een bevoegdheid, zoals een bestuurscommissie (art. 81), de rekenkamer of een kamer van gedeputeerde staten (art. 171). -/
  | ander (bevoegd : Bool)
  deriving DecidableEq, Repr

@[inherit_doc Provinciebestuur, artikel "5"]
def art5_a_provinciebestuur : Provinciebestuur → Bool
  | .orgaan _ => true
  | .ander b => b

/-- Een bestuurscommissie hoort bij het provinciebestuur zodra zij een bevoegdheid heeft, een adviescommissie niet. -/
theorem art5_a_commissie (o : Orgaan) : art5_a_provinciebestuur (.orgaan o) = true ∧ art5_a_provinciebestuur (.ander true) = true ∧
    art5_a_provinciebestuur (.ander false) = false := ⟨rfl, rfl, rfl⟩

/-- Art. 5 onder b: "Onze Minister" is hier die van BZK; "Onze Minister wie het aangaat" kan een andere zijn. -/
@[artikel "5"]
abbrev Minister := Gemeentewet.Minister

/-- Art. 297: "Deze wet kan worden aangehaald als: Provinciewet." -/
@[artikel "297"]
def art297_citeertitel : String := "Provinciewet"

end Wetgeving.Provinciewet
