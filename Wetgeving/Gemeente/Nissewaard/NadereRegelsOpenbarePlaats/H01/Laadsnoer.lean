import Basis.Verwijzing
import Basis.Looptijd

/-!
# Nadere regels voorwerpen op of aan de openbare plaats (APV 2:10 leden 4 en 5)

Op 9 februari 2024 is voor Nissewaard geen geldende regeling gevonden. Wel gevonden:

* Aanwijzingsbesluit en nadere regels opladen elektrische auto's, Gemeenteblad 2016, 15569:
  vervallen op 1 januari 2018 (art. 3 lid 1). Hieronder uitgewerkt.
* Nadere regels van 13 mei 2025, Gemeenteblad 2025, 215105, en van 28 oktober 2025,
  CVDR746286/1: gelden pas na de onderzoeksdatum.
-/

namespace Wetgeving.NadereRegelsOpenbarePlaats

/-- APV 2:10 lid 5: nadere regels voor terrassen, uitstallingen, bouwobjecten, containers,
reclameborden, plantenbakken en banken. Eerste gevonden regeling: bekendgemaakt 21 mei 2025. -/
def lid5_nadereRegels : Vindstatus := .pasLater "Gemeenteblad 2025, 215105" ⟨2025, 5, 22⟩

/-- APV 2:10 lid 4 onder g: aangewezen voorwerpen. Alleen het laadsnoerbesluit is gevonden. -/
def lid4g_aanwijzing : Vindstatus := .vervallen "Gemeenteblad 2016, 15569" ⟨2017, 12, 31⟩

/-- Voor geen van beide is een besluit bekend dat op de onderzoeksdatum geldt. `nadereRegels` en
`aanwijzingen` in `Wetgeving.APVNissewaard2020.H2.Art2_10_Situatie` zijn daarom invoer. -/
theorem geenRegelsBekend : lid5_nadereRegels.bekend = false ∧ lid4g_aanwijzing.bekend = false ∧
    lid5_nadereRegels.klopt = true ∧ lid4g_aanwijzing.klopt = true := by decide

/-! ## Het laadsnoerbesluit van 2016 -/

/-- Art. 3 lid 1: in werking de dag na bekendmaking (10 februari 2016), van kracht tot 1 januari
2018. -/
@[artikel "3" 1]
def art3_looptijd : Looptijd := ⟨⟨2016, 2, 11⟩, some ⟨2017, 12, 31⟩⟩

/-- Een laadsnoer over de openbare weg. -/
structure Laadsnoer where
  /-- De eigenaar van de auto heeft een eigen parkeergelegenheid bij de woning. -/
  eigenParkeergelegenheid : Bool
  /-- Het openbare parkeervak grenst direct aan het trottoir. -/
  vakGrenstAanTrottoir : Bool
  kabelInGoedeStaat : Bool
  inRechteLijn : Bool
  lengteCm : Nat
  afgedektMetMatOfGoot : Bool
  /-- Wordt er nog geladen? Zo niet, dan moeten kabel en mat zijn opgeruimd (lid 2). -/
  laadt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1 en 2: vergunningvrij onder de regels a–e en lid 2. -/
@[artikel "1"]
def art1_art2_vergunningvrij (s : Laadsnoer) (op : Datum) : Bool :=
  art3_looptijd.geldtOp op && !s.eigenParkeergelegenheid && s.vakGrenstAanTrottoir &&
    s.kabelInGoedeStaat && s.inRechteLijn && decide (s.lengteCm ≤ 1000) &&
    s.afgedektMetMatOfGoot && s.laadt

/-- In 2017 mocht het zo; op de peildatum geeft het besluit geen vrijstelling meer. -/
example : let s : Laadsnoer := ⟨false, true, true, true, 1000, true, true⟩
    art1_art2_vergunningvrij s ⟨2017, 6, 1⟩ = true ∧
      art1_art2_vergunningvrij s peildatum = false := by decide

theorem art3_vervallenOpPeildatum (s : Laadsnoer) :
    art1_art2_vergunningvrij s peildatum = false := by
  have h : art3_looptijd.geldtOp peildatum = false := by decide
  simp [art1_art2_vergunningvrij, h]

end Wetgeving.NadereRegelsOpenbarePlaats
