import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H09.Raad

/-!
# Aanwijzingsbesluit cameratoezicht openbare plaatsen Nissewaard 2020 – 2025 (CVDR634951)

Besluit van de burgemeester van 17 december 2019 op grond van art. 151c lid 2 Gemeentewet en
APV 2:77. Versie 1 (Gemeenteblad 2019, 318366) geldt vanaf 28 december 2019, versie 2
(Gemeenteblad 2023, 246714) vanaf 8 juni 2023. Versie 2 geldt op 9 februari 2024.
-/

namespace Wetgeving.CameratoezichtNissewaard

/-- De gebieden van art. 1. -/
inductive Gebied where
  /-- Bijlage 1, tek. 99-58-2138: begrensd door de Vierambachtenboezem (watergang), Molenlaan,
  Schenkelweg, Dr. J.M. den Uyllaan, Raadhuislaan, Marrewijklaan, Vredehofplein en de Eerste
  Heulbrugstraat. -/
  | spijkenisseCentrum
  /-- Bijlage 2, tek. 99-58-2137: begrensd door de Akkerdonk, de watergang ten oosten van de
  Westdijk, de Meeldijk en de Akkersweg. -/
  | akkersCentrum
  /-- Bijlage 3, tek. 99-58-2289: begrensd door de Hekelingseweg, Kiwigaard (watergang),
  Rammenasdreef (watergang), Boekweitdreef, Posteleindreef, Mercatorlaan, Hulstrand (watergang)
  en Heemraadlaan. -/
  | metrostationHeemraadlaan
  deriving DecidableEq, Repr

/-- Een aanwijzing van cameragebieden met haar looptijd. -/
structure Aanwijzing where
  gebieden : List Gebied
  looptijd : Looptijd
  deriving DecidableEq, Repr

/-- Versie 1, vervangen op 8 juni 2023. -/
@[artikel "1"]
def art1_versie1 : Aanwijzing :=
  ⟨[.spijkenisseCentrum, .akkersCentrum], ⟨⟨2019, 12, 28⟩, some ⟨2023, 6, 7⟩⟩⟩

/-- Versie 2. Volgens CVDR is deze tekst op 19 september 2024 door een volgende versie
vervangen; art. 2 noemt 31 december 2025 als laatste dag. -/
@[artikel "1"]
def art1_versie2 : Aanwijzing :=
  ⟨[.spijkenisseCentrum, .akkersCentrum, .metrostationHeemraadlaan],
    ⟨⟨2023, 6, 8⟩, some ⟨2024, 9, 18⟩⟩⟩

/-- Art. 2: het besluit geldt tot en met 31 december 2025. -/
@[artikel "2"]
def art2_laatsteDag : Datum := ⟨2025, 12, 31⟩

/-- Koppelpunt voor APV 2:77: is het gebied op datum `op` aangewezen voor cameratoezicht? -/
@[artikel "1"]
def art1_aangewezen (g : Gebied) (op : Datum) : Bool :=
  [art1_versie1, art1_versie2].any (fun a => a.looptijd.geldtOp op && a.gebieden.contains g)

/-- De inzet is voor bepaalde duur (art. 151c lid 2 onder b Gemeentewet; `bepaaldeDuur` in
APV 2:77): het besluit noemt een laatste dag. -/
@[artikel "2"]
def art2_bepaaldeDuur (a : Aanwijzing) : Bool :=
  a.looptijd.totEnMet.isSome && decide (a.looptijd.van.nr ≤ art2_laatsteDag.nr)

/-- Het besluit in de vorm van art. 151c Gemeentewet. De noodzaak is het oordeel van de
burgemeester; de gebieden bestaan uit openbare plaatsen (aanhef van art. 1). -/
def besluit151c (noodzakelijk kenbaar : Bool) : Gemeentewet.Art151c_Besluit where
  verleendBijVerordening := true
  noodzakelijk := noodzakelijk
  gebied := art1_versie2.gebieden.map (fun _ => .openbarePlaatsWom)
  van := art1_versie2.looptijd.van.nr
  tot := art2_laatsteDag.nr + 1
  kenbaar := kenbaar

/-- Het besluit voldoet aan art. 151c Gemeentewet zodra de inzet noodzakelijk is en de camera's
kenbaar zijn. -/
theorem besluit151c_rechtmatig (n k : Bool) : (besluit151c n k).rechtmatig = (n && k) := by
  cases n <;> cases k <;> decide

/-- Op 9 februari 2024 waren alle drie de gebieden aangewezen. -/
theorem art1_februari2024 (g : Gebied) : art1_aangewezen g ⟨2024, 2, 9⟩ = true := by
  cases g <;> decide

/-- Op de peildatum wijst dit besluit niets meer aan: ook de laatste dag van art. 2 is voorbij. -/
theorem art1_peildatum (g : Gebied) :
    art1_aangewezen g peildatum = false ∧ art2_laatsteDag.nr < peildatum.nr := by
  cases g <;> decide

/-- Het metrostation Heemraadlaan is pas sinds 8 juni 2023 aangewezen. -/
example : art1_aangewezen .metrostationHeemraadlaan ⟨2023, 6, 7⟩ = false ∧
    art1_aangewezen .metrostationHeemraadlaan ⟨2023, 6, 8⟩ = true := by decide

/-- De twee versies sluiten op elkaar aan en overlappen niet. -/
theorem art1_versiesSluitenAan :
    art1_versie1.looptijd.totEnMet.map (·.nr + 1) = some art1_versie2.looptijd.van.nr := by decide

end Wetgeving.CameratoezichtNissewaard
