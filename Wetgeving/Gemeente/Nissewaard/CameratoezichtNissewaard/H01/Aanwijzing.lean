import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H09.Raad

/-!
# Aanwijzingsbesluiten cameratoezicht openbare plaatsen Nissewaard

Besluiten van de burgemeester op grond van art. 151c lid 2 Gemeentewet en APV 2:77:

* 2020–2025 (CVDR634951): versie 1 vanaf 28 december 2019 (Gemeenteblad 2019, 318366), versie 2 vanaf 8 juni 2023
  (Gemeenteblad 2023, 246714) en versie 3 vanaf 19 september 2024 (Gemeenteblad 2024, 394880);
* 2026–2028 (CVDR750287/1): besluit van 11 december 2025, vanaf 1 januari 2026 (Gemeenteblad 2025, 549133).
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
  /-- Bijlage 4, tek. 99-58-2303: het metro- en busstation Spijkenisse Centrum; zie `station_grenzen`. -/
  | stationSpijkenisseCentrum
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

/-- Versie 2, vervangen op 19 september 2024. -/
@[artikel "1"]
def art1_versie2 : Aanwijzing :=
  ⟨[.spijkenisseCentrum, .akkersCentrum, .metrostationHeemraadlaan],
    ⟨⟨2023, 6, 8⟩, some ⟨2024, 9, 18⟩⟩⟩

/-- Art. 2 van het besluit voor 2020–2025: het geldt tot en met 31 december 2025. -/
@[artikel "2"]
def art2_laatsteDag : Datum := ⟨2025, 12, 31⟩

/-- Versie 3: ook het metro- en busstation Spijkenisse Centrum. -/
@[artikel "1"]
def art1_versie3 : Aanwijzing :=
  ⟨[.spijkenisseCentrum, .akkersCentrum, .metrostationHeemraadlaan, .stationSpijkenisseCentrum],
    ⟨⟨2024, 9, 19⟩, some art2_laatsteDag⟩⟩

/-- Het besluit voor 2026–2028. Art. 1 noemt dezelfde vier gebieden; volgens art. 2 vervalt het met ingang van 1 januari
2029. -/
@[artikel "1", artikel "2"]
def art1_besluit2026 : Aanwijzing :=
  ⟨[.spijkenisseCentrum, .akkersCentrum, .metrostationHeemraadlaan, .stationSpijkenisseCentrum],
    ⟨⟨2026, 1, 1⟩, some ⟨2028, 12, 31⟩⟩⟩

/-- Alle aanwijzingen, op volgorde. -/
def besluiten : List Aanwijzing := [art1_versie1, art1_versie2, art1_versie3, art1_besluit2026]

/-- De straten rond het metro- en busstation, zoals versie 3 en het besluit voor 2026 ze noemen. -/
@[artikel "1"]
def station_grenzen (besluit2026 : Bool) : List String :=
  ["Ruwaard van Puttenweg", "Schoutstraat", if besluit2026 then "J.P. Bliekstraat" else "P.J. Bliekstraat", "Centrumlaan"]

/-- Koppelpunt voor APV 2:77: is het gebied op datum `op` aangewezen voor cameratoezicht? -/
@[artikel "1"]
def art1_aangewezen (g : Gebied) (op : Datum) : Bool :=
  besluiten.any (fun a => a.looptijd.geldtOp op && a.gebieden.contains g)

/-- De inzet is voor bepaalde duur (art. 151c lid 2 onder b Gemeentewet; `bepaaldeDuur` in
APV 2:77): het besluit noemt een laatste dag, die niet voor de eerste ligt. -/
@[artikel "2"]
def art2_bepaaldeDuur (a : Aanwijzing) : Bool :=
  a.looptijd.totEnMet.any fun e => decide (a.looptijd.van.nr ≤ e.nr)

/-- Een aanwijzing in de vorm van art. 151c Gemeentewet. De noodzaak is het oordeel van de
burgemeester; de gebieden bestaan uit openbare plaatsen (aanhef van art. 1). Zonder laatste dag is er geen duur. -/
def besluit151c (a : Aanwijzing) (noodzakelijk kenbaar : Bool) : Gemeentewet.Art151c_Besluit where
  verleendBijVerordening := true
  noodzakelijk := noodzakelijk
  gebied := a.gebieden.map (fun _ => .openbarePlaatsWom)
  van := a.looptijd.van.nr
  tot := match a.looptijd.totEnMet with
    | some e => e.nr + 1
    | none => a.looptijd.van.nr
  kenbaar := kenbaar

/-- Een aanwijzing voldoet aan art. 151c Gemeentewet als zij een gebied en een bepaalde duur noemt, de inzet noodzakelijk is en
de camera's kenbaar zijn. Een langste duur kent het artikel niet. -/
theorem besluit151c_rechtmatig (a : Aanwijzing) (n k : Bool) :
    (besluit151c a n k).rechtmatig = (n && !a.gebieden.isEmpty && art2_bepaaldeDuur a && k) := by
  have h : ((a.gebieden.map fun _ => Gemeentewet.Art151c_Plaats.openbarePlaatsWom).all
      Gemeentewet.art151c_lid7_beeldenToegestaan) = true := by
    simp [Gemeentewet.art151c_lid7_beeldenToegestaan]
  unfold Gemeentewet.Art151c_Besluit.rechtmatig besluit151c art2_bepaaldeDuur
  rw [h]
  cases a.looptijd.totEnMet <;> simp [Nat.lt_succ_iff]

/-- Alle vier de aanwijzingen noemen een gebied en een bepaalde duur. -/
theorem besluiten_bepaaldeDuur :
    besluiten.all (fun a => !a.gebieden.isEmpty && art2_bepaaldeDuur a) = true := by decide

/-- De periode waarin de burgemeester de camera's gebruikt (art. 151c lid 3 Gemeentewet). Het besluit voor 2026 is genomen na het
driehoeksoverleg; dat iemand de beelden rechtstreeks bekijkt, is een feit. -/
def periode2026 (rechtstreeksBekeken : Bool) : Gemeentewet.Art151c_Periode where
  van := art1_besluit2026.looptijd.van.nr
  tot := (⟨2029, 1, 1⟩ : Datum).nr
  overleg := [.burgemeester, .officierVanJustitie, .hoofdTerritoriaalOnderdeel]
  rechtstreeksBekeken := rechtstreeksBekeken

/-- **Sinds 1 januari 2026 mogen de camera's draaien, tot en met 31 december 2028.** Daarvoor moet de inzet nodig zijn, moeten de
camera's zichtbaar zijn aangekondigd en moet iemand meekijken. -/
theorem gebruik2026 (n k r : Bool) (d : Dag) :
    (besluit151c art1_besluit2026 n k).magGebruikenOp (periode2026 r) d =
      (n && k && r && decide ((⟨2026, 1, 1⟩ : Datum).nr ≤ d) && decide (d ≤ (⟨2028, 12, 31⟩ : Datum).nr)) := by
  have hr := besluit151c_rechtmatig art1_besluit2026 n k
  have e : (⟨2029, 1, 1⟩ : Datum).nr = (⟨2028, 12, 31⟩ : Datum).nr + 1 := by decide
  have hg : (!art1_besluit2026.gebieden.isEmpty && art2_bepaaldeDuur art1_besluit2026) = true := by decide
  have ho : Politiewet2012.art13_driehoeksoverleg (periode2026 r).overleg = true := by decide +revert
  simp only [Gemeentewet.Art151c_Besluit.magGebruikenOp, hr, ho]
  simp only [besluit151c, periode2026, art1_besluit2026, e, Nat.lt_succ_iff] at hg ⊢
  simp only [Bool.and_eq_true] at hg
  rw [hg.1, hg.2]
  by_cases h1 : (⟨2026, 1, 1⟩ : Datum).nr ≤ d <;> by_cases h2 : d ≤ (⟨2028, 12, 31⟩ : Datum).nr <;>
    cases n <;> cases k <;> cases r <;> simp [h1, h2]

/-- Op 9 februari 2024 waren drie gebieden aangewezen; het station Spijkenisse Centrum nog niet. -/
theorem art1_februari2024 (g : Gebied) :
    art1_aangewezen g ⟨2024, 2, 9⟩ = (g != .stationSpijkenisseCentrum) := by
  cases g <;> decide

/-- Op de peildatum zijn alle vier de gebieden aangewezen, en dat blijft zo tot en met 2028. -/
theorem art1_peildatum (g : Gebied) :
    art1_aangewezen g peildatum = true ∧ art1_aangewezen g ⟨2028, 12, 31⟩ = true ∧
      art1_aangewezen g ⟨2029, 1, 1⟩ = false := by
  cases g <;> decide

/-- Het metrostation Heemraadlaan is pas sinds 8 juni 2023 aangewezen, het station Spijkenisse Centrum sinds 19 september 2024. -/
theorem art1_nieuweGebieden :
    art1_aangewezen .metrostationHeemraadlaan ⟨2023, 6, 7⟩ = false ∧
    art1_aangewezen .metrostationHeemraadlaan ⟨2023, 6, 8⟩ = true ∧
    art1_aangewezen .stationSpijkenisseCentrum ⟨2024, 9, 18⟩ = false ∧
    art1_aangewezen .stationSpijkenisseCentrum ⟨2024, 9, 19⟩ = true := by decide

/-- De aanwijzingen sluiten op elkaar aan: elke begint op de dag na de laatste van de vorige. -/
theorem art1_sluitenAan :
    (besluiten.zip besluiten.tail).all
      (fun (a, b) => a.looptijd.totEnMet.any fun e => e.nr + 1 == b.looptijd.van.nr) = true := by decide

/-- **Bevinding.** Het besluit voor 2026 noemt een "J.P. Bliekstraat"; versie 3 en het voerverbod op hetzelfde station schrijven
"P.J. Bliekstraat". De andere drie straten zijn gelijk. -/
theorem station_verschrijving :
    (station_grenzen true).filter (!(station_grenzen false).contains ·) = ["J.P. Bliekstraat"] ∧
    (station_grenzen false).filter (!(station_grenzen true).contains ·) = ["P.J. Bliekstraat"] := by decide

end Wetgeving.CameratoezichtNissewaard
