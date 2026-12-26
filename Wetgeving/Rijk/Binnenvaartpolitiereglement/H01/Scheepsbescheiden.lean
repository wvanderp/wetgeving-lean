import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen

/-!
# Binnenvaartpolitiereglement, art. 1.10, 1.10a en bijlage 13: scheepsbescheiden

Bron en keuzes: zie `Begrippen`. Deze regels gelden sinds 17 juni 2026 (Stb. 2026, 143). Welke bescheiden aan boord horen, staat in bijlage 13; of een
schip ze nodig heeft, bepalen andere regelingen, zoals de Binnenvaartwet en het ADN. Dat laatste is hier invoer.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-- Bijlage 13, voorlaatste kolom: mag een elektronisch exemplaar? -/
inductive Elektronisch where
  | nietToegestaan
  | toegestaan
  /-- Alleen voor een deel van de stukken in deze rij. -/
  | deels
  deriving DecidableEq, Repr

/-- Bijlage 13: de scheepsbescheiden en andere documenten, met hun nummer. -/
def bijlage13 : List (String × Elektronisch) :=
  [-- 1. Vaartuigen: certificaat van onderzoek, verklaring Rijnvaart, meetbrief.
   ("1.1", .nietToegestaan), ("1.2", .toegestaan), ("1.3", .nietToegestaan),
   -- 2. Bemanning. 2.1.1a: kwalificatiecertificaat schipper; 2.1.1b: onder meer het klein vaarbewijs; 2.1.2: dienstboekje; 2.2: vaartijdenboek;
   -- 2.3: verklaring over het vaartijdenboek; 2.4: radarvergunning; 2.5: marifoonbedieningscertificaat; 2.6: veiligheidspersoneel, alleen
   -- elektronisch voor de deskundige voor de passagiersvaart; 2.7: verklaringen voor het bunkeren van LNG.
   ("2.1.1a", .toegestaan), ("2.1.1b", .nietToegestaan), ("2.1.2", .nietToegestaan), ("2.2", .nietToegestaan), ("2.3", .toegestaan),
   ("2.4", .toegestaan), ("2.5", .nietToegestaan), ("2.6", .deels), ("2.7", .toegestaan),
   -- 3. Vaargebieden: verklaring over de bouwwerkzaamheden.
   ("3.1", .toegestaan),
   -- 4. Navigatie- en informatieapparatuur: radar, bochtaanwijzer, Inland AIS, tachograaf, frequentieruimte.
   ("4.1", .toegestaan), ("4.2", .toegestaan), ("4.3", .toegestaan), ("4.4", .toegestaan), ("4.5", .toegestaan),
   -- 5. Uitrusting. 5.4: de typegoedkeuring van de motoren.
   ("5.1", .toegestaan), ("5.2", .toegestaan), ("5.3", .toegestaan), ("5.4", .toegestaan), ("5.5", .toegestaan), ("5.6", .toegestaan),
   ("5.7", .toegestaan), ("5.8", .toegestaan), ("5.9", .toegestaan), ("5.10", .toegestaan), ("5.11", .toegestaan), ("5.12", .toegestaan),
   ("5.13", .toegestaan),
   -- 6. Lading en afvalstoffen: ADN-bescheiden, containerstabiliteit, olie-afgifteboekje, bunkerverklaring, losverklaring.
   ("6.1", .deels), ("6.2", .toegestaan), ("6.3", .nietToegestaan), ("6.4", .toegestaan), ("6.5", .toegestaan)]

/-- Geen nummer komt twee keer voor. -/
theorem bijlage13_uniek : (bijlage13.map (·.1)).eraseDups.length = bijlage13.length := by decide

/-- Hoe een stuk aan boord is. -/
inductive Exemplaar where
  | papier
  /-- Op ieder moment te raadplegen, in het formaat van bijlage 13. -/
  | elektronisch
  deriving DecidableEq, Repr

/-- Art. 1.10 lid 2: deze vorm volstaat. `inToegestaanDeel`: het stuk hoort bij het deel van rij 2.6 of 6.1 dat elektronisch mag. Een stuk dat niet
in bijlage 13 staat, valt niet onder lid 2. -/
@[artikel "1.10" 2]
def art1_10_lid2_vormVolstaat (nr : String) (e : Exemplaar) (inToegestaanDeel : Bool := false) : Bool :=
  match e with
  | .papier => true
  | .elektronisch =>
    match bijlage13.lookup nr with
    | some .toegestaan => true
    | some .deels => inToegestaanDeel
    | some .nietToegestaan | none => false

/-- Art. 1.10a: feiten over het schip waardoor stukken niet aan boord hoeven te zijn. -/
@[artikel "1.10a"]
structure Art1_10a_Feiten where
  /-- Lid 1: een duwbak met een plaat die voldoet (zie `art1_10a_lid1_plaatVoldoet`). -/
  duwbakMetPlaat : Bool := false
  /-- Lid 1, slot: op de plaat staat ook het nummer van de typegoedkeuring van de motoren. -/
  plaatMetTypegoedkeuring : Bool := false
  /-- Lid 3: bestemd voor bouwwerkzaamheden, zonder stuurhut of zonder woning. -/
  bouwschipZonderStuurhutOfWoning : Bool := false
  /-- Lid 4: een sleep- of duwboot uitsluitend in havens, een duwbak, een overheidsvaartuig, of een pleziervaartuig zonder bemanning. -/
  geenVaartijdenboek : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.10a lid 1, 3 en 4: dit stuk hoeft niet aan boord te zijn. De eigenaar van de duwbak bewaart de stukken; bij een bouwschip liggen zij in de
nabijheid. -/
@[artikel "1.10a"]
def art1_10a_nietAanBoord (nr : String) (f : Art1_10a_Feiten) : Bool :=
  (["1.1", "1.2", "1.3"].contains nr && (f.duwbakMetPlaat || f.bouwschipZonderStuurhutOfWoning)) ||
    (nr == "5.4" && f.duwbakMetPlaat && f.plaatMetTypegoedkeuring) || (nr == "2.2" && f.geenVaartijdenboek)

/-- Art. 1.10 lid 1 en 2 en art. 1.10a: de voorgeschreven stukken zijn aan boord. `voorgeschreven`: de stukken die de bijzondere bepalingen voor dit
schip eisen; `aanwezig`: de stukken die er zijn. -/
@[artikel "1.10" 1]
def art1_10_nageleefd (voorgeschreven : List String) (aanwezig : List (String × Exemplaar)) (f : Art1_10a_Feiten := {}) : Bool :=
  voorgeschreven.all fun nr => !(bijlage13.map (·.1)).contains nr || art1_10a_nietAanBoord nr f ||
    aanwezig.any fun (n, e) => n == nr && art1_10_lid2_vormVolstaat n e

/-- **Het klein vaarbewijs moet op papier of als pasje mee; het kwalificatiecertificaat van een beroepsschipper mag op een scherm.** -/
theorem art1_10_vaarbewijsOpScherm :
    art1_10_nageleefd ["2.1.1b"] [("2.1.1b", .elektronisch)] = false ∧ art1_10_nageleefd ["2.1.1b"] [("2.1.1b", .papier)] = true ∧
      art1_10_nageleefd ["2.1.1a"] [("2.1.1a", .elektronisch)] = true := by decide

/-- **Een bak met een plaat hoeft geen certificaat aan boord te hebben, wel de papieren van zijn lading.** -/
theorem art1_10a_duwbak :
    art1_10_nageleefd ["1.1", "1.3"] [] { duwbakMetPlaat := true } = true ∧
      art1_10_nageleefd ["1.1", "1.3", "6.1"] [] { duwbakMetPlaat := true, plaatMetTypegoedkeuring := true } = false := by decide

/-- **Wie niets uit bijlage 13 nodig heeft, hoeft niets te laten zien.** Tot 17 juni 2026 noemde art. 1.10 ook het handboek voor de radiocommunicatie,
het certificaat voor de navigatielantaarns en het registratiebewijs van een snelle motorboot; die staan niet in bijlage 13. -/
theorem art1_10_buitenBijlage13 (l : List String) (a : List (String × Exemplaar)) (f : Art1_10a_Feiten)
    (h : ∀ nr ∈ l, (bijlage13.map (·.1)).contains nr = false) : art1_10_nageleefd l a f = true := by
  simp only [art1_10_nageleefd, List.all_eq_true]
  intro nr hn
  simp only [h nr hn, Bool.not_false, Bool.true_or]

/-- Art. 1.10a lid 1: de metalen plaat op een duwbak. -/
@[artikel "1.10a" 1]
structure Art1_10a_Plaat where
  /-- In millimeters. -/
  letterhoogte : Nat
  hoogte : Nat
  lengte : Nat
  ingehaktOfIngeslagen : Bool
  achterschipStuurboordZichtbaar : Bool
  gestempeldDoorCommissie : Bool
  deriving DecidableEq, Repr

@[artikel "1.10a" 1]
def art1_10a_lid1_plaatVoldoet (p : Art1_10a_Plaat) : Bool :=
  decide (6 ≤ p.letterhoogte) && decide (60 ≤ p.hoogte) && decide (120 ≤ p.lengte) &&
    p.ingehaktOfIngeslagen && p.achterschipStuurboordZichtbaar && p.gestempeldDoorCommissie

/-- Een plaat van 6 bij 12 cm met letters van 6 mm voldoet precies. Een millimeter kleiner, of zonder stempel, en het certificaat moet weer aan boord
zijn. -/
theorem art1_10a_plaatGrens :
    let p : Art1_10a_Plaat := ⟨6, 60, 120, true, true, true⟩
    let bak (p : Art1_10a_Plaat) := art1_10_nageleefd ["1.1"] [] { duwbakMetPlaat := art1_10a_lid1_plaatVoldoet p }
    bak p = true ∧ bak { p with letterhoogte := 5 } = false ∧ bak { p with hoogte := 59 } = false ∧ bak { p with lengte := 119 } = false ∧
      bak { p with gestempeldDoorCommissie := false } = false := by decide

/-- Art. 1.10 lid 1, tweede volzin, en art. 1.10a lid 2: de stukken worden op verzoek of vordering overhandigd. -/
@[artikel "1.10" 1, artikel "1.10a" 2]
def art1_10_overhandigd (gevraagd overhandigd : Bool) : Bool := !gevraagd || overhandigd

/-- **Niet aan boord hoeven hebben is niet hetzelfde als niet hoeven laten zien.** Een duwbak met plaat vaart zonder certificaat aan boord, maar op vordering
moet het er alsnog komen (art. 1.10a lid 2). Zonder vordering is er niets aan de hand. -/
theorem art1_10a_lid2_tochLatenZien :
    art1_10_nageleefd ["1.1"] [] { duwbakMetPlaat := true } = true ∧ art1_10_overhandigd true false = false ∧
      art1_10_overhandigd false false = true := by decide

end Wetgeving.Binnenvaartpolitiereglement
