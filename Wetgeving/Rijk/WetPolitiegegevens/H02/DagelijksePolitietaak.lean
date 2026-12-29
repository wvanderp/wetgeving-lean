import Basis.Verwijzing
import Basis.Kalender
import Basis.Looptijd

/-!
# Wet politiegegevens, art. 8 en 14: de dagelijkse politietaak en de bewaartermijnen

Bron: BWBR0022463, toestand 1 november 2023 (`BWBR0022463_2023-11-01_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0022463/2024-02-09>

Art. 8 lid 1–4 en 6 en art. 14 lid 1. Art. 151c lid 9 Gemeentewet wijkt van art. 8 af voor
camerabeelden.

Keuze: een periode "na de datum van de eerste verwerking" loopt tot en met dezelfde datum een of meer
jaren later (`Datum.plusJaren`).
-/

namespace Wetgeving.WetPolitiegegevens

/-- Art. 8 lid 1: vrij te verwerken voor de dagelijkse politietaak gedurende één jaar na de datum van de
eerste verwerking. -/
@[artikel "8" 1]
def art8_lid1_vrijVerwerken (eersteVerwerking op : Datum) : Bool :=
  decide (eersteVerwerking.nr ≤ op.nr) && decide (op.nr ≤ (eersteVerwerking.plusJaren 1).nr)

/-- Art. 8 lid 6: uiterlijk vijf jaar na de datum van de eerste verwerking verwijderd. -/
@[artikel "8" 6]
def art8_lid6_uiterlijkVerwijderd (eersteVerwerking : Datum) : Datum := eersteVerwerking.plusJaren 5

/-- Art. 8 lid 6: het gegeven mag er op datum `op` nog zijn: het is nog noodzakelijk voor de dagelijkse
politietaak en de vijf jaar zijn niet voorbij. -/
@[artikel "8" 6]
def art8_lid6_aanwezig (eersteVerwerking op : Datum) (noodzakelijk : Bool) : Bool :=
  noodzakelijk && decide (op.nr ≤ (art8_lid6_uiterlijkVerwijderd eersteVerwerking).nr)

/-- De manieren van verwerken in art. 8 lid 1–4. -/
@[artikel "8"]
inductive Art8_Verwerking where
  /-- Lid 1. -/
  | dagelijkseTaak
  /-- Lid 2: geautomatiseerd vergelijken met gegevens van lid 1. -/
  | vergelijken
  /-- Lid 3: in combinatie met elkaar verwerken. -/
  | combineren
  /-- Lid 2 en 3, tweede zin: verder verwerken van een gegeven waarvan het verband is gebleken. -/
  | gerelateerdVerderVerwerken
  /-- Lid 4: ter beschikking stellen voor verwerking op grond van art. 9, 10 of 12. -/
  | terBeschikkingStellen
  deriving DecidableEq, Repr

/-- Art. 8 lid 1–4 en 6: deze verwerking is op datum `op` toegestaan. Na het eerste jaar kan een gegeven
alleen nog worden vergeleken en gecombineerd "voor zover dat noodzakelijk is"; blijkt een verband
(`gerelateerd`), dan mag het verder worden verwerkt. -/
@[artikel "8"]
def art8_toegestaan (v : Art8_Verwerking) (eersteVerwerking op : Datum)
    (noodzakelijk gerelateerd : Bool) : Bool :=
  art8_lid6_aanwezig eersteVerwerking op noodzakelijk &&
    match v with
    | .dagelijkseTaak => art8_lid1_vrijVerwerken eersteVerwerking op
    | .gerelateerdVerderVerwerken => gerelateerd
    | .vergelijken | .combineren | .terBeschikkingStellen => true

/-- Art. 14 lid 1: wat op grond van art. 8 lid 6 is verwijderd, blijft nog vijf jaar bewaard voor de
afhandeling van klachten en de verantwoording van verrichtingen. -/
@[artikel "14" 1]
def art14_lid1_vernietigenOp (verwijderd : Datum) : Datum := verwijderd.plusJaren 5

/-- Een gegeven van 9 februari 2022 is op de peildatum niet meer vrij te gebruiken, maar nog wel te
vergelijken; een gegeven van 8 februari 2019 moet verwijderd zijn. -/
example :
    art8_toegestaan .dagelijkseTaak ⟨2022, 2, 9⟩ peildatum true false = false ∧
    art8_toegestaan .vergelijken ⟨2022, 2, 9⟩ peildatum true false = true ∧
    art8_toegestaan .vergelijken ⟨2019, 2, 8⟩ peildatum true false = false := by decide

/-- Verwijderen is niet vernietigen: een gegeven dat pas na vijf jaar wordt verwijderd, bestaat nog vijf
jaar langer. -/
example : art14_lid1_vernietigenOp (art8_lid6_uiterlijkVerwijderd ⟨2020, 3, 1⟩) = ⟨2030, 3, 1⟩ := by
  decide

/-- **Wat de politie over iemand noteert, kan tien jaar bestaan**: vijf jaar in gebruik en nog vijf jaar voor klachten en verantwoording. Wordt het eerder verwijderd, dan verdwijnt het ook eerder. -/
theorem art14_lid1_tienJaar : art14_lid1_vernietigenOp (art8_lid6_uiterlijkVerwijderd ⟨2026, 9, 8⟩) = ⟨2036, 9, 8⟩ ∧ art14_lid1_vernietigenOp ⟨2027, 1, 1⟩ = ⟨2032, 1, 1⟩ := by decide

end Wetgeving.WetPolitiegegevens
