import Basis.Verwijzing
import Basis.Looptijd

/-!
# Aanwijzingsbesluit Standplaatsen Nissewaard (CVDR485146/1)

Besluit van het college van 21 februari 2017 (Gemeenteblad 2017, 79811) op grond van art. 5:17
lid 4 APV Nissewaard 2016. Het gold van 13 mei 2017 tot en met 3 oktober 2023 en is ingetrokken
door de Nadere regels standplaatsen Nissewaard 2023 (art. 13).
-/

namespace Wetgeving.AanwijzingsbesluitStandplaatsenNissewaard

/-- De plekken uit art. 1–6, ongeacht hoeveel standplaatsnummers er liggen. -/
inductive Plek where
  | nieuwstraat | breedstraat | akkerhof | waterland | maaswijk | groenewoud | toldam | plateau
  | rozemarijndonk | metroCentrum | vondelsingel | churchilllaan | baljuwlaan | donaulaan
  | uitplein | theaterplein
  deriving DecidableEq, Repr

/-- Waarvoor een standplaats is aangewezen. -/
inductive Soort where
  | vast          -- art. 1
  | haring        -- art. 2
  | oliebollen    -- art. 3
  | kerstbomen    -- art. 4
  | koekEnZopie   -- art. 5
  | tijdelijk     -- art. 6
  /-- Art. 6, locatienummer 31: tijdelijk en alleen oliebollen. -/
  | tijdelijkOliebollen
  deriving DecidableEq, Repr

/-- Een aangewezen standplaats. `maxDm2`: grootste oppervlakte in vierkante decimeter. -/
structure Standplaats where
  nummer : Nat
  plek : Plek
  soort : Soort
  maxDm2 : Nat
  deriving DecidableEq, Repr

/-- Art. 1–6. De nummers volgen de tabel bij de kaarten. -/
@[artikel "1"]
def aangewezen : List Standplaats := [
  ⟨1, .nieuwstraat, .vast, 450⟩, ⟨3, .breedstraat, .vast, 2500⟩, ⟨4, .akkerhof, .vast, 2500⟩,
  ⟨5, .waterland, .vast, 2500⟩, ⟨6, .maaswijk, .vast, 2500⟩, ⟨7, .groenewoud, .vast, 2500⟩,
  ⟨23, .toldam, .vast, 2500⟩, ⟨24, .toldam, .vast, 2500⟩, ⟨25, .toldam, .vast, 2500⟩,
  ⟨8, .nieuwstraat, .haring, 1000⟩, ⟨9, .plateau, .haring, 1000⟩, ⟨10, .akkerhof, .haring, 1000⟩,
  ⟨11, .rozemarijndonk, .haring, 1000⟩, ⟨12, .waterland, .haring, 1000⟩,
  ⟨13, .maaswijk, .haring, 1000⟩, ⟨14, .metroCentrum, .haring, 1000⟩,
  ⟨26, .vondelsingel, .haring, 1000⟩, ⟨27, .toldam, .haring, 1000⟩,
  ⟨15, .plateau, .oliebollen, 2500⟩, ⟨16, .akkerhof, .oliebollen, 2500⟩,
  ⟨17, .toldam, .oliebollen, 2500⟩, ⟨18, .metroCentrum, .oliebollen, 2500⟩,
  ⟨32, .waterland, .oliebollen, 2500⟩, ⟨33, .rozemarijndonk, .oliebollen, 2500⟩,
  ⟨34, .vondelsingel, .oliebollen, 2500⟩,
  ⟨19, .maaswijk, .kerstbomen, 6500⟩,
  ⟨20, .churchilllaan, .koekEnZopie, 1000⟩, ⟨21, .baljuwlaan, .koekEnZopie, 1000⟩,
  ⟨22, .donaulaan, .koekEnZopie, 1000⟩,
  ⟨28, .nieuwstraat, .tijdelijk, 450⟩, ⟨29, .uitplein, .tijdelijk, 450⟩,
  ⟨30, .theaterplein, .tijdelijk, 450⟩, ⟨31, .uitplein, .tijdelijkOliebollen, 1600⟩]

/-- Art. 9 en de intrekking: de periode waarin het besluit gold. -/
@[artikel "9"]
def art9_looptijd : Looptijd := ⟨⟨2017, 5, 13⟩, some ⟨2023, 10, 3⟩⟩

/-- Was op datum `op` op deze plek een standplaats van deze soort aangewezen? Koppelpunt voor
APV 6:5 lid 9. -/
@[artikel "1", artikel "2", artikel "3", artikel "4", artikel "5", artikel "6"]
def art1_6_aangewezen (p : Plek) (s : Soort) (op : Datum) : Bool :=
  art9_looptijd.geldtOp op && aangewezen.any (fun a => a.plek == p && a.soort == s)

/-- Art. 6 lid 4: een ongebruikte plaats voor haring of oliebollen mag een ander ten hoogste
twaalf dagen per jaar per locatie innemen. `dagenDitJaar` telt de gevraagde dag mee. -/
@[artikel "6" 4]
def art6_lid4_tijdelijkGebruik (s : Soort) (inGebruikBijAnder : Bool) (dagenDitJaar : Nat) : Bool :=
  (s == .haring || s == .oliebollen) && !inGebruikBijAnder && decide (dagenDitJaar ≤ 12)

/-- Elk standplaatsnummer komt één keer voor; nummer 2 ontbreekt. -/
theorem nummers_uniek :
    (aangewezen.map (·.nummer)).Nodup ∧ 2 ∉ aangewezen.map (·.nummer) := by decide

/-- APV 6:5 lid 9 noemt dit besluit nog, maar op de peildatum wijst het niets meer aan. -/
theorem nietsAangewezenOpPeildatum (p : Plek) (s : Soort) :
    art1_6_aangewezen p s peildatum = false := by
  have h : art9_looptijd.geldtOp peildatum = false := by decide
  simp [art1_6_aangewezen, h]

/-- Bij de inwerkingtreding van de APV 2020 (29 april 2020) gold het besluit nog wel. -/
example : art1_6_aangewezen .toldam .oliebollen ⟨2020, 4, 29⟩ = true := by decide

end Wetgeving.AanwijzingsbesluitStandplaatsenNissewaard
