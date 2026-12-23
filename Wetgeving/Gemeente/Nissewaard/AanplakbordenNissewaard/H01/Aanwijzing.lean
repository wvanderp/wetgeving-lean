import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen

/-!
# Aanwijzingsbesluit aanplakborden (CVDR485256/1)

Besluit van het college van 6 februari 2018 (Gemeenteblad 2018, 27823), gebaseerd op art. 2:42
lid 4 en 6 APV Nissewaard 2016 (nu APV 2:42 lid 5 en 7). Geldt op 9 februari 2024.
-/

namespace Wetgeving.AanplakbordenNissewaard

open Wetgeving.APVNissewaard2020.Bijlage1

/-- De onderdelen van art. 1 en 2 met elk een eigen kaart. -/
inductive Deelgebied where
  /-- Art. 1 onder a, bijlage 1 (tek. 99-58-2188). -/
  | spijkenisseNoordEnCentrum
  /-- Art. 1 onder b, bijlage 2 (tek. 99-58-2189). -/
  | spijkenisseOost
  /-- Art. 1 onder c, bijlage 3 (tek. 99-58-2190). -/
  | spijkenisseWest
  /-- Art. 2 onder a, bijlage 4 (tek. 99-58-2191). -/
  | heenvlietGeervlietAbbenbroek
  /-- Art. 2 onder b, bijlage 5 (tek. 99-58-2192). -/
  | zuidlandSimonshaven
  deriving DecidableEq, Repr

/-- Een aangewezen locatie, met de omschrijving uit het besluit. -/
structure Locatie where
  gebied : Deelgebied
  kern : Kern
  straat : String
  nadere : String
  deriving DecidableEq, Repr

/-- Art. 1 onder a: Spijkenisse Noord en Centrum. -/
@[artikel "1"]
def art1_a : List Locatie :=
  let l := Locatie.mk .spijkenisseNoordEnCentrum .spijkenisse
  [l "Groene Kruisweg" "hoek met Sportlaan, ter hoogte van de bushalte",
   l "Winston Churchilllaan" "hoek met Schiekampsingel",
   l "Baljuwlaan" "hoek met Hoeklaan, aan de zuidoostzijde van de rotonde",
   l "Hoeklaan" "tussen huisnummer 82 en Sniphoek, ter hoogte van de reclame- en informatiezuil",
   l "Hekelingseweg" "hoek met Vredehofstraat, ter hoogte van de inrit van de begraafplaats",
   l "Dr. J.M. den Uyllaan" "hoek met Thorbeckelaan, aan de oostzijde",
   l "Ruwaard van Puttenweg" "tussen Thorbeckelaan en Centrumlaan, aan de noordzijde"]

/-- Art. 1 onder b: Spijkenisse Oost. -/
@[artikel "1"]
def art1_b : List Locatie :=
  let l := Locatie.mk .spijkenisseOost .spijkenisse
  [l "Schenkelweg" "hoek met Donaulaan, nabij huisnummer 100",
   l "Schenkelweg" "hoek met Eikenlaan, aan de zuidzijde ter hoogte van het basketbalveld",
   l "Schenkelweg" "hoek met Maaswijkweg, aan de zuidzijde ter hoogte van het tennispark",
   l "Maaswijkweg" "hoek met Joke Smitlaan, aan de zuidoostzijde van de rotonde",
   l "Maaswijkweg" "hoek met Annie Romein – Verschoorlaan, aan de zuidoostzijde",
   l "Joke Smitlaan" "hoek met Margaretha Roosenboomstraat, aan de westzijde",
   l "Heemraadlaan" "hoek met Iepenlaan, ter hoogte van de oversteekplaats voor fietsers en voetgangers",
   l "De Dijkgraaf" "hoek met De Landmeter",
   l "De Schouw" "kruising, nabij de ondergrondse afvalcontainers",
   l "Dorpsstraat" "hoek met Kluivertweg, nabij de ondergrondse afvalcontainers"]

/-- Art. 1 onder c: Spijkenisse West. -/
@[artikel "1"]
def art1_c : List Locatie :=
  let l := Locatie.mk .spijkenisseWest .spijkenisse
  [l "Ouverturelaan" "hoek met Dallelaan",
   l "Heemraadlaan" "hoek met Akkersweg, aan de oostzijde nabij de VRI regelkast",
   l "Akkersweg" "hoek met Akkersvoorde",
   l "Akkersweg" "hoek met Lenteakker, ter hoogte van de oversteekplaats voor fietsers en voetgangers naar het winkelcentrum",
   l "Hekelingseweg" "hoek met Planetenlaan, ten zuiden van de rotonde en nabij de bushalte",
   l "Hekelingseweg" "hoek met Heemraadlaan, nabij de tweede opgang naar het metrostation",
   l "Hekelingseweg" "hoek met Gaard, aan de zuidzijde",
   l "Hekelingseweg" "hoek met Kreek, nabij de fietsbrug",
   l "Westdijk" "hoek met Wachthoevestraat, ter hoogte van het verkeersbord bebouwde kom"]

/-- Art. 2 onder a: Heenvliet, Geervliet en Abbenbroek, alleen in een verkiezingsperiode. -/
@[artikel "2"]
def art2_a : List Locatie :=
  let l := Locatie.mk .heenvlietGeervlietAbbenbroek
  [l .heenvliet "Burghtweg" "hoek met van Duyvenvoordeweg, aan de zuidzijde op het grasveld",
   l .heenvliet "Korte Welleweg" "nabij de poort van de ruïne Ravesteyn, tegenover het zebrapad",
   l .geervliet "Landpoortstraat" "aan de zuidzijde, nabij de inrit naar de kerk, achter de haag",
   l .geervliet "Markenburglaan" "op het grasveld nabij O.B.S. Markenburg",
   l .abbenbroek "Gemeenlandsedijk Noord" "hoek met Ring, nabij de bushalte en het water"]

/-- Art. 2 onder b: Zuidland en Simonshaven, alleen in een verkiezingsperiode. -/
@[artikel "2"]
def art2_b : List Locatie :=
  let l := Locatie.mk .zuidlandSimonshaven
  [l .zuidland "Ring" "aan de waterkant tegenover het restaurant",
   l .zuidland "Kerkweg" "hoek met Koekendorpseweg, aan de zuidzijde op de groenstrook",
   l .zuidland "Stationsweg" "in de middenberm, nabij Beeldsweg",
   l .simonshaven "Molendijk" "hoek met Ring, aan de zuidzijde achter de glasbak"]

/-- Art. 1: vaste aanplakborden. -/
@[artikel "1"]
def art1_locaties : List Locatie := art1_a ++ art1_b ++ art1_c

/-- Art. 2: tijdelijke aanplakborden. -/
@[artikel "2"]
def art2_locaties : List Locatie := art2_a ++ art2_b

/-- Art. 5: de dag na bekendmaking in het Gemeenteblad (9 februari 2018), zonder einddatum. -/
@[artikel "5"]
def art5_looptijd : Looptijd := ⟨⟨2018, 2, 10⟩, none⟩

/-- Een bord waarop iemand iets wil aanbrengen. -/
structure Bord where
  locatie : Locatie
  /-- Het bord staat er in de periode waarin verkiezingen als bedoeld in de Kieswet worden
  gehouden (art. 2). -/
  verkiezingsperiode : Bool := false
  deriving DecidableEq, Repr

/-- Koppelpunt voor APV 2:42 lid 5 en 6: is dit een door het college aangewezen aanplakbord? -/
@[artikel "1"]
def art1_art2_aangewezen (b : Bord) (op : Datum) : Bool :=
  art5_looptijd.geldtOp op &&
    (art1_locaties.contains b.locatie || (art2_locaties.contains b.locatie && b.verkiezingsperiode))

/-- Art. 3, nadere regel op grond van APV 2:42 lid 7: niet over een andere uiting heen plakken. -/
@[artikel "3"]
def art3_nageleefd (overAndereUitingHeen : Bool) : Bool := !overAndereUitingHeen

/-- Waarop heeft de nadere regel van art. 3 betrekking? Alleen op de wijze van aanbrengen,
niet op de inhoud; dat eist APV 2:42 lid 7. -/
@[artikel "3"]
def art3_betreftInhoud : Bool := false

/-- Het besluit wijst 26 vaste en 9 tijdelijke locaties aan. -/
theorem art1_art2_aantallen : art1_locaties.length = 26 ∧ art2_locaties.length = 9 := by decide

/-- Een tijdelijke locatie is geen vaste locatie. -/
theorem art2_geenVasteLocatie : ∀ l ∈ art2_locaties, l ∉ art1_locaties := by decide

/-- De vaste borden staan allemaal in Spijkenisse; in de dorpen zijn er alleen borden rond
verkiezingen. -/
theorem art1_alleenSpijkenisse : ∀ l ∈ art1_locaties, l.kern = .spijkenisse := by decide

/-- **Bevinding.** Hekelingen en Oudenhoorn hebben geen enkel aanplakbord, ook niet rond
verkiezingen. -/
theorem art1_art2_geenBord (k : Kern) :
    (∀ l ∈ art1_locaties ++ art2_locaties, l.kern ≠ k) ↔ k = .hekelingen ∨ k = .oudenhoorn := by
  cases k <;> decide

/-- Het bord aan de Ring in Zuidland is op de peildatum alleen tijdens verkiezingen aangewezen. -/
example : let l := Locatie.mk .zuidlandSimonshaven .zuidland "Ring" "aan de waterkant tegenover het restaurant"
    art1_art2_aangewezen ⟨l, true⟩ peildatum = true ∧
    art1_art2_aangewezen ⟨l, false⟩ peildatum = false := by decide

end Wetgeving.AanplakbordenNissewaard
