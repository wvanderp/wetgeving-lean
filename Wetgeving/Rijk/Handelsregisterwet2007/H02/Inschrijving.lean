import Basis.Verwijzing
import Basis.Tijd

/-!
# Handelsregisterwet 2007, hoofdstuk 2: inschrijving en nummers

Bronnen, geldend op 9 februari 2024: Handelsregisterwet 2007 (BWBR0021777, toestand 1 januari 2024,
`BWBR0021777_2024-01-01_0.xml`), art. 1, 5, 6, 7, 9, 11 en 12; Handelsregisterbesluit 2008
(BWBR0024067, toestand 15 december 2022), art. 2 (onderneming).
<https://wetten.overheid.nl/BWBR0021777/2024-02-09>

De APV vraagt "het nummer van inschrijving … in het handelsregister" van de openbare inrichting
(2:28a lid 2 f), van het bedrijf (2:38a lid 6 b) en van de aanvrager (3:6 lid 2 b). De wet kent
drie nummers: van de onderneming (9 onder a), van de vestiging (11 lid 1 onder a) en van de
rechtspersoon (12 onder a).
-/

namespace Wetgeving.Handelsregisterwet2007

/-! ## Onderneming en inschrijfplicht -/

/-- De feiten voor art. 2 Handelsregisterbesluit 2008. -/
structure Activiteit where
  /-- Voldoende zelfstandig optredende organisatorische eenheid van een of meer personen. -/
  zelfstandigeEenheid : Bool
  voldoendeArbeidOfMiddelen : Bool
  /-- Goederen, diensten of werken ten behoeve van derden. -/
  voorDerden : Bool
  oogmerkMaterieelVoordeel : Bool
  /-- Lid 2: naar het oordeel van de Kamer onvoldoende omvang van activiteiten of omzet. -/
  onvoldoendeOmvang : Bool := false
  deriving DecidableEq, Repr

/-- Handelsregisterbesluit 2008 art. 2: er is sprake van een onderneming. -/
def hrb_art2_onderneming (a : Activiteit) : Bool :=
  a.zelfstandigeEenheid && a.voldoendeArbeidOfMiddelen && a.voorDerden &&
    a.oogmerkMaterieelVoordeel && !a.onvoldoendeOmvang

/-- Aan wie de onderneming toebehoort, voor art. 5. -/
inductive Eigenaar where
  /-- Onder a: nv, bv, vof, cv, maatschap, rederij, coöperatie, onderlinge, vereniging,
  stichting, kerkgenootschap of publiekrechtelijke rechtspersoon. -/
  | ondernemingsvormA
  /-- Onder b. -/
  | natuurlijkPersoon
  /-- Onder c: SE, SCE of EESV met statutaire zetel in Nederland. -/
  | europeseVormZetelNederland
  /-- Onder d: buitenlandse rechtspersoon. -/
  | buitenlandseRechtspersoon
  /-- Onder e. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 5: de onderneming wordt ingeschreven. Onder f: een in Nederland opgerichte maatschap, vof,
cv of rederij met een onderneming buiten Nederland. -/
@[artikel "5"]
def art5_inschrijfplicht (e : Eigenaar) (inNederlandGevestigd vestigingInNederland
    nederlandsePersonenvennootschap : Bool) : Bool :=
  match e with
  | .europeseVormZetelNederland => true
  | .buitenlandseRechtspersoon => vestigingInNederland
  | _ => inNederlandGevestigd || nederlandsePersonenvennootschap

/-! ## Het register -/

/-- Art. 11: de gegevens over een vestiging: "een gebouw of complex van gebouwen waar duurzame
uitoefening van de activiteiten … plaatsvindt" (art. 1 lid 1 onder j). Adressen zijn sleutels. -/
@[artikel "11"]
structure Vestiging (Adres : Type) where
  /-- Art. 11 lid 1 onder a: uniek nummer. -/
  nummer : Nat
  handelsnamen : List String
  /-- Onder c: bezoekadres. -/
  bezoekadres : Adres
  /-- Onder d. -/
  inGebruik : Dag
  beeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 9: de gegevens over een onderneming. -/
@[artikel "9"]
structure Inschrijving (Adres : Type) where
  /-- Art. 9 onder a: uniek nummer. -/
  nummer : Nat
  handelsnamen : List String
  aanvang : Dag
  beeindigd : Option Dag := none
  /-- Art. 12 onder a: het nummer van de rechtspersoon, als die de eigenaar is. -/
  rechtspersoon : Option Nat := none
  vestigingen : List (Vestiging Adres) := []
  deriving DecidableEq, Repr

def actief (van : Dag) (beeindigd : Option Dag) (t : Dag) : Bool :=
  decide (van ≤ t) && beeindigd.all (fun e => decide (t < e))

variable {Adres : Type}

/-- **Koppelpunt APV 3:6 lid 2 b (en lid 3)**: het opgegeven nummer is op dag `t` het nummer van
een ingeschreven onderneming of van de rechtspersoon waaraan zij toebehoort. -/
def nummerVanOnderneming (register : List (Inschrijving Adres)) (nummer : Nat) (t : Dag) : Bool :=
  register.any fun i => actief i.aanvang i.beeindigd t &&
    (i.nummer == nummer || i.rechtspersoon == some nummer)

/-- **Koppelpunt APV 2:28a lid 2 f en 2:38a lid 6 b**: het opgegeven nummer hoort bij een
onderneming met een vestiging op het adres van de inrichting. Het nummer van de onderneming, de
rechtspersoon of de vestiging volstaat, want de APV kiest niet. -/
def nummerVanVestigingOp [DecidableEq Adres] (register : List (Inschrijving Adres)) (nummer : Nat)
    (adres : Adres) (t : Dag) : Bool :=
  register.any fun i => actief i.aanvang i.beeindigd t && i.vestigingen.any fun v =>
    actief v.inGebruik v.beeindigd t && v.bezoekadres == adres &&
      (v.nummer == nummer || i.nummer == nummer || i.rechtspersoon == some nummer)

def voorbeeldRegister : List (Inschrijving String) :=
  [{ nummer := 11, handelsnamen := ["Café"], aanvang := 0, rechtspersoon := some 12,
     vestigingen := [{ nummer := 901, handelsnamen := ["Café"], bezoekadres := "Markt 1",
                       inGebruik := 10 }] }]

/-- Een nummer van een bestaande onderneming zonder vestiging op het adres volstaat niet. -/
example : nummerVanVestigingOp voorbeeldRegister 11 "Markt 1" 20 = true ∧
    nummerVanVestigingOp voorbeeldRegister 11 "Markt 2" 20 = false ∧
    nummerVanOnderneming voorbeeldRegister 12 20 = true := by decide

/-- Vóór de ingebruikname is de vestiging nog niet ingeschreven als in gebruik. Een aanvraag voor
een nog te openen inrichting kan het nummer van de vestiging dan niet altijd vermelden. -/
example : nummerVanVestigingOp voorbeeldRegister 901 "Markt 1" 5 = false := by decide

end Wetgeving.Handelsregisterwet2007
