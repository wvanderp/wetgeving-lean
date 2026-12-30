import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen
import Wetgeving.Rijk.Omgevingswet.H02.Omgevingsplan
import Wetgeving.Rijk.Omgevingswet.H05.Vergunning

/-!
# Omgevingswet, art. 5.1–5.4 en 5.8–5.13: vergunningplicht en bevoegd gezag

Toestand `BWBR0037885_2024-01-01_0`. De wet wijst activiteiten aan en laat de gevallen over aan
AMvB's. De aanwijzing van een ander gezag dan het college staat in het Omgevingsbesluit
(`Wetgeving/Rijk/Omgevingsbesluit`); de vergunningplichtige gevallen in het Bal en het Bbl.
-/

namespace Wetgeving.Omgevingswet

/-- Bestuursorganen die op een aanvraag om een omgevingsvergunning kunnen beslissen
(art. 5.8–5.13). -/
inductive Gezag where
  | college
  | gedeputeerdeStaten
  | dagelijksBestuurWaterschap
  /-- Dagelijks bestuur van het openbaar lichaam voor lokaal spoor (art. 5.10 lid 3). -/
  | vervoerregio
  | ministerInfrastructuurEnWaterstaat
  /-- Volkshuisvesting en Ruimtelijke Ordening; tot december 2026 stond hier Binnenlandse Zaken. -/
  | ministerVolkshuisvesting
  /-- Alleen nog genoemd in art. 4.15 lid 1 Omgevingsbesluit. -/
  | ministerBinnenlandseZaken
  /-- Klimaat en Groene Groei. -/
  | ministerKlimaat
  /-- Landbouw, Visserij, Voedselzekerheid en Natuur. -/
  | ministerLandbouwEnNatuur
  | ministerOnderwijs
  | ministerDefensie
  /-- Art. 5.9a. -/
  | korpschef
  deriving DecidableEq, Repr

/-- De activiteiten van art. 5.1, 5.3 en 5.4. Bij een omgevingsplanactiviteit staat van wie het
belang is (art. 5.10 lid 1 onder a, 5.11 lid 1 onder a); bij een beperkingengebied het werk en
wie het beheert. -/
inductive Activiteit where
  /-- Art. 5.1 lid 1 onder a. -/
  | omgevingsplan (belang : Overheid)
  /-- Onder b. -/
  | rijksmonument (archeologisch : Bool)
  /-- Onder c; `rijkswaterBuitenWinterbed`: in een rijkswater, anders dan in het winterbed. -/
  | ontgronding (rijkswaterBuitenWinterbed : Bool)
  /-- Onder d. -/
  | stortingOpZee
  /-- Onder e. -/
  | natura2000 (nationaalBelang : Bool)
  /-- Onder f. -/
  | jachtgeweer
  /-- Onder g. -/
  | valkenier
  /-- Art. 5.1 lid 2 onder a. -/
  | bouw
  /-- Onder b. -/
  | milieubelastend
  /-- Onder c; `bijRijk`: op een oppervlaktewaterlichaam in beheer bij het Rijk. -/
  | lozing (bijRijk : Bool)
  /-- Onder d. -/
  | wateronttrekking (bijRijk : Bool)
  /-- Onder e. -/
  | mijnbouwlocatie
  /-- Onder f. -/
  | beperkingengebied (werk : Werk) (beheer : Overheid)
  /-- Onder g. -/
  | floraEnFauna (nationaalBelang : Bool)
  /-- Art. 5.3: vergunningplicht uit de waterschapsverordening. -/
  | waterschapsverordening
  /-- Art. 5.4: vergunningplicht uit de omgevingsverordening. -/
  | omgevingsverordening (wateractiviteit : Bool)
  deriving DecidableEq, Repr

/-- Hoe de wet het verbod formuleert. -/
inductive Verbodsvorm where
  /-- Art. 5.1 lid 1: verboden, tenzij een AMvB het geval uitzondert. -/
  | tenzijAangewezen
  /-- Art. 5.1 lid 2: verboden voor zover een AMvB het geval aanwijst. -/
  | voorZoverAangewezen
  /-- Art. 5.3 en 5.4: verboden wanneer de verordening dat bepaalt. -/
  | volgensVerordening
  deriving DecidableEq, Repr

/-- Art. 5.1 lid 1 en 2, 5.3 en 5.4. -/
@[artikel "5.1"]
def art5_1_vorm : Activiteit → Verbodsvorm
  | .omgevingsplan _ | .rijksmonument _ | .ontgronding _ | .stortingOpZee | .natura2000 _
  | .jachtgeweer | .valkenier => .tenzijAangewezen
  | .waterschapsverordening | .omgevingsverordening _ => .volgensVerordening
  | _ => .voorZoverAangewezen

/-- Art. 5.1, 5.3 en 5.4: is een omgevingsvergunning vereist? `aangewezen`: een AMvB of
verordening wijst dit geval aan. -/
@[artikel "5.1", artikel "5.1" 2]
def art5_1_vergunningplicht (a : Activiteit) (aangewezen : Bool) : Bool :=
  match art5_1_vorm a with
  | .tenzijAangewezen => !aangewezen
  | .voorZoverAangewezen | .volgensVerordening => aangewezen

/-- Voor de omgevingsplanactiviteit is dit de regel van `art5_1_lid1a_vergunningplicht`. -/
theorem art5_1_vergunningplicht_omgevingsplan (b : Overheid) (v : Bool) :
    art5_1_vergunningplicht (.omgevingsplan b) v = true ↔
      art5_1_lid1a_vergunningplicht True (v = true) := by
  cases v <;> simp [art5_1_vergunningplicht, art5_1_vorm, art5_1_lid1a_vergunningplicht]

/-- Bijlage A, wateractiviteit. -/
@[artikel "1.1"]
def art1_1_wateractiviteit : Activiteit → Bool
  | .beperkingengebied .waterstaatswerk _ | .lozing _ | .stortingOpZee | .wateronttrekking _
  | .waterschapsverordening => true
  /- Een installatie in een waterstaatswerk telt mee, behalve een mijnbouwinstallatie. Bij het
  Rijk gaat het hier om mijnbouwinstallaties (art. 5.11 lid 1 onder f onder 4°). -/
  | .beperkingengebied .installatieInWaterstaatswerk _ => false
  | .omgevingsverordening w => w
  | _ => false

/-- Een aanwijzing van het gezag voor één activiteit bij AMvB (art. 5.9, 5.10, 5.11): `none`
betekent dat het college beslist. -/
abbrev Aanwijzing := Activiteit → Option Gezag

/-- Art. 5.8 met 5.9a: het gezag voor een aanvraag over één activiteit, gegeven de aanwijzing in
het Omgevingsbesluit. -/
@[artikel "5.8"]
def art5_8_gezag (aanwijzing : Aanwijzing) (a : Activiteit) : Gezag :=
  art5_8_bevoegdGezag .college (if a = .jachtgeweer then some .korpschef else aanwijzing a)

/-- Art. 5.12 lid 2: is het college voor ten minste één activiteit bevoegd, dan beslist het op
de hele aanvraag, tenzij de AMvB een ander aanwijst (`magneet`). In andere gevallen (lid 3)
beslist het bij AMvB aangewezen orgaan (`overig`). -/
@[artikel "5.12" 2]
def art5_12_gezag (aanwijzing : Aanwijzing) (magneet overig : List Activiteit → Option Gezag)
    (aanvraag : List Activiteit) : Option Gezag :=
  match aanvraag with
  | [] => none
  | [a] => some (art5_8_gezag aanwijzing a)
  | as =>
    if as.any (art5_8_gezag aanwijzing · == .college) then some ((magneet as).getD .college)
    else overig as

/-- Zonder magneetactiviteit trekt één gemeentelijke activiteit de hele aanvraag naar het
college. -/
theorem art5_12_lid2_college (z : Aanwijzing) (o : List Activiteit → Option Gezag)
    (a b : Activiteit) (as : List Activiteit) (h : art5_8_gezag z a = .college) :
    art5_12_gezag z (fun _ => none) o (a :: b :: as) = some .college := by
  simp [art5_12_gezag, h]

end Wetgeving.Omgevingswet
