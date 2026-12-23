import Basis.Verwijzing
/-!
# Alcoholwet, art. 1: begrippen

Bron: BWBR0002458, toestand 1 januari 2024 (`BWBR0002458_2024-01-01_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0002458/2024-02-09>

APV 2:34a neemt acht begrippen over: alcoholhoudende drank, horecabedrijf, horecalokaliteit,
inrichting, paracommerciële rechtspersoon, sterke drank, slijtersbedrijf en zwak-alcoholhoudende
drank. Alle acht staan hier als beslisbare predicaten op feiten.
-/

namespace Wetgeving.Alcoholwet

/-! ## Dranken -/

/-- Een drank. Het alcoholgehalte is in tienden van een volumeprocent bij 20 °C (12% = 120). -/
structure Drank where
  promille : Nat
  /-- Wijn: de categorieën van Bijlage IV van Verordening (EG) 479/2008. -/
  wijn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: "voor meer dan een half volumeprocent uit alcohol". -/
@[artikel "1" 1]
def art1_alcoholhoudend (d : Drank) : Bool := decide (5 < d.promille)

/-- Art. 1 lid 1: "vijftien of meer volumenprocenten", met uitzondering van wijn. -/
@[artikel "1" 1]
def art1_sterkeDrank (d : Drank) : Bool := decide (150 ≤ d.promille) && !d.wijn

/-- Art. 1 lid 1: alcoholhoudende drank, met uitzondering van sterke drank. -/
@[artikel "1" 1]
def art1_zwakAlcoholhoudend (d : Drank) : Bool := art1_alcoholhoudend d && !art1_sterkeDrank d

/-- Alcoholhoudende drank is óf sterk óf zwak-alcoholhoudend. -/
theorem art1_dranken_verdeling (d : Drank) :
    art1_alcoholhoudend d = (art1_sterkeDrank d || art1_zwakAlcoholhoudend d) := by
  by_cases h : 150 ≤ d.promille
  · have h5 : 5 < d.promille := Nat.lt_of_lt_of_le (by decide) h
    cases hw : d.wijn <;> simp [art1_zwakAlcoholhoudend, art1_alcoholhoudend, art1_sterkeDrank, h, h5, hw]
  · simp [art1_zwakAlcoholhoudend, art1_sterkeDrank, h]

/-- Versterkte wijn van 20% is wijn en dus zwak-alcoholhoudend; jenever van 35% is sterk; bier van
0,5% is geen alcoholhoudende drank. -/
example : art1_zwakAlcoholhoudend { promille := 200, wijn := true } = true ∧
    art1_sterkeDrank { promille := 350 } = true ∧
    art1_alcoholhoudend { promille := 5 } = false := by decide

/-! ## Horecabedrijf en slijtersbedrijf -/

/-- Een activiteit waarbij drank wordt verstrekt. -/
structure Verstrekking where
  drank : Drank
  bedrijfsmatig : Bool
  /-- Om niet: zonder vergoeding. -/
  omNiet : Bool
  /-- Voor gebruik ter plaatse (anders: elders dan ter plaatse). -/
  terPlaatse : Bool
  aanParticulier : Bool := true
  deriving DecidableEq, Repr

/-- "bedrijfsmatig of anders dan om niet". -/
def Verstrekking.bedrijfsmatigOfTegenVergoeding (v : Verstrekking) : Bool :=
  v.bedrijfsmatig || !v.omNiet

/-- Art. 1 lid 1, horecabedrijf: "de activiteit in ieder geval bestaande uit het bedrijfsmatig of
anders dan om niet verstrekken van alcoholhoudende drank voor gebruik ter plaatse". -/
@[artikel "1" 1]
def art1_horecabedrijf (vs : List Verstrekking) : Bool :=
  vs.any fun v => v.bedrijfsmatigOfTegenVergoeding && art1_alcoholhoudend v.drank && v.terPlaatse

/-- Art. 1 lid 1, slijtersbedrijf: het zo verstrekken van **sterke drank** aan particulieren voor
gebruik elders. De verkoop van andere drank en de aangewezen handelingen zijn bijkomend. -/
@[artikel "1" 1]
def art1_slijtersbedrijf (vs : List Verstrekking) : Bool :=
  vs.any fun v => v.bedrijfsmatigOfTegenVergoeding && art1_sterkeDrank v.drank && !v.terPlaatse &&
    v.aanParticulier

/-- Een restaurant zonder alcohol is geen horecabedrijf in de zin van de Alcoholwet, al is het een
openbare inrichting in de zin van APV 2:27. -/
theorem art1_horecabedrijf_vereistAlcohol (vs : List Verstrekking)
    (h : ∀ v ∈ vs, art1_alcoholhoudend v.drank = false) : art1_horecabedrijf vs = false := by
  simp only [art1_horecabedrijf, List.any_eq_false]
  intro v hv
  simp [h v hv]

/-! ## Lokaliteiten en inrichting -/

/-- Een ruimte met wat er gebeurt en waarvoor zij bestemd is. -/
structure Ruimte where
  /-- Omsloten door scheidingsconstructies (art. 1 lid 1, besloten ruimte). -/
  besloten : Bool
  afsluitbareToegang : Bool := true
  /-- Terras dat bij de lokaliteiten hoort. -/
  terras : Bool := false
  /-- In ieder geval bestemd voor het verstrekken van alcoholhoudende drank ter plaatse. -/
  bestemdVoorAlcoholTerPlaatse : Bool := false
  /-- In ieder geval bestemd voor het verstrekken van sterke drank voor gebruik elders. -/
  bestemdVoorSterkeDrankElders : Bool := false
  /-- Het bedrijf dat er wordt uitgeoefend. -/
  verstrekkingen : List Verstrekking := []
  /-- Lid 2: een vervoermiddel voor het rondtrekkend uitoefenen van een bedrijf. -/
  rondtrekkendVervoermiddel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 en 2, inrichting: de lokaliteiten waarin het slijters- of horecabedrijf wordt
uitgeoefend, met de bijbehorende terrassen die in ieder geval voor alcohol ter plaatse bestemd
zijn. Dit predicaat beslist of een ruimte tot de inrichting behoort. -/
@[artikel "1"]
def art1_inrichting (r : Ruimte) : Bool :=
  !r.rondtrekkendVervoermiddel &&
    if r.terras then r.bestemdVoorAlcoholTerPlaatse
    else r.besloten && (art1_horecabedrijf r.verstrekkingen || art1_slijtersbedrijf r.verstrekkingen)

/-- Art. 1 lid 1, horecalokaliteit. -/
@[artikel "1" 1]
def art1_horecalokaliteit (r : Ruimte) : Bool :=
  !r.terras && art1_inrichting r && art1_horecabedrijf r.verstrekkingen && r.afsluitbareToegang &&
    r.bestemdVoorAlcoholTerPlaatse

/-- **Koppelpunt APV 2:48 lid 2 onder a**: een terras dat bij een horecabedrijf hoort. De APV noemt
de Drank- en Horecawet; die heet sinds 1 juli 2021 Alcoholwet. -/
def terrasBijHorecabedrijf (terras hoofdruimte : Ruimte) : Bool :=
  terras.terras && art1_horecabedrijf hoofdruimte.verstrekkingen

/-! ## Paracommerciële rechtspersoon -/

inductive Rechtsvorm where
  | naamlozeVennootschap | beslotenVennootschap | vereniging | stichting | andereRechtspersoon
  /-- Natuurlijk persoon, vennootschap onder firma e.d. -/
  | geenRechtspersoon
  deriving DecidableEq, Repr

/-- De activiteiten die art. 1 noemt. -/
inductive Aard where
  | recreatief | sportief | sociaalCultureel | educatief | levensbeschouwelijk | godsdienstig
  deriving DecidableEq, Repr

structure Organisatie where
  vorm : Rechtsvorm
  /-- De activiteiten waarop zij zich richt, naast het horecabedrijf. -/
  activiteiten : List Aard
  horecabedrijfInEigenBeheer : Bool
  deriving DecidableEq, Repr

/-- Art. 1 lid 1, paracommerciële rechtspersoon. -/
@[artikel "1" 1]
def art1_paracommercieel (o : Organisatie) : Bool :=
  o.vorm != .naamlozeVennootschap && o.vorm != .beslotenVennootschap &&
    o.vorm != .geenRechtspersoon && !o.activiteiten.isEmpty && o.horecabedrijfInEigenBeheer

/-- **Koppelpunt APV 2:34b lid 1**: paracommerciële rechtspersoon gericht op sportieve
activiteiten. -/
def paracommercieelSportief (o : Organisatie) : Bool :=
  art1_paracommercieel o && o.activiteiten.contains .sportief

/-- Een sportclub met verpachte kantine valt niet onder APV 2:34b. -/
example : paracommercieelSportief ⟨.vereniging, [.sportief], true⟩ = true ∧
    paracommercieelSportief ⟨.vereniging, [.sportief], false⟩ = false ∧
    paracommercieelSportief ⟨.beslotenVennootschap, [.sportief], true⟩ = false := by decide

/-! ## Werkingssfeer -/

/-- Art. 1 lid 3: plaatsen waar de wet niet geldt, op art. 20, 21, 24 lid 3, 45 en 45a na. -/
@[artikel "1" 3]
inductive Art1_Lid3_Plaats where
  /-- Onder a: vervoermiddel voor personen, tijdens gebruik als zodanig. -/
  | personenvervoer
  /-- Onder b: militair terrein, uitsluitend voor militaire doeleinden gebruikt. -/
  | militair
  /-- Onder c: winkel in het beveiligde gebied van een internationaal luchtvaartterrein. -/
  | luchthavenwinkel
  | elders
  deriving DecidableEq, Repr

@[artikel "1" 3]
def art1_lid3_wetGeldt (p : Art1_Lid3_Plaats) : Bool := p == .elders

end Wetgeving.Alcoholwet
