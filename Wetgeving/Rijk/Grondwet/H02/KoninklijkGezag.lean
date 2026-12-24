import Wetgeving.Rijk.Grondwet.H02.Erfopvolging

/-!
# Grondwet, art. 32–41: uitoefening van het koninklijk gezag en het koninklijk huis

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

Koning zijn en het koninklijk gezag uitoefenen zijn twee dingen. Het koningschap gaat bij overlijden of afstand meteen over
(art. 25 en 27); de vraag wie het gezag uitoefent, beantwoorden art. 33, 37 en 38 samen (`art38_drager`).
-/

namespace Wetgeving.Grondwet

/-! ## Art. 32, 37 lid 4, 49 en 60: eden -/

/-- Wie bij aanvaarding van het ambt een eed of belofte aflegt. -/
@[artikel "32", artikel "37" 4, artikel "49", artikel "60"]
inductive Eedplichtige where
  | koning | regent | minister | staatssecretaris | kamerlid
  deriving DecidableEq, Repr

/-- De onderdelen van de eed. -/
@[artikel "32", artikel "37" 4, artikel "49", artikel "60"]
inductive Eedonderdeel where
  /-- De eed, of verklaring en belofte, van zuivering: niemand iets te hebben gegeven of beloofd voor het ambt. -/
  | zuivering
  | trouwAanGrondwet
  | getrouweAmbtsvervulling
  deriving DecidableEq, Repr

/-- Art. 32, 37 lid 4, 49 en 60: wat ieder zweert of belooft. -/
@[artikel "32", artikel "37" 4, artikel "49", artikel "60"]
def eed : Eedplichtige → List Eedonderdeel
  | .koning | .regent => [.trouwAanGrondwet, .getrouweAmbtsvervulling]
  | .minister | .staatssecretaris | .kamerlid => [.zuivering, .trouwAanGrondwet, .getrouweAmbtsvervulling]

vereist WetBeedigingInhuldigingKoning art "1" voor eed omdat "de tekst van de eed van de Koning"
vereist WetBeedigingMinistersKamerleden art "1" voor eed omdat "de tekst van de eden van bewindspersonen"
vereist WetBeedigingMinistersKamerleden art "2" voor eed omdat "de tekst van de eden van Kamerleden"

/-- Iedereen belooft trouw aan de Grondwet; alleen Koning en regent leggen geen eed van zuivering af, ook de
regent niet die is benoemd. -/
theorem eed_verschil (e : Eedplichtige) :
    .trouwAanGrondwet ∈ eed e ∧ (.zuivering ∉ eed e ↔ e = .koning ∨ e = .regent) := by
  cases e <;> decide

/-- Waar de eed wordt afgelegd. -/
@[artikel "32", artikel "37" 4, artikel "49", artikel "60"]
inductive Eedplaats where
  | verenigdeVergadering | tenOverstaanVanKoning | eigenKamer
  deriving DecidableEq, Repr

/-- Art. 32, 37 lid 4, 49 en 60: tegenover wie iemand de eed aflegt. -/
@[artikel "32", artikel "37" 4, artikel "49", artikel "60"]
def eedplaats : Eedplichtige → Eedplaats
  | .koning | .regent => .verenigdeVergadering
  | .minister | .staatssecretaris => .tenOverstaanVanKoning
  | .kamerlid => .eigenKamer

/-- Art. 49 en 60: "Op de wijze bij de wet voorgeschreven". -/
@[artikel "49", artikel "60"]
def art49_60_wijze : Opdracht := ⟨.wetZelf, true⟩

/-! ## Art. 32 en 33: inhuldiging en leeftijd -/

/-- Art. 33: "De Koning oefent het koninklijk gezag eerst uit, nadat hij de leeftijd van achttien jaar heeft bereikt." -/
@[artikel "33"]
def art33_magUitoefenen (geboren op : Datum) : Bool := Datum.leeftijdBereikt geboren op 18

/-- De inhuldiging. -/
@[artikel "32"]
structure Inhuldiging where
  geborenKoning : Datum
  dag : Datum
  /-- Eerste dag waarop de Koning het gezag uitoefent. -/
  aanvangGezag : Datum
  inAmsterdam : Bool
  openbareVerenigdeVergadering : Bool
  onderdelen : List Eedonderdeel
  deriving DecidableEq, Repr

/-- Art. 32: "Nadat de Koning de uitoefening van het koninklijk gezag heeft aangevangen, wordt hij zodra mogelijk beëdigd en
ingehuldigd in de hoofdstad Amsterdam in een openbare verenigde vergadering van de Staten-Generaal." Of dat "zodra mogelijk"
gebeurt, blijft buiten dit model. -/
@[artikel "32"]
def art32_geldig (i : Inhuldiging) : Bool :=
  art33_magUitoefenen i.geborenKoning i.aanvangGezag && decide (i.aanvangGezag.nr ≤ i.dag.nr) && i.inAmsterdam &&
    i.openbareVerenigdeVergadering && (eed .koning).all (i.onderdelen.contains ·)

/-- Art. 32, laatste zin: de wet stelt nadere regels vast. -/
@[artikel "32"]
def art32_nadereRegels : Opdracht := ⟨.regelen, true⟩

vereist WetBeedigingInhuldigingKoning voor art32_nadereRegels omdat "de gang van zaken bij de inhuldiging"

/-- De troonswisseling van 30 april 2013: de Koning begon die dag en werd die dag ingehuldigd. De inhuldiging is geen
voorwaarde om Koning te zijn; art. 32 laat haar juist volgen op het begin van de uitoefening. -/
example : art32_geldig ⟨⟨1967, 4, 27⟩, ⟨2013, 4, 30⟩, ⟨2013, 4, 30⟩, true, true, eed .koning⟩ = true := by decide

/-! ## Art. 34: de minderjarige Koning -/

/-- Art. 34: de wet regelt gezag, voogdij en toezicht; de verenigde vergadering beslist. -/
@[artikel "34"]
def art34_gezagEnVoogdij : Opdracht := ⟨.regelen, true⟩

/-! ## Art. 35 en 36: buiten staat en tijdelijk neerleggen -/

/-- Art. 35 lid 1 en 2: de weg naar de verklaring dat de Koning buiten staat is. -/
@[artikel "35" 1, artikel "35" 2]
structure Buitenstaatverklaring where
  oordeelMinisterraad : Bool
  /-- Het advies van de Raad van State is gevraagd en overgelegd. Het hoeft niet te worden gevolgd. -/
  adviesOvergelegd : Bool
  tweedeKamer : Stemming
  eersteKamer : Stemming
  bekendgemaakt : Bool
  deriving DecidableEq, Repr

/-- Art. 35 lid 1 en 2: de verklaring werkt "terstond" na bekendmaking op last van de voorzitter. Een gewone meerderheid van de
verenigde vergadering is genoeg; het initiatief ligt bij de ministerraad. -/
@[artikel "35" 1, artikel "35" 2]
def art35_lid2_werkt (v : Buitenstaatverklaring) : Bool :=
  v.oordeelMinisterraad && v.adviesOvergelegd && art67_lid2_aangenomen (verenigd v.tweedeKamer v.eersteKamer) &&
    v.bekendgemaakt

/-- De Staten-Generaal kunnen de Koning niet op eigen initiatief buiten staat verklaren. -/
theorem art35_geenEigenInitiatief (v : Buitenstaatverklaring) (h : v.oordeelMinisterraad = false) :
    art35_lid2_werkt v = false := by simp [art35_lid2_werkt, h]

/-- Wat de uitoefening door de Koning onderbreekt of herstelt. -/
@[artikel "35", artikel "36"]
inductive Gezagsgebeurtenis where
  /-- Verklaring dat de Koning buiten staat is (art. 35 lid 2). -/
  | buitenStaatVerklaard
  /-- Bekendmaking van de wet die verklaart dat hij weer in staat is (art. 35 lid 3). -/
  | wetWeerInStaat
  /-- Neerleggen krachtens een wet (art. 36). -/
  | neergelegd
  /-- Hervatten krachtens een wet (art. 36). -/
  | hervat
  deriving DecidableEq, Repr

/-- De twee redenen waarom een Koning het gezag zelf niet uitoefent: (buiten staat, neergelegd). -/
@[artikel "35" 3, artikel "36"]
def gezagsstand (gebeurtenissen : List Gezagsgebeurtenis) : Bool × Bool :=
  gebeurtenissen.foldl (fun s g => match g with
    | .buitenStaatVerklaard => (true, s.2)
    | .wetWeerInStaat => (false, s.2)
    | .neergelegd => (s.1, true)
    | .hervat => (s.1, false)) (false, false)

/-- Wie het gezag had neergelegd en daarna buiten staat wordt verklaard, kan niet door te hervatten om art. 35 lid 3 heen: hij
blijft buiten staat tot de wet het tegendeel verklaart. -/
theorem art35_36_naastElkaar :
    gezagsstand [.neergelegd, .buitenStaatVerklaard, .hervat] = (true, false) ∧
      gezagsstand [.neergelegd, .buitenStaatVerklaard, .hervat, .wetWeerInStaat] = (false, false) := by decide

/-- Art. 35 lid 4: zo nodig toezicht over de persoon van de Koning, geregeld door de wet. -/
@[artikel "35" 4]
def art35_lid4_toezicht : Opdracht := ⟨.regelen, false⟩

/-- Art. 36: neerleggen en hervatten vragen een wet, "waarvan het voorstel door of vanwege hem wordt ingediend", en een besluit
van de verenigde vergadering. -/
@[artikel "36"]
def art36_toegestaan (voorstelDoorOfVanwegeKoning : Bool) (tweedeKamer eersteKamer : Stemming) : Bool :=
  voorstelDoorOfVanwegeKoning && art67_lid2_aangenomen (verenigd tweedeKamer eersteKamer)

/-! ## Art. 37 en 38: regent en Raad van State -/

/-- De feiten die bepalen wie het gezag uitoefent. -/
@[artikel "37" 1]
structure Gezagssituatie where
  /-- Na overlijden of afstand ontbreekt een opvolger (onder e). -/
  opvolgerOntbreekt : Bool := false
  /-- De Koning heeft de leeftijd van achttien jaar bereikt (onder a). -/
  koningAchttien : Bool := true
  /-- Een nog niet geboren kind kan tot het koningschap geroepen zijn (onder b). -/
  ongeborenKind : Bool := false
  /-- Buiten staat verklaard (onder c). -/
  buitenStaat : Bool := false
  /-- Tijdelijk neergelegd (onder d). -/
  neergelegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 37 lid 1: een regent is nodig. -/
@[artikel "37" 1]
def art37_lid1_regentNodig (s : Gezagssituatie) : Bool :=
  !s.koningAchttien || s.ongeborenKind || s.buitenStaat || s.neergelegd || s.opvolgerOntbreekt

/-- De vermoedelijke opvolger van de Koning. -/
@[artikel "37" 3]
structure VermoedelijkeOpvolger where
  nakomelingVanKoning : Bool
  achttien : Bool
  deriving DecidableEq, Repr

/-- Art. 37 lid 3: alleen in de gevallen c en d is "de nakomeling van de Koning die zijn vermoedelijke opvolger is, van
rechtswege regent indien hij de leeftijd van achttien jaar heeft bereikt". -/
@[artikel "37" 3]
def art37_lid3_vanRechtswege (s : Gezagssituatie) (o : Option VermoedelijkeOpvolger) : Bool :=
  (s.buitenStaat || s.neergelegd) && !s.opvolgerOntbreekt && o.any fun o => o.nakomelingVanKoning && o.achttien

/-- Wie het koninklijk gezag uitoefent. -/
@[artikel "33", artikel "37", artikel "38"]
inductive Gezagsdrager where
  | koning | regentVanRechtswege | benoemdeRegent | raadVanState
  deriving DecidableEq, Repr

/-- Art. 33, 37 en 38 samen. `regentBenoemd`: bij de wet is een regent benoemd (art. 37 lid 2) die zelf het gezag kan
uitoefenen; op hem zijn art. 35 en 36 van overeenkomstige toepassing (lid 5). Art. 38: "Zolang niet in de uitoefening van het
koninklijk gezag is voorzien, wordt dit uitgeoefend door de Raad van State." -/
@[artikel "33", artikel "37" 1, artikel "37" 2, artikel "37" 5, artikel "38"]
def art38_drager (s : Gezagssituatie) (o : Option VermoedelijkeOpvolger) (regentBenoemd : Bool) : Gezagsdrager :=
  if !art37_lid1_regentNodig s then .koning
  else if art37_lid3_vanRechtswege s o then .regentVanRechtswege
  else if regentBenoemd then .benoemdeRegent
  else .raadVanState

/-- De Koning oefent het gezag precies dan zelf uit als geen van de vijf gevallen van art. 37 lid 1 zich voordoet. -/
theorem art38_koning (s : Gezagssituatie) (o : Option VermoedelijkeOpvolger) (r : Bool) :
    art38_drager s o r = .koning ↔ art37_lid1_regentNodig s = false := by
  unfold art38_drager
  cases art37_lid1_regentNodig s <;> simp
  repeat' split
  all_goals simp

/-- De Raad van State valt in zolang er geen regent is, bijvoorbeeld direct na het overlijden van een Koning met een
minderjarige opvolger. De volwassen broer of zus van een kind-Koning is geen regent van rechtswege. -/
theorem art38_minderjarigeKoning (o : Option VermoedelijkeOpvolger) :
    art38_drager { koningAchttien := false } o false = .raadVanState := by
  simp [art38_drager, art37_lid1_regentNodig, art37_lid3_vanRechtswege]

/-- Is de vermoedelijke opvolger geen nakomeling maar bijvoorbeeld een broer, dan is ook bij ziekte van de Koning een wet nodig
om hem regent te maken. -/
example : art38_drager { buitenStaat := true } (some ⟨false, true⟩) false = .raadVanState ∧
    art38_drager { buitenStaat := true } (some ⟨true, true⟩) false = .regentVanRechtswege := by decide

/-- Art. 37 lid 2 en 4: de regent wordt "benoemd bij de wet", en de wet regelt het regentschap verder. -/
@[artikel "37" 2]
def art37_lid2_benoeming : Opdracht := ⟨.wetZelf, true⟩

@[inherit_doc art37_lid2_benoeming, artikel "37" 4]
def art37_lid4_regels : Opdracht := ⟨.regelen, true⟩

/-! ## Art. 39–41: het koninklijk huis -/

/-- Art. 39: "De wet regelt, wie lid is van het koninklijk huis." -/
@[artikel "39"]
def art39_lidmaatschap : Opdracht := ⟨.regelen, true⟩

vereist WetLidmaatschapKoninklijkHuis art "1" voor art39_lidmaatschap omdat "wie lid is, naar graad van bloedverwantschap"

/-- Art. 40 lid 1: "De Koning ontvangt jaarlijks [...] uitkeringen naar regels bij de wet te stellen. Deze wet bepaalt aan welke
andere leden van het koninklijk huis uitkeringen [...] worden toegekend". De regels mogen worden gedelegeerd, de keuze van de
ontvangers niet. -/
@[artikel "40" 1]
def art40_lid1_uitkeringen : Opdracht := ⟨.regelen, true⟩

@[inherit_doc art40_lid1_uitkeringen, artikel "40" 1]
def art40_lid1_ontvangers : Opdracht := ⟨.wetZelf, true⟩

vereist WetFinancieelStatuutKoninklijkHuis art "1" voor art40_lid1_uitkeringen omdat "de bedragen"
vereist WetFinancieelStatuutKoninklijkHuis art "1" voor art40_lid1_ontvangers omdat "de ontvangers"

/-- Wie iets ontvangt of bezit. -/
@[artikel "40" 2]
inductive LidKoninklijkHuis where
  | koning | vermoedelijkeOpvolger
  /-- Een ander lid met een uitkering ten laste van het Rijk. -/
  | anderMetUitkering
  | anderZonderUitkering
  deriving DecidableEq, Repr

/-- Waarover belasting kan worden geheven. -/
@[artikel "40" 2]
inductive Belastingobject where
  | uitkeringVanRijk
  | vermogenVoorFunctie
  /-- Erfenis of schenking; `vanLid`: afkomstig van een lid van het koninklijk huis. -/
  | erfenisOfSchenking (vanLid : Bool)
  | overigInkomenOfVermogen
  deriving DecidableEq, Repr

/-- Art. 40 lid 2: wat de Grondwet zelf vrijstelt. `bijWet`: verdere vrijdom, die alleen de wet kan verlenen. -/
@[artikel "40" 2]
def art40_lid2_vrijgesteld (wie : LidKoninklijkHuis) (wat : Belastingobject) (bijWet : Grondslag) : Bool :=
  bijDeWet bijWet ||
    match wat with
    | .uitkeringVanRijk | .vermogenVoorFunctie => wie != .anderZonderUitkering
    | .erfenisOfSchenking vanLid => vanLid && (wie == .koning || wie == .vermoedelijkeOpvolger)
    | .overigInkomenOfVermogen => false

/-- Eigen inkomen en vermogen van de Koning zijn niet door de Grondwet vrijgesteld, en ook een erfenis van buiten het koninklijk
huis niet. -/
theorem art40_lid2_koningBetaalt :
    art40_lid2_vrijgesteld .koning .overigInkomenOfVermogen .geen = false ∧
      art40_lid2_vrijgesteld .koning (.erfenisOfSchenking false) .geen = false := by decide

/-- Art. 40 lid 3: voorstellen voor deze wetten vragen in elke kamer twee derden. -/
@[artikel "40" 3]
def art40_lid3_aangenomen (tweedeKamer eersteKamer : Stemming) : Bool := tweederde tweedeKamer && tweederde eersteKamer

/-- Art. 41: "De Koning richt, met inachtneming van het openbaar belang, zijn Huis in." De bevoegdheid is van de Koning, niet
van de regering; het openbaar belang is een open norm. -/
@[artikel "41"]
def art41_toegestaan (doorDeKoning openbaarBelangInAchtGenomen : Bool) : Bool :=
  doorDeKoning && openbaarBelangInAchtGenomen

end Wetgeving.Grondwet
