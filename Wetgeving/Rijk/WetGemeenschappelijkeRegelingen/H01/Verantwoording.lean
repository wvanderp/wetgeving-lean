import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Voorbereiding
import Wetgeving.Rijk.Gemeentewet.H05a.Geheimhouding
import Wetgeving.Rijk.Provinciewet.H05a.Geheimhouding
import Wetgeving.Rijk.Provinciewet.H06.Vergoedingen
import Wetgeving.Rijk.Gemeentewet.H06.Vergoedingen
import Wetgeving.Rijk.Gemeentewet.H10.Uitoefening
import Wetgeving.Rijk.Kieswet.HV.Opvolging
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bestuur
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Toezicht

/-!
# Wet gemeenschappelijke regelingen, art. 16–21: verantwoording, verboden handelingen en vergoedingen

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Wat de regeling zelf over verantwoording moet bepalen, staat in `H01/Inhoud.lean`.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Verantwoording aan de raad (art. 16–19) -/

/-- Een middel uit art. 16 waarmee de gemeente haar bestuurslid aanspreekt. -/
@[artikel "16" 1, artikel "16" 2, artikel "16" 3, artikel "16" 4]
inductive Aanspraakmiddel where
  /-- Lid 1. -/
  | verantwoording
  /-- Lid 2. -/
  | inlichtingen
  /-- Lid 3: verantwoording en inlichtingen aan een gemeente zonder eigen lid. -/
  | zonderEigenLid
  /-- Lid 4. -/
  | ontslag
  deriving DecidableEq, Repr

/-- Art. 16, 18 en 19: welk orgaan van de gemeente dit middel heeft. Wie aanwees, heeft ze alle vier. Wezen de colleges aan, dan heeft de raad ze ook, behalve ontslag. Bij alleen burgemeesters heeft
de raad er twee. -/
@[artikel "16" 1, artikel "16" 2, artikel "16" 3, artikel "16" 4, artikel "18", artikel "19" 1, artikel "19" 2, artikel "19" 3]
def Aanspraakmiddel.heeft (m : Aanspraakmiddel) (g : Getroffen) (o : Orgaan) : Bool :=
  match g, o with
  | .alleenRaden, .vertegenwoordiging | .medeRaden, .vertegenwoordiging => true
  | .alleenColleges, .college | .collegesEnBurgemeesters, .college => true
  | .alleenColleges, .vertegenwoordiging | .collegesEnBurgemeesters, .vertegenwoordiging => m != .ontslag
  | .alleenBurgemeesters, .vertegenwoordiging => m == .verantwoording || m == .inlichtingen
  | _, _ => false

/-- **Een raad kan een wethouder ter verantwoording roepen, maar niet uit het algemeen bestuur zetten als het college hem aanwees.** Verantwoording kan de raad altijd vragen. -/
theorem raad_middelen (g : Getroffen) : Aanspraakmiddel.verantwoording.heeft g .vertegenwoordiging = true ∧ Aanspraakmiddel.inlichtingen.heeft g .vertegenwoordiging = true ∧
    (Aanspraakmiddel.ontslag.heeft g .vertegenwoordiging = true ↔ g = .alleenRaden ∨ g = .medeRaden) ∧ (Aanspraakmiddel.zonderEigenLid.heeft g .vertegenwoordiging = true ↔ g ≠ .alleenBurgemeesters) := by
  cases g <;> decide

/-- Ontslaan kan steeds alleen het orgaan dat het lid aanwees; de burgemeester kan niemand aanspreken. -/
theorem ontslag_doorAanwijzer (g : Getroffen) (o : Orgaan) : Aanspraakmiddel.ontslag.heeft g o = (g.aanwijzer .wethouder == some o) ∧ ∀ m : Aanspraakmiddel, m.heeft g .voorzitter = false := by
  refine ⟨by cases g <;> cases o <;> decide, fun m => by cases g <;> rfl⟩

/-- Een geheim bij een deelnemer: volgens art. 87–89 Gemeentewet, of volgens art. 84–86 Provinciewet (art. 41 lid 1 onder b). -/
@[artikel "16" 5, artikel "41" 1]
inductive DeelnemersGeheim where
  | gemeente (g : Gemeentewet.Geheim)
  | provincie (g : Provinciewet.Geheim)
  deriving DecidableEq, Repr

/-- De informatie is aan de raad (art. 88 Gemeentewet) of aan provinciale staten (art. 85 Provinciewet) verstrekt. -/
@[artikel "16" 5, artikel "41" 1]
def DeelnemersGeheim.verstrekt : DeelnemersGeheim → Bool
  | .gemeente g => g.bijRaad
  | .provincie g => g.bijStaten

/-- De raad of provinciale staten kunnen volgens hun eigen wet de geheimhouding opheffen. -/
@[artikel "16" 5, artikel "41" 1]
def DeelnemersGeheim.opTeHeffen : DeelnemersGeheim → Bool
  | .gemeente g => g.kanOpheffen (.orgaan .raad)
  | .provincie g => g.kanOpheffen (.orgaan .staten)

/-- Art. 16 lid 5, eerste zin: mag een bestuurslid de raad of provinciale staten vertellen wat geheim is? Alleen als er ook geheimhouding volgens de wet van de deelnemer is en de informatie volgens die wet is
gegeven. `geheim`: er is geheimhouding opgelegd op grond van art. 23. -/
@[artikel "16" 5, artikel "18", artikel "19" 1, artikel "19" 2, artikel "19" 3, artikel "41" 1]
def magRaadInlichten (geheim : Bool) (bijDeelnemer : Option DeelnemersGeheim) : Bool := !geheim || bijDeelnemer.any (·.verstrekt)

/-- Art. 16 lid 5, tweede zin: de raad of provinciale staten kunnen die geheimhouding pas opheffen als het samenwerkingsverband dat ook heeft gedaan. -/
@[artikel "16" 5]
def raadMagOpheffen (g : DeelnemersGeheim) (samenwerkingsverbandHiefOp : Bool) : Bool := g.opTeHeffen && samenwerkingsverbandHiefOp

/-- **Over het geheim van een samenwerkingsverband zijn raad en provinciale staten niet de baas.** Bij een geheim van het eigen college kunnen zij de geheimhouding zelf opheffen, hier pas na het algemeen
bestuur. -/
theorem geheim_eerstAlgemeenBestuur (g : DeelnemersGeheim) (h : g.verstrekt = true) : g.opTeHeffen = true ∧ raadMagOpheffen g false = false ∧ raadMagOpheffen g true = true ∧
    magRaadInlichten true (some g) = true ∧ magRaadInlichten true none = false ∧ magRaadInlichten false none = true := by
  have ho : g.opTeHeffen = true := by cases g <;> simp_all [DeelnemersGeheim.verstrekt, DeelnemersGeheim.opTeHeffen, Gemeentewet.Geheim.kanOpheffen, Provinciewet.Geheim.kanOpheffen]
  simp [raadMagOpheffen, magRaadInlichten, ho, h]

/-- Heeft het college het geheim niet aan de raad of provinciale staten gegeven, dan mag het bestuurslid het hun ook niet vertellen. -/
theorem geheim_nietVerstrekt (o : Gemeentewet.Informatiehouder) (p : Provinciewet.Informatiehouder) : magRaadInlichten true (some (.gemeente ⟨o, false⟩)) = false ∧
    magRaadInlichten true (some (.provincie ⟨p, false⟩)) = false ∧ magRaadInlichten true (some (.provincie ⟨p, true⟩)) = true := ⟨rfl, rfl, rfl⟩

/-- Art. 17 lid 2: het bestuur geeft de raden alle inlichtingen die zij voor hun taken nodig hebben. -/
@[artikel "17" 2]
def actiefInlichten (v : Vorm) (nodigVoorTaakRaad : Bool) : Bool := v.eigenBestuur && nodigVoorTaakRaad

/-- **De raad hoeft er niet om te vragen, en "openbaar belang" is geen uitvlucht**, net als bij het eigen college (art. 169 lid 2 Gemeentewet). -/
theorem actiefInlichten_alsCollege (v : Vorm) (h : v.eigenBestuur = true) (s : Bool) : actiefInlichten v true = Gemeentewet.Inlichtingenvraag.nodigVoorTaakRaad.moetVerstrekken s ∧
    actiefInlichten v false = false ∧ actiefInlichten .centrum true = false := by cases s <;> cases v <;> first | decide | exact absurd h (by decide)

/-! ## Verantwoording binnen het openbaar lichaam (art. 19a) -/

/-- Art. 19a lid 1 en 2: wat het dagelijks bestuur en elk lid aan het algemeen bestuur schuldig zijn. `overDagelijksBestuur`: het gaat over het bestuur dat zij voerden; `nodig`: inlichtingen die het
algemeen bestuur voor zijn taak nodig heeft. -/
@[artikel "19a" 1, artikel "19a" 2]
def verschuldigdAanAlgemeenBestuur (overDagelijksBestuur nodig : Bool) : Bool × Bool := (overDagelijksBestuur, nodig)

/-- Een besluit van het algemeen bestuur om een lid van het dagelijks bestuur te ontslaan (art. 19a lid 3). -/
@[artikel "19a" 3]
structure Vertrouwensontslag where
  /-- Het lid bezit het vertrouwen niet meer (oordeel van het algemeen bestuur). -/
  vertrouwenWeg : Bool
  lid : Awb.Art4_8_Belanghebbende
  deriving DecidableEq, Repr

/-- Art. 19a lid 3: moet het lid vooraf worden gehoord? Nooit: "artikel 4:8 van de Algemene wet bestuursrecht [is] niet van toepassing". -/
@[artikel "19a" 3]
def Vertrouwensontslag.eerstHoren (o : Vertrouwensontslag) : Bool := (fun artikel4_8Geldt => artikel4_8Geldt && Awb.art4_8_horen o.lid) false

/-- Wat de rechter over een ontslag beoordeelt. -/
@[artikel "19a" 3]
inductive Toetsing where
  /-- "De rechter treedt niet in de beoordeling van de gronden". -/
  | gronden
  /-- De bevoegdheid en de procedure. -/
  | overig
  deriving DecidableEq, Repr

@[inherit_doc Toetsing, artikel "19a" 3]
def Toetsing.doorRechter : Toetsing → Bool
  | .gronden => false
  | .overig => true

/-- **Wie het vertrouwen kwijt is, kan zonder gesprek worden ontslagen, en de rechter kijkt niet naar de reden.** Zonder deze regel had de Awb het lid een zienswijze gegeven. -/
theorem vertrouwensontslag : ∃ b : Awb.Art4_8_Belanghebbende, Awb.art4_8_horen b = true ∧ (Vertrouwensontslag.mk true b).eerstHoren = false ∧ Toetsing.gronden.doorRechter = false ∧ Toetsing.overig.doorRechter = true ∧
    verschuldigdAanAlgemeenBestuur true true = (true, true) := ⟨{ bedenkingenVerwacht := true, steuntOpZijnGegevens := true, nietZelfVerstrekt := true }, by decide⟩

/-! ## Verboden handelingen (art. 20) -/

/-- Art. 20 lid 1–3: mag een bestuurslid dit niet doen? De lijst lijkt op art. 15 Gemeentewet. Anders dan daar mag een lid ook voor het eigen lichaam niet als gemachtigde optreden (onder a), en mag het
niets verhuren behalve onroerende zaken (onder c, 4e). Ontheffing kan alleen van onderdeel c. Bij een gemeenschappelijk orgaan geldt alleen onderdeel a. -/
@[artikel "20" 1, artikel "20" 2, artikel "20" 3]
def verbodenVoorLid (v : Vorm) (h : Gemeentewet.Art15_Handeling) (ontheffing : Bool) : Bool :=
  match h with
  | .advocaatOfAdviseurInGeschil | .gemachtigdeInGeschil _ => v.eigenBestuur
  | h => v.rechtspersoon && Gemeentewet.art15_verboden h ontheffing

/-- **Een bestuurslid is in één ding strenger gebonden dan een raadslid**: hij mag ook niet gemachtigde zijn van zijn eigen openbaar lichaam. Verder valt alles gelijk uit. -/
theorem verboden_vergeleken (h : Gemeentewet.Art15_Handeling) (o : Bool) : verbodenVoorLid .openbaarLichaam h o = (Gemeentewet.art15_verboden h o || h == .gemachtigdeInGeschil false) ∧
    verbodenVoorLid .bedrijfsvoeringsorganisatie h o = verbodenVoorLid .openbaarLichaam h o := by
  cases h with
  | gemachtigdeInGeschil w => cases w <;> cases o <;> decide
  | _ => constructor <;> simp [verbodenVoorLid, Vorm.eigenBestuur, Vorm.rechtspersoon, Gemeentewet.art15_verboden]

/-- Een lid van een gemeenschappelijk orgaan mag er wel zaken mee doen, maar er niet tegen procederen. -/
theorem verboden_orgaan (o : Bool) (x : Gemeentewet.Art15_Overeenkomst) (w : Bool) : verbodenVoorLid .gemeenschappelijkOrgaan (.gaatAan x) o = false ∧
    verbodenVoorLid .gemeenschappelijkOrgaan (.vertegenwoordigtDerdeBij x) o = false ∧ verbodenVoorLid .gemeenschappelijkOrgaan .advocaatOfAdviseurInGeschil o = true ∧
    verbodenVoorLid .gemeenschappelijkOrgaan (.gemachtigdeInGeschil w) o = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 20 lid 4, 41 lid 2, 50a lid 2, 52 lid 2, 74 lid 2, 84 lid 2 en 127 lid 3: welk artikel van de Kieswet bij overtreding geldt: dat van de provincie als er een meedoet, dat van het waterschap als
er alleen waterschappen zijn, anders dat van de raad. -/
@[artikel "20" 4, artikel "41" 2, artikel "50a" 2, artikel "52" 2, artikel "62", artikel "74" 2, artikel "84" 2, artikel "127" 3]
def Hoofdstuk.kieswetartikel (h : Hoofdstuk) : String := if h.metProvincie then "X 7" else if h == .waterschappen then "X 7a" else "X 8"

/-- Per hoofdstuk, van I tot en met VII en XIa. -/
theorem vervallenverklaring_tabel : (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map (·.kieswetartikel) = ["X 8", "X 7", "X 7a", "X 7", "X 8", "X 7", "X 7", "X 8"] := by decide

/-- Art. 20 lid 4: het lid kan van zijn lidmaatschap vervallen worden verklaard, op de voet van de Kieswet. Lid 4 noemt alleen lid 1, dus niet het gemeenschappelijk orgaan van lid 3. -/
@[artikel "20" 4]
def lidmaatschapVervalt (v : Vorm) (h : Gemeentewet.Art15_Handeling) (ontheffing gelegenheidVerdediging beroepAfgelopen : Bool) : Bool :=
  v.rechtspersoon && Kieswet.art_X8_vervallenWerkt (verbodenVoorLid v h ontheffing) gelegenheidVerdediging beroepAfgelopen

/-- **Voor een lid van een gemeenschappelijk orgaan staat er geen sanctie op het verbod.** Bij een openbaar lichaam wel, maar pas na een kans op verdediging en als het beroep voorbij is. -/
theorem sanctie_ontbreekt (a b : Bool) : verbodenVoorLid .gemeenschappelijkOrgaan .advocaatOfAdviseurInGeschil false = true ∧
    lidmaatschapVervalt .gemeenschappelijkOrgaan .advocaatOfAdviseurInGeschil false a b = false ∧ lidmaatschapVervalt .openbaarLichaam .advocaatOfAdviseurInGeschil false a b = (a && b) ∧
    lidmaatschapVervalt .openbaarLichaam (.gaatAan .aannemenVanWerk) true a b = false := by cases a <;> cases b <;> decide

/-! ## Vergoedingen (art. 21) -/

/-- Wat een bestuurslid kan krijgen (art. 21 lid 1 en 2). -/
@[artikel "21" 1, artikel "21" 2]
inductive Bestuursvergoeding where
  /-- Lid 1: tegemoetkoming in de kosten. -/
  | kosten
  /-- Lid 1: vergoeding voor het werk. -/
  | werk
  /-- Lid 2: bijzondere kosten en andere financiële voorzieningen. -/
  | bijzondereKosten
  deriving DecidableEq, Repr

/-- Art. 21 lid 1 en 2: kan dit bestuurslid haar krijgen? Wie wethouder, burgemeester of secretaris is, wordt voor het werk al betaald. `vastgesteld`: bij of krachtens de regeling. -/
@[artikel "21" 1, artikel "21" 2]
def Bestuursvergoeding.kan (b : Bestuursvergoeding) (k : Hoedanigheid) (vastgesteld : Bool) : Bool :=
  vastgesteld && (b != .werk || !(k == .wethouder || k == .burgemeester || k == .gemeentesecretaris))

/-- **Alleen raadsleden en buitenstaanders krijgen iets voor het werk zelf**; onkosten krijgt iedereen vergoed. -/
theorem vergoeding_wie (k : Hoedanigheid) : (Bestuursvergoeding.werk.kan k true = true ↔ k = .raadslid ∨ k = .ander) ∧ Bestuursvergoeding.kosten.kan k true = true ∧
    Bestuursvergoeding.bijzondereKosten.kan k true = true ∧ ∀ b : Bestuursvergoeding, b.kan k false = false := by
  refine ⟨by cases k <;> decide, by cases k <;> decide, by cases k <;> decide, fun b => rfl⟩

/-- De regels van gemeente, provincie of waterschap die voor een hoofdstuk in de plaats komen. -/
@[artikel "41" 1, artikel "50a" 1, artikel "52" 1, artikel "62", artikel "74" 1, artikel "84" 1]
inductive Bronregeling where
  | gemeentewet | provinciewet
  /-- De reglementen van de deelnemende waterschappen. -/
  | reglementen
  /-- Wet openbare lichamen Bonaire, Sint Eustatius en Saba. -/
  | wolbes
  deriving DecidableEq, Repr

/-- Art. 21 lid 4 en 22 lid 1, zoals gelezen in de andere hoofdstukken: van wie de regels over voordelen (onder e en c) en over vergaderingen (onder f en d) komen. Hoofdstuk V leest niets anders, dus daar
geldt de Gemeentewet. -/
@[artikel "21" 4, artikel "22" 1, artikel "41" 1, artikel "50a" 1, artikel "52" 1, artikel "62", artikel "74" 1, artikel "84" 1, artikel "126", artikel "128" 1]
def Hoofdstuk.bron (h : Hoofdstuk) : Bronregeling :=
  if h == .caribisch then .wolbes else if h.metProvincie then .provinciewet else if h == .waterschappen then .reglementen else .gemeentewet

vereist Waterschapswet voor Hoofdstuk.bron omdat "de reglementen van de waterschappen (art. 50a lid 1 onder c en d)"
vereist WetOpenbareLichamenBES art "123" voor Hoofdstuk.bron omdat "vergoedingen (art. 126 onder g)"

/-- Per hoofdstuk, van I tot en met VII en XIa. **Doen gemeenten en provincies samen, dan gelden de provinciale regels.** -/
theorem bron_tabel : (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map (·.bron) = [.gemeentewet, .provinciewet, .reglementen, .provinciewet, .gemeentewet, .provinciewet, .provinciewet, .wolbes] := by decide

/-- Art. 21 lid 4, in de andere hoofdstukken gelezen zoals `Hoofdstuk.bron` zegt: mag een bestuurslid dit krijgen? Met een provincie erbij geldt art. 96 Provinciewet, anders art. 99 Gemeentewet: niets buiten wat de
wet toekent. `none`: de reglementen van waterschappen en de wet voor Caribisch Nederland staan nog niet in Lean. -/
@[artikel "21" 4, artikel "41" 1, artikel "52" 1, artikel "74" 1, artikel "84" 1]
def anderVoordeelMag (h : Hoofdstuk) (v : Gemeentewet.Art99_Voordeel) : Option Bool :=
  match h.bron with
  | .gemeentewet => some v.toegestaan
  | .provinciewet => some (Provinciewet.art96_toegestaan v)
  | .reglementen | .wolbes => none

/-- Een extra vergoeding buiten de wet om mag niet, ook niet met een besluit van het algemeen bestuur; een ander voordeel, zoals een tablet, na goedkeuring wel. **Dat er een provincie meedoet, maakt voor de uitkomst
niet uit.** -/
theorem anderVoordeel (h : Hoofdstuk) (hb : h.bron = .gemeentewet ∨ h.bron = .provinciewet) : anderVoordeelMag h (.vergoeding false) = some false ∧
    anderVoordeelMag h (.anderVoordeel false true true) = some true ∧ anderVoordeelMag h (.anderVoordeel false true false) = some false ∧ anderVoordeelMag h (.vergoeding true) = some true := by
  rcases hb with hb | hb <;> simp only [anderVoordeelMag, hb] <;> decide

/-- Art. 21 lid 3: aan wie het besluit over vergoedingen gaat: gedeputeerde staten. Art. 41, 52, 74 en 84 vervangen hen hier niet, anders dan bij de ontheffing van art. 20 lid 2. -/
@[artikel "21" 3]
def vergoedingsbesluitNaar (h : Hoofdstuk) : Toezichtsorgaan := if h == .caribisch then .rijksvertegenwoordiger else .gedeputeerdeStaten

/-- **Bij een regeling van provincies gaat het besluit over vergoedingen naar een van de deelnemers zelf.** Voor alle andere stukken is de minister er de toezichthouder. -/
theorem vergoedingsbesluit_naarDeelnemer (h : Hoofdstuk) : vergoedingsbesluitNaar h ≠ h.toezicht ↔ h.metProvincie = true := by cases h <;> decide

end Wetgeving.WetGemeenschappelijkeRegelingen
