import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Beslag

/-!
# Wetboek van Strafvordering, Boek 2, titel I, vierde en vijfde afdeling: aangifte, klacht en vervolging (art. 160–167a)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024; art. 160 lid 1 en 167a in de toestand van 1 juli 2026.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr Opsomming)

/-! ## Aangifte -/

/-- Art. 160 lid 1: de misdrijven waarvoor ieder aangifte moet doen. Mensenroof is art. 278 Sr; bij verkrachting noemt het artikel zelf
art. 243, 246, 248 en 250 Sr. -/
@[artikel "160" 1]
def art160_altijd : Opsomming := srs!"92 t/m 110, 243, 246, 248, 250, 278, 287 t/m 294, 296"

/-- Titel VII van Boek 2 Sr (gemeengevaarlijke misdrijven): alleen als er levensgevaar is veroorzaakt. -/
@[artikel "160" 1]
def art160_bijLevensgevaar : Opsomming := srs!"157 t/m 176b"

/-- Wie zou een aangifte in gevaar brengen? (art. 160 lid 2 en 162 lid 3) -/
@[artikel "160" 2]
structure Kennisdrager where
  /-- De aangifte zou hemzelf of iemand voor wie hij zich mag verschonen aan vervolging blootstellen. -/
  gevaarVervolging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 160 lid 1 en 2: moet hij onverwijld aangifte doen? Ook van elk terroristisch misdrijf. -/
@[artikel "160" 1, artikel "160" 2]
def Kennisdrager.aangifteplicht (k : Kennisdrager) (a : Artikelnr) (levensgevaar terroristisch : Bool) : Bool :=
  !k.gevaarVervolging && (art160_altijd.bevat a || (art160_bijLevensgevaar.bevat a && levensgevaar) || terroristisch)

/-- **Zware mishandeling met de dood tot gevolg, foltering of aanranding van een kind geven geen aangifteplicht.** De lijst volgt het delict, niet de
ernst. -/
theorem art160_ontbreekt (k : Kennisdrager) (l : Bool) :
    [sr!"300", sr!"302", sr!"303", sr!"245", sr!"247", sr!"249", sr!"273f"].all (fun a => !k.aangifteplicht a l false) = true := by
  cases k with | mk g => cases g <;> cases l <;> decide

/-- Art. 160 lid 3: ook van een gevangenhouding op een plaats die daar niet wettig voor is. De uitzondering van lid 2 staat vóór lid 3 en noemt
alleen lid 1. -/
@[artikel "160" 3]
def art160_lid3 (gevangenOpOnwettigePlaats : Bool) : Bool := gevangenOpOnwettigePlaats

/-- Art. 161: van elk begaan strafbaar feit mag ieder die er kennis van draagt aangifte of klacht doen. -/
@[artikel "161"]
def art161_bevoegd (kennis : Bool) : Bool := kennis

/-- Een misdrijf dat een overheidscollege of ambtenaar in zijn werk ontdekt (art. 162 lid 1). -/
@[artikel "162" 1]
structure Ambtsontdekking where
  /-- Met de opsporing ervan zelf belast: dan geldt art. 162 niet. -/
  zelfOpsporing : Bool := false
  /-- a: een ambtsmisdrijf (titel XXVIII Sr). -/
  ambtsmisdrijf : Bool := false
  /-- b: door een ambtenaar, met schending van een bijzondere ambtsplicht of gebruik van zijn ambt. -/
  ambtsschending : Bool := false
  /-- c: inbreuk op een regeling die het college uitvoert of bewaakt. -/
  eigenRegeling : Bool := false
  /-- Lid 6: de aangifte is in overleg met de officier beperkt. -/
  beperktLid6 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 162 lid 1, 3, 4 en 6: moet er aangifte volgen? Ook door aangewezen rechtspersonen met een wettelijke taak. Alleen geval c kan worden
beperkt. -/
@[artikel "162" 1, artikel "162" 3, artikel "162" 4, artikel "162" 5, artikel "162" 6]
def Ambtsontdekking.aangifteplicht (a : Ambtsontdekking) (k : Kennisdrager) : Bool :=
  !a.zelfOpsporing && !k.gevaarVervolging && (a.ambtsmisdrijf || a.ambtsschending || (a.eigenRegeling && !a.beperktLid6))

/-- Art. 162 lid 2: desgevraagd geven zij de officier alle inlichtingen over strafbare feiten uit hun werk, ook overtredingen. -/
@[artikel "162" 2]
def art162_inlichtingen (gevraagd zelfOpsporing : Bool) (k : Kennisdrager) : Bool := gevraagd && !zelfOpsporing && !k.gevaarVervolging

/-- Art. 162 lid 7: de voordracht voor een algemene maatregel van bestuur volgt pas twee maanden na bekendmaking van het ontwerp in de Staatscourant.
Dit is geen termijn in de zin van art. 136, maar dezelfde maat is gebruikt. -/
@[artikel "162" 7]
def art162_voordrachtVanaf (bekendmaking : Dag) : Dag := bekendmaking + art136_maand 2

/-- Hoe een aangifte wordt gedaan (art. 163 lid 1, 2 en 4). -/
@[artikel "163" 1, artikel "163" 2, artikel "163" 4]
inductive Aangiftevorm where
  /-- Mondeling: opgeschreven, voorgelezen en ondertekend (of met de reden waarom niet). -/
  | mondeling (opgeschrevenEnOndertekend : Bool)
  | schriftelijk (ondertekend : Bool)
  /-- Elektronisch, via een aangewezen voorziening en voor de toegestane feiten. -/
  | elektronisch (feitToegestaan : Bool)
  deriving DecidableEq, Repr

/-- Art. 163 lid 1, 2, 4 en 8: is de aangifte geldig? In persoon of met een bijzondere schriftelijke volmacht, die aan de akte wordt gehecht. -/
@[artikel "163" 1, artikel "163" 2, artikel "163" 4, artikel "163" 8]
def Aangiftevorm.geldig (inPersoonOfVolmacht : Bool) : Aangiftevorm → Bool
  | .mondeling ok | .schriftelijk ok | .elektronisch ok => inPersoonOfVolmacht && ok

/-- Wat de aangever meekrijgt (art. 163 lid 5–7). -/
@[artikel "163" 5, artikel "163" 6]
inductive Aangiftebewijs where
  | kopie
  /-- Alleen een bevestiging, met de bijzondere redenen. -/
  | bevestigingMetRedenen
  deriving DecidableEq, Repr

@[artikel "163" 5, artikel "163" 6]
def art163_bewijs (onderzoekVergtGeheim : Bool) : Aangiftebewijs := if onderzoekVergtGeheim then .bevestigingMetRedenen else .kopie

/-- Art. 163 lid 3 en 7: taalbijstand bij het doen van aangifte, en op verzoek een vertaling van de bevestiging. **Een vertaling van de aangifte zelf
staat er niet**: wie een kopie krijgt, krijgt haar in het Nederlands. -/
@[artikel "163" 3, artikel "163" 7]
def art163_vertaling (beheerstNederlandsOnvoldoende verzoek : Bool) (b : Aangiftebewijs) : Bool :=
  beheerstNederlandsOnvoldoende && verzoek && b == .bevestigingMetRedenen

/-- Art. 163 lid 9 en 10: de opsporingsambtenaar moet de aangifte opnemen; daarna gaat zij door volgens art. 156. Een aangifte weigeren mag dus
niet. -/
@[artikel "163" 9, artikel "163" 10]
def art163_opnemen (bevoegdeAmbtenaar : Bool) : Bool := bevoegdeAmbtenaar

/-! ## Klacht -/

/-- Een klacht bij een klachtdelict (art. 164 en 165). -/
@[artikel "164" 1, artikel "165" 1]
structure Klacht where
  aangifteGeldig : Bool
  /-- Art. 164 lid 1: een aangifte mét verzoek tot vervolging. -/
  verzoekVervolging : Bool
  doorGerechtigdeOfGemachtigde : Bool
  /-- Art. 165 lid 1: ontvangen door een officier of hulpofficier van justitie. -/
  bijOfficierOfHulpofficier : Bool
  deriving DecidableEq, Repr

/-- Art. 164 en 165: is de klacht geldig? Taal en kopie gaan zoals bij de aangifte (art. 164 lid 2). -/
@[artikel "164" 1, artikel "164" 2, artikel "165" 1, artikel "165" 2]
def Klacht.geldig (k : Klacht) : Bool :=
  k.aangifteGeldig && k.verzoekVervolging && k.doorGerechtigdeOfGemachtigde && k.bijOfficierOfHulpofficier

/-- Een gewone agent kan een aangifte opnemen, maar geen klacht. -/
theorem art165_agent (k : Klacht) (h : k.bijOfficierOfHulpofficier = false) : k.geldig = false := by simp [Klacht.geldig, h]

/-- Art. 165a: klaagt de vertegenwoordiger van een minderjarige vanaf twaalf of een onder curatele gestelde, dan wordt die persoon eerst naar zijn
mening gevraagd, als hij in Nederland is en zijn toestand het toelaat. -/
@[artikel "165a"]
def art165a_vervolgingMag (doorVertegenwoordiger : Bool) (leeftijd : Nat) (onderCuratele inNederland toestandLaatToe gelegenheidGehad : Bool) : Bool :=
  !(doorVertegenwoordiger && (decide (12 ≤ leeftijd) || onderCuratele) && inNederland && toestandLaatToe) || gelegenheidGehad

/-- Art. 166: intrekken gaat bij dezelfde ambtenaren en in dezelfde vorm. De termijn staat in art. 67 Sr. -/
@[artikel "166" 1, artikel "166" 2]
def art166_intrekking (vormAlsKlacht : Bool) : Bool := vormAlsKlacht

/-- Art. 166a: de klacht van een bevriend staatshoofd of regeringslid (art. 87a Sr) kan langs diplomatieke weg, zonder zijn persoonlijke instemming
(lid 3). Intrekken langs die weg kan dertig dagen in plaats van de termijn van art. 67 Sr; de dag van ontvangst bij de regering telt (lid 4). -/
@[artikel "166a" 1, artikel "166a" 2, artikel "166a" 3, artikel "166a" 4]
def art166a_intrekkenTot (ontvangen : Dag) : Dag := uitersteDag ontvangen 30

/-! ## Vervolgen of niet -/

/-- De beslissing na het opsporingsonderzoek (art. 167). -/
@[artikel "167" 1, artikel "167" 2]
inductive Vervolgingskeuze where
  /-- Vervolgen, met een strafbeschikking of anders. -/
  | vervolgen
  /-- Afzien op gronden van algemeen belang (opportuniteitsbeginsel). -/
  | afzien
  /-- Uitstellen onder voorwaarden voor een bepaalde termijn. -/
  | voorwaardelijkUitstel
  deriving DecidableEq, Repr

/-- Art. 167: is deze keuze toegestaan? -/
@[artikel "167" 1, artikel "167" 2]
def Vervolgingskeuze.toegestaan (algemeenBelang voorwaardenEnTermijn : Bool) : Vervolgingskeuze → Bool
  | .vervolgen => true
  | .afzien => algemeenBelang
  | .voorwaardelijkUitstel => voorwaardenEnTermijn

/-- Art. 167a: de misdrijven waarbij een minderjarig slachtoffer vanaf twaalf jaar zijn mening mag geven. -/
@[artikel "167a"]
def art167a_misdrijven : Opsomming := srs!"245 t/m 248, 251"

/-- Art. 167a: hoort de officier de minderjarige? -/
@[artikel "167a"]
def art167a_mening (a : Artikelnr) (leeftijd : Nat) (mogelijk : Bool) : Bool :=
  art167a_misdrijven.bevat a && decide (12 ≤ leeftijd) && decide (leeftijd < 18) && mogelijk

/-- **Alleen kinderen onder de twaalf krijgen hun stem niet**: bij hen gaat het om art. 249 en 250 Sr, en die noemt art. 167a niet. Bij aanranding en
verkrachting van oudere minderjarigen vraagt de officier hun mening. -/
theorem art167a_vanaf12 (l : Nat) : art167a_mening sr!"247" l true = (decide (12 ≤ l) && decide (l < 18)) ∧
    art167a_misdrijven.bevat sr!"249" = false ∧ art167a_misdrijven.bevat sr!"250" = false := by
  refine ⟨?_, by decide, by decide⟩
  simp [art167a_mening, show art167a_misdrijven.bevat sr!"247" = true by decide]

end Wetgeving.WetboekVanStrafvordering
