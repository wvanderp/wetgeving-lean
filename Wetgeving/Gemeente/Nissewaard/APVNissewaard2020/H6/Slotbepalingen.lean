import Basis.VerkeerdeVerwijzing
import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Artikellijst
import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2016.H01.Overgang
import Wetgeving.Rijk.BesluitBuitengewoonOpsporingsambtenaar.H02.Bevoegdheid
import Wetgeving.Rijk.Gemeentewet.H09.Bekendmaking2020
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Gemeente.Nissewaard.ToezichthoudersNissewaard.H01.Aanwijzing

/-!
# Hoofdstuk 6 — Art. 6:2–6:7 Toezicht, binnentreden, overgangs- en slotbepalingen

Brontekst: `bron/tekst/H6.md`. Art. 6:1 (strafbepaling) staat in `Strafbepaling.lean`.
-/

namespace Wetgeving.APVNissewaard2020.H6

open Wetgeving.APVNissewaard2020
open Wetgeving (Looptijd)

/-! ## APV 6:2 Toezichthouders -/

/-- Een besluit van APV 6:2 lid 2. -/
inductive Aanwijzing where
  /-- Een van de gevonden besluiten van Nissewaard (`Wetgeving/Gemeente/Nissewaard/ToezichthoudersNissewaard`).
  `gebiedVanSBB`: de plek ligt in een gebied dat Staatsbosbeheer beheert of bezit. -/
  | bekend (groep : Wetgeving.ToezichthoudersNissewaard.Groep) (gebiedVanSBB : Bool := false)
  /-- Een ander besluit: wie het nam, wanneer het geldt en op welke APV-artikelen het ziet. -/
  | ander (orgaan : Bestuursorgaan) (looptijd : Looptijd) (omvat : ArtId → Bool)

/-- De organen die het besluit namen. -/
def Aanwijzing.organen : Aanwijzing → List Bestuursorgaan
  | .bekend g _ => g.organen.map Bestuursorgaan.vanGemeentewet
  | .ander o _ _ => [o]

/-- Het besluit geldt op de datum en omvat het toezicht op dit APV-artikel. -/
def Aanwijzing.omvat (a : Aanwijzing) (voorschrift : ArtId) (op : Datum) : Bool :=
  match a with
  | .bekend g sbb => Wetgeving.ToezichthoudersNissewaard.omvatApvVoorschrift g op sbb
  | .ander _ l f => l.geldtOp op && f voorschrift

/-- Een persoon die toezicht houdt of opspoort. -/
structure Persoon where
  /-- De functie volgens art. 141 Sv; bij de politie met de aanstelling van de Politiewet 2012. -/
  functie : Wetgeving.WetboekVanStrafvordering.Art141_Functie := .geen
  /-- De functie van buitengewoon opsporingsambtenaar, met titel, feiten en grondgebied. De feiten
  zijn hier APV-artikelen, het grondgebied is een gemeente. -/
  boa : Option (Wetgeving.BesluitBuitengewoonOpsporingsambtenaar.Persoon ArtId String) := none
  /-- In dienst van de gemeente Nissewaard (een feit). -/
  inDienstGemeente : Bool := false
  /-- Lid 2: het besluit waarbij de persoon is aangewezen. -/
  aanwijzing : Option Aanwijzing := none

/-- De aanstelling bij de politie, als die er is. -/
def Persoon.aanstelling (p : Persoon) : Wetgeving.Politiewet2012.Aanstelling :=
  match p.functie with
  | .politie a => a
  | _ => .geen

/-- APV 6:2 lid 1: functionarissen van de Nationale Politie (Politiewet 2012) en boa's in dienst van
de gemeente. De tekst knoopt aan bij de functie; een geldige titel is voor toezicht niet nodig. -/
@[artikel "6:2" 1]
def art6_2_lid1 (p : Persoon) : Bool :=
  Wetgeving.Politiewet2012.functionarisNationalePolitie p.aanstelling ||
    (p.boa.isSome && p.inDienstGemeente)

/-- APV 6:2 lid 2: aangewezen bij een geldend besluit van het college of de burgemeester dat dit
voorschrift omvat. -/
@[artikel "6:2" 2]
def art6_2_lid2 (p : Persoon) (voorschrift : ArtId) (op : Datum) : Bool :=
  p.aanwijzing.any fun a =>
    (a.organen.contains .college || a.organen.contains .burgemeester) && a.omvat voorschrift op

/-- APV 6:2: belast met het toezicht op de naleving van dit voorschrift. -/
@[artikel "6:2"]
def art6_2_toezichthouder (p : Persoon) (voorschrift : ArtId) (op : Datum) : Bool :=
  art6_2_lid1 p || art6_2_lid2 p voorschrift op

/-- Een persoon van APV 6:2 is toezichthouder in de zin van Awb 5:11. Lid 1 wijst bij wettelijk
voorschrift aan, lid 2 krachtens wettelijk voorschrift. -/
theorem art6_2_awb5_11 (p : Persoon) (v : ArtId) (op : Datum) :
    Wetgeving.Awb.art5_11_toezichthouder
      (if art6_2_lid1 p then some .bijWettelijkVoorschrift
        else some (.krachtensWettelijkVoorschrift (art6_2_lid2 p v op)))
      (fun _ : ArtId => true) v = art6_2_toezichthouder p v op := by
  unfold art6_2_toezichthouder Wetgeving.Awb.art5_11_toezichthouder
  cases art6_2_lid1 p <;> simp

/-- Een aanwijzing door de gemeenteraad maakt niemand toezichthouder (lid 2 noemt alleen college en
burgemeester). -/
theorem art6_2_raad_wijst_niet_aan (p : Persoon) (l : Looptijd) (f : ArtId → Bool) (v : ArtId)
    (op : Datum) : art6_2_lid2 { p with aanwijzing := some (.ander .gemeenteraad l f) } v op = false := by
  simp [art6_2_lid2, Aanwijzing.organen]

/-- Een boa die niet bij de gemeente in dienst is, is alleen toezichthouder als hij is aangewezen. -/
theorem art6_2_externe_boa (b) (a : Option Aanwijzing) (v : ArtId) (op : Datum) :
    art6_2_toezichthouder { boa := some b, aanwijzing := a } v op =
      art6_2_lid2 { boa := some b, aanwijzing := a } v op := by
  simp [art6_2_toezichthouder, art6_2_lid1, Persoon.aanstelling,
    Wetgeving.Politiewet2012.functionarisNationalePolitie]

/-- Politie is toezichthouder; de rijksrecherche hoort niet tot de Nationale Politie en is het
niet. -/
example :
    art6_2_toezichthouder { functie := .politie (.politie .politietaak) } ⟨2, 1, .geen⟩ voorbeelddag =
      true ∧
    art6_2_toezichthouder { functie := .politie (.rijksrecherche .politietaak) } ⟨2, 1, .geen⟩
      voorbeelddag = false := by decide

/-- Op de peildatum is iemand van het ROBT toezichthouder voor elk APV-voorschrift, op grond van het besluit van 2026. De aanwijzing van
2023 helpt niet meer: zij is op 14 april 2026 ingetrokken. -/
theorem art6_2_robt (v : ArtId) :
    art6_2_toezichthouder { aanwijzing := some (.bekend .robt2026) } v peildatum = true ∧
    art6_2_toezichthouder { aanwijzing := some (.bekend .medewerkerROBT) } v peildatum = false ∧
    art6_2_toezichthouder { aanwijzing := some (.bekend .medewerkerROBT) } v ⟨2026, 4, 13⟩ = true :=
  ⟨rfl, rfl, rfl⟩

/-- Een ROBT-medewerker is toezichthouder sinds 2 maart 2023; een boa van Staatsbosbeheer alleen in de
gebieden van Staatsbosbeheer. -/
example :
    art6_2_toezichthouder { aanwijzing := some (.bekend .medewerkerROBT) } ⟨2, 1, .geen⟩ voorbeelddag =
      true ∧
    art6_2_toezichthouder { aanwijzing := some (.bekend .medewerkerROBT) } ⟨2, 1, .geen⟩
      ⟨2023, 3, 1⟩ = false ∧
    art6_2_toezichthouder { aanwijzing := some (.bekend .boaStaatsbosbeheer true) } ⟨5, 33, .geen⟩
      voorbeelddag = true ∧
    art6_2_toezichthouder { aanwijzing := some (.bekend .boaStaatsbosbeheer false) } ⟨5, 33, .geen⟩
      voorbeelddag = false := by decide

/-! ## APV 6:3 Binnentreden woningen -/

/-- De belangen die APV 6:3 noemt. Volgens de tekst: "openbare orde of veiligheid of
bescherming van het leven of de gezondheid van personen". -/
@[artikel "6:3"]
inductive Art6_3_Belang where
  | openbareOrde
  | veiligheid
  | levenOfGezondheid
  deriving DecidableEq, Repr

/-- Belast met de opsporing van overtreding van dit APV-voorschrift: als gewone opsporingsambtenaar
(art. 141 Sv) of als boa met titel en akte voor dit feit in Nissewaard (art. 142 Sv en art. 2 Besluit
buitengewoon opsporingsambtenaar). -/
def Persoon.belastMetOpsporing (p : Persoon) (voorschrift : ArtId) (dag : Dag) : Bool :=
  Wetgeving.WetboekVanStrafvordering.art141_opsporingsambtenaar p.functie ||
    p.boa.any fun b => Wetgeving.BesluitBuitengewoonOpsporingsambtenaar.art2_opsporingsbevoegd b
      voorschrift "Nissewaard" dag

/-- Een situatie waarin iemand een woning wil binnentreden. Waartoe een voorschrift "strekt" is
een **open norm** (`voorschriftStrektTot`): parameter, geen definitie. -/
@[artikel "6:3"]
structure Art6_3_Situatie where
  persoon : Persoon
  dag : Dag
  /-- Het APV-artikel waarbij of krachtens welk het voorschrift is gegeven. -/
  voorschrift : ArtId
  woning : Bool := true
  /-- Het voorschrift strekt tot handhaving of bescherming van dit belang. -/
  voorschriftStrektTot : Art6_3_Belang → Bool
  /-- De bewoner geeft toestemming. -/
  toestemmingBewoner : Bool := false

/-- APV 6:3: bevoegd tot binnentreden in een woning **zonder** toestemming van de bewoner.

Dit is de bevoegdheidsgrondslag in de APV. De voorwaarden en vormvereisten volgen uit de Algemene
wet op het binnentreden (`art6_3_rechtmatig`). -/
@[artikel "6:3"]
def art6_3_bevoegd (s : Art6_3_Situatie) : Bool :=
  s.woning && geldend s.voorschrift &&
    (art6_2_toezichthouder s.persoon s.voorschrift (Wetgeving.Kalender.datumVan s.dag) ||
      s.persoon.belastMetOpsporing s.voorschrift s.dag) &&
    (s.voorschriftStrektTot .openbareOrde || s.voorschriftStrektTot .veiligheid ||
      s.voorschriftStrektTot .levenOfGezondheid)

/-- De bevoegdheid hangt niet af van toestemming van de bewoner. -/
theorem art6_3_toestemming_irrelevant (s : Art6_3_Situatie) (b : Bool) :
    art6_3_bevoegd { s with toestemmingBewoner := b } = art6_3_bevoegd s := rfl

/-- Zonder toezichts- of opsporingstaak geen bevoegdheid. -/
theorem art6_3_toezicht_of_opsporing (s : Art6_3_Situatie)
    (ht : art6_2_toezichthouder s.persoon s.voorschrift (Wetgeving.Kalender.datumVan s.dag) = false)
    (ho : s.persoon.belastMetOpsporing s.voorschrift s.dag = false) :
    art6_3_bevoegd s = false := by
  simp [art6_3_bevoegd, ht, ho]

/-- Een voorschrift dat geen van de drie belangen dient (bijv. alleen het uiterlijk aanzien
van de gemeente), geeft geen bevoegdheid. -/
theorem art6_3_ander_belang (s : Art6_3_Situatie) (h : ∀ b, s.voorschriftStrektTot b = false) :
    art6_3_bevoegd s = false := by
  simp [art6_3_bevoegd, h]

/-- Toezicht op een veiligheidsvoorschrift door de politie. -/
@[artikel "6:3"]
def art6_3_voorbeeld : Art6_3_Situatie where
  persoon := { functie := .politie (.politie .politietaak) }
  dag := voorbeelddag.nr
  voorschrift := ⟨2, 16, .geen⟩
  voorschriftStrektTot := (· == .veiligheid)

/-- De politie is bevoegd; een officier van justitie ook, maar dan als opsporingsambtenaar. Een
boa in gemeentedienst zonder titel is bevoegd als toezichthouder; in dienst van een ander niet. Bij
een vervallen artikel (2:20) is er geen bevoegdheid. -/
theorem art6_3_wieBevoegd :
    let zonderTitel : Wetgeving.BesluitBuitengewoonOpsporingsambtenaar.Persoon ArtId String :=
      { boa := ⟨none, fun _ => true, false⟩, bekwaam := true, betrouwbaar := true, akte := none }
    art6_3_bevoegd art6_3_voorbeeld = true ∧
    art6_3_bevoegd { art6_3_voorbeeld with persoon := { functie := .officierVanJustitie } } = true ∧
    art6_3_bevoegd { art6_3_voorbeeld with
      persoon := { boa := some zonderTitel, inDienstGemeente := true } } = true ∧
    art6_3_bevoegd { art6_3_voorbeeld with persoon := { boa := some zonderTitel } } = false ∧
    art6_3_bevoegd { art6_3_voorbeeld with voorschrift := ⟨2, 20, .geen⟩ } = false := by
  decide +kernel

/-- De belangen van art. 149a Gemeentewet, in de termen van APV 6:3. De opsommingen zijn gelijk. -/
@[artikel "6:3"]
def art6_3_belangVan149a : Wetgeving.Gemeentewet.Art149a_Belang → Art6_3_Belang
  | .openbareOrde => .openbareOrde
  | .veiligheid => .veiligheid
  | .levenOfGezondheid => .levenOfGezondheid

/-- APV 6:3 blijft binnen art. 149a Gemeentewet: verleent 6:3 de bevoegdheid, dan strekt het
voorschrift tot een belang waarvoor de raad haar mag verlenen. Of het toezicht of de opsporing
het binnentreden "vereist", is een open norm; de raad heeft dat oordeel met 6:3 gegeven. -/
theorem art6_3_binnen_art149a (s : Art6_3_Situatie) (h : art6_3_bevoegd s = true) :
    Wetgeving.Gemeentewet.art149a_verleenbaar (s.voorschriftStrektTot ∘ art6_3_belangVan149a)
      true = true := by
  simp only [art6_3_bevoegd, Bool.and_eq_true] at h
  simp [Wetgeving.Gemeentewet.art149a_verleenbaar, art6_3_belangVan149a, h.2]

/-! ### APV 6:3 en de Algemene wet op het binnentreden -/

open Wetgeving.AlgemeneWetOpHetBinnentreden in
/-- Het binnentreden op grond van APV 6:3 voldoet ook aan de Algemene wet op het binnentreden:
legitimatie, machtiging en de regels voor de nacht en bij afwezigheid. De bevoegdheid en de dag
komen uit de APV-situatie; de andere feiten uit `b`. -/
@[artikel "6:3"]
def art6_3_rechtmatig (s : Art6_3_Situatie) (b : Binnentreding) : Bool :=
  rechtmatigZonderToestemming { b with bevoegdheid := art6_3_bevoegd s, dag := s.dag }

/-- Zonder de bevoegdheid van APV 6:3 helpt ook een machtiging niet. -/
theorem art6_3_machtigingNietGenoeg (s : Art6_3_Situatie) (b)
    (h : art6_3_bevoegd s = false) : art6_3_rechtmatig s b = false := by
  simp [art6_3_rechtmatig, Wetgeving.AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming, h]

/-- Overdag met een machtiging van de burgemeester van de vorige dag: rechtmatig. Zonder machtiging,
of 's nachts zonder uitdrukkelijke bepaling, niet. -/
example :
    let m : Wetgeving.AlgemeneWetOpHetBinnentreden.Machtiging :=
      { gever := .burgemeester, gegevenOp := voorbeelddag.nr - 1, woningen := [7] }
    let b : Wetgeving.AlgemeneWetOpHetBinnentreden.Binnentreding :=
      { woning := 7, dag := 0, minuut := hm 14 0, doel := .overig, bevoegdheid := false,
        machtiging := some m }
    art6_3_rechtmatig art6_3_voorbeeld b = true ∧
    art6_3_rechtmatig art6_3_voorbeeld { b with machtiging := none } = false ∧
    art6_3_rechtmatig art6_3_voorbeeld { b with minuut := hm 2 0 } = false := by decide +kernel

/-! ### APV 6:3 en art. 12 Grondwet (huisrecht)

APV 6:3 is een geval "krachtens de wet" bepaald (de raad verleent de bevoegdheid op grond van
de Gemeentewet, zie art. 149a) en wijst de binnentreders aan. Dat vult alleen art. 12 lid 1
Grondwet in. De vormvereisten van lid 2 (legitimatie, mededeling van het doel) en het verslag
van lid 3 blijven gelden; de Algemene wet op het binnentreden werkt ze uit. -/

/-- Een binnentreden onder APV 6:3, in de termen van art. 12 Grondwet. -/
@[artikel "6:3"]
def art6_3_binnentreden (s : Art6_3_Situatie) (legitimatieVooraf doelMedegedeeld : Bool)
    (verslag : Wetgeving.Grondwet.Art12_Verslag) : Wetgeving.Grondwet.Art12_Binnentreden where
  woning := s.woning
  toestemmingBewoner := s.toestemmingBewoner
  gevalBijOfKrachtensWet := art6_3_bevoegd s
  aangewezenBijOfKrachtensWet := art6_3_bevoegd s
  legitimatieVooraf := legitimatieVooraf
  doelMedegedeeld := doelMedegedeeld
  verslag := verslag

/-- APV 6:3 vervult art. 12 lid 1 Grondwet: wie onder 6:3 bevoegd is, heeft een grondslag. -/
theorem art6_3_grondwet12_lid1 (s : Art6_3_Situatie) (l d : Bool)
    (v : Wetgeving.Grondwet.Art12_Verslag) (h : art6_3_bevoegd s = true) :
    Wetgeving.Grondwet.art12_lid1_grondslag (art6_3_binnentreden s l d v) = true := by
  simp [Wetgeving.Grondwet.art12_lid1_grondslag, art6_3_binnentreden, h]

/-- Bevoegd onder APV 6:3, met legitimatie, mededeling van het doel en een tijdig verslag: het
binnentreden is in overeenstemming met art. 12 Grondwet. -/
theorem art6_3_grondwet12 (s : Art6_3_Situatie) (h : art6_3_bevoegd s = true) :
    Wetgeving.Grondwet.art12_geoorloofd
      (art6_3_binnentreden s true true .zoSpoedigMogelijkVerstrekt) = true := by
  simp [Wetgeving.Grondwet.art12_geoorloofd, Wetgeving.Grondwet.art12_lid1_grondslag,
    Wetgeving.Grondwet.art12_lid2_vormNageleefd, Wetgeving.Grondwet.art12_lid3_verslagNageleefd,
    art6_3_binnentreden, h]

/-- De bevoegdheid uit APV 6:3 alleen is niet genoeg: zonder voorafgaande legitimatie is het
binnentreden in een woning zonder toestemming in strijd met art. 12 lid 2 Grondwet. -/
theorem art6_3_zonderLegitimatie (s : Art6_3_Situatie) (d : Bool)
    (v : Wetgeving.Grondwet.Art12_Verslag) (hw : s.woning = true)
    (ht : s.toestemmingBewoner = false) :
    Wetgeving.Grondwet.art12_geoorloofd (art6_3_binnentreden s false d v) = false :=
  Wetgeving.Grondwet.art12_lid2_vereist _ (by simp [Wetgeving.Grondwet.art12_zonderToestemming,
    art6_3_binnentreden, hw, ht]) rfl rfl

/-! ## APV 6:6 Inwerkingtreding -/

open Wetgeving.Bekendmakingswet (Plaatsing) in
/-- APV 6:6: de verordening wijst "de dag na de dag van bekendmaking" aan. Art. 142 Gemeentewet, zoals
het in 2020 luidde, bepaalt wat dat oplevert; zonder publicatie in het gemeenteblad treedt zij niet in
werking. Voor latere wijzigingen gelden de wijzigingsbesluiten. -/
@[artikel "6:6"]
def art6_6_inwerkingtreding (p : Plaatsing) : Option Dag :=
  Wetgeving.Gemeentewet.art142_2020_inwerkingtreding p (some (p.datum + 1))

/-- APV 6:6: de verordening geldt op dag `d`. -/
@[artikel "6:6"]
def art6_6_inWerking (p : Wetgeving.Bekendmakingswet.Plaatsing) (d : Dag) : Bool :=
  (art6_6_inwerkingtreding p).any (· ≤ d)

/-- Op de dag van bekendmaking zelf geldt de verordening nog niet; daarna wel. -/
theorem art6_6_na_bekendmaking (b d : Nat) :
    art6_6_inWerking ⟨.gemeenteblad, b⟩ d = decide (b < d) := by
  simp only [art6_6_inWerking, art6_6_inwerkingtreding,
    Wetgeving.Gemeentewet.art142_2020_dagNaBekendmaking, Option.any_some]
  rfl

/-- APV 6:6. Oorspronkelijke bekendmaking in Gemeenteblad 2020, 107666. -/
@[artikel "6:6"]
def art6_6_bekendmaking2020 : Wetgeving.Bekendmakingswet.Plaatsing :=
  ⟨.gemeenteblad, (⟨2020, 4, 28⟩ : Datum).nr⟩

/-- De oorspronkelijke inwerkingtreding is 29 april 2020; dezelfde dag gebruikt
`Wetgeving/Gemeente/Nissewaard/APVNissewaard2016` voor de overgang. -/
theorem art6_6_inwerkingtreding2020 :
    art6_6_inwerkingtreding art6_6_bekendmaking2020 = some (⟨2020, 4, 29⟩ : Datum).nr ∧
    Wetgeving.APVNissewaard2016.inwerkingtredingApv2020 = ⟨2020, 4, 29⟩ := by decide +kernel

/-! ## APV 6:4 Intrekking oude verordening -/

/-- De verordeningen waar hoofdstuk 6 over spreekt. -/
inductive Verordening where
  /-- De voorganger: de APV Nissewaard 2016 (CVDR445575, versie 3). -/
  | apvNissewaardOud
  /-- Deze verordening (6:7). -/
  | apvNissewaard2020
  deriving DecidableEq, Repr

/-- APV 6:4: de oude APV Nissewaard wordt ingetrokken. -/
@[artikel "6:4"]
def art6_4_ingetrokken : Verordening → Bool
  | .apvNissewaardOud => true
  | .apvNissewaard2020 => false

theorem art6_4_alleen_oude : ∀ v, art6_4_ingetrokken v = true ↔ v = .apvNissewaardOud := by
  intro v; cases v <;> simp [art6_4_ingetrokken]

/-- APV 6:4 en 6:6. De intrekking werkt vanaf de oorspronkelijke inwerkingtreding. -/
@[artikel "6:4"]
def art6_4_ingetrokkenOp (p : Wetgeving.Bekendmakingswet.Plaatsing) (d : Dag) (v : Verordening) :
    Bool :=
  art6_4_ingetrokken v && art6_6_inWerking p d

/-- De intrekking sluit aan op de looptijd van versie 3 van de oude APV: op 28 april 2020 gold die nog,
op 29 april niet meer. -/
theorem art6_4_sluitAan :
    let l := Wetgeving.APVNissewaard2016.versie3_looptijd
    [(⟨2020, 4, 28⟩ : Datum), ⟨2020, 4, 29⟩].map (fun d =>
      (l.geldtOp d, art6_4_ingetrokkenOp art6_6_bekendmaking2020 d.nr .apvNissewaardOud)) =
      [(true, false), (false, true)] := by decide +kernel

/-! ## APV 6:5 Overgangsbepaling -/

open Wetgeving.APVNissewaard2016 (Bepaling OudBesluit)

/-- Het artikel van een bepaling, als nummer in de artikellijst. -/
def artIdVan (b : Bepaling) : Option ArtId :=
  let id := ArtId.mk b.hoofdstuk b.nummer
  match b.letter with
  | "" => some (id .geen)
  | "a" => some (id .a)
  | _ => none

/-- De bepaling bestaat in de geldende APV, met het genoemde lid. -/
def bepalingGeldt (b : Bepaling) : Bool :=
  (artIdVan b).any fun a => geldend a && b.lid.all (heeftLid a)

/-- Een besluit voor 6:5 lid 1: de grondslag in de oude APV, de overeenkomstige bepaling in deze APV
(`none`: die is er niet) en de dagen waarop het gold, rekening houdend met intrekking. Of een bepaling
"overeenkomstig" is, is een oordeel per besluit. -/
@[artikel "6:5"]
structure Art6_5_OudBesluit where
  oudeGrondslag : Option Bepaling
  nieuweGrondslag : Option Bepaling
  looptijd : Looptijd
  deriving DecidableEq, Repr

/-- Een van de gevonden besluiten. -/
def Art6_5_OudBesluit.van (b : OudBesluit) : Art6_5_OudBesluit :=
  ⟨some b.oud, some b.nieuw, b.looptijd⟩

/-- APV 6:5 lid 1: een oud besluit geldt als besluit krachtens deze verordening als het berustte op de
oude APV, gold op het moment van inwerkingtreding (6:6) en de nieuwe APV een overeenkomstig besluit
kent. -/
@[artikel "6:5" 1]
def art6_5_lid1_geldtAlsNieuw (inwerkingtreding : Datum) (o : Art6_5_OudBesluit) : Bool :=
  o.oudeGrondslag.isSome && o.looptijd.geldtOp inwerkingtreding && o.nieuweGrondslag.any bepalingGeldt

/-- Een besluit dat vóór de inwerkingtreding was verlopen, wordt niet omgezet. -/
theorem art6_5_lid1_verlopen (i t : Datum) (o : Art6_5_OudBesluit)
    (h : o.looptijd.totEnMet = some t) (ht : t.nr < i.nr) : art6_5_lid1_geldtAlsNieuw i o = false := by
  have hn : ¬ i.nr ≤ t.nr := Nat.not_le.2 ht
  simp [art6_5_lid1_geldtAlsNieuw, Looptijd.geldtOp, h, hn]

/-- Alle gevonden besluiten zijn op 29 april 2020 overgegaan, ook de twee die leden 2–9 niet noemen
(slapen in vrachtauto's en de toezichthouders van Staatsbosbeheer). -/
theorem art6_5_lid1_gevondenBesluiten :
    OudBesluit.alle.all (fun b =>
      art6_5_lid1_geldtAlsNieuw Wetgeving.APVNissewaard2016.inwerkingtredingApv2020 (.van b)) =
      true := by decide +kernel

/-- Zonder overeenkomstige bepaling, of na afloop voor 29 april 2020, gaat een besluit niet over. -/
example :
    let o := Art6_5_OudBesluit.van .aanplakbordenAanwijzing
    art6_5_lid1_geldtAlsNieuw ⟨2020, 4, 29⟩ { o with nieuweGrondslag := none } = false ∧
    art6_5_lid1_geldtAlsNieuw ⟨2020, 4, 29⟩
      { o with looptijd := ⟨⟨2018, 2, 10⟩, some ⟨2020, 4, 28⟩⟩ } = false := by decide +kernel

/-- Een toedeling uit 6:5 leden 2–9. De grondslag die het lid noemt staat bij het besluit
(`OudBesluit.volgensArt6_5`). -/
@[artikel "6:5"]
structure Art6_5_Toedeling where
  lid : Nat
  besluit : OudBesluit
  /-- 'Mede' in lid 6 houdt ruimte voor een overige grondslag. -/
  mede : Bool := false
  deriving DecidableEq, Repr

/-- APV 6:5 leden 2–9. Lid 2 noemt twee leden als grondslag: 2:42 lid 5 voor de borden en lid 7 voor de
regels. Leden 4 en 5 gaan over artikel 1 en artikel 2 van hetzelfde hondenbesluit. -/
@[artikel "6:5"]
def art6_5_toedelingen : List Art6_5_Toedeling := [
  ⟨2, .aanplakbordenAanwijzing, false⟩,
  ⟨2, .aanplakbordenRegels, false⟩,
  ⟨3, .sluitingstijden2020, false⟩,
  ⟨4, .hondenlosloop, false⟩,
  ⟨5, .hondenuitlaat, false⟩,
  ⟨6, .cameratoezicht, true⟩,
  ⟨7, .festiviteiten2020, false⟩,
  ⟨8, .parkerenGroteVoertuigen, false⟩,
  ⟨9, .standplaatsen, false⟩
]

/-- De grondslag die leden 2–9 aan een besluit toedelen, met het lid. De geldingsduur van het besluit
zelf verandert daardoor niet. -/
@[artikel "6:5"]
def art6_5_grondslag (b : OudBesluit) : Option (Nat × Bepaling) :=
  (art6_5_toedelingen.find? (·.besluit == b)).bind fun t => b.volgensArt6_5.map (t.lid, ·)

/-- Leden 2–9 noemen precies de besluiten waarvoor `volgensArt6_5` een grondslag geeft, en elke
grondslag is een geldende bepaling van deze APV. -/
theorem art6_5_grondslagen_bestaan :
    OudBesluit.alle.all (fun b => b.volgensArt6_5.isSome ==
      art6_5_toedelingen.any (·.besluit == b)) = true ∧
    art6_5_toedelingen.all (fun t => t.besluit.volgensArt6_5.any bepalingGeldt) = true := by
  decide +kernel

/-- **Inhoudelijk twijfelachtig** (bevinding 10): alleen bij het standplaatsenbesluit wijkt de
grondslag van leden 2–9 af van de bepaling die met de oude grondslag overeenkomt. Lid 9 noemt 5:18
lid 2 (het aanvraagformulier); de bevoegdheid tot nadere regels staat in lid 5. -/
@[verkeerdeVerwijzing in "6:5" lid 9, staat "5:18" lid 2, bedoeld "5:18" lid 5]
theorem art6_5_lid9_verkeerdLid :
    art6_5_grondslag .standplaatsen = some (9, ⟨5, 18, "", some 2⟩) ∧
    OudBesluit.nieuw .standplaatsen = ⟨5, 18, "", some 5⟩ ∧
    bepalingGeldt (OudBesluit.nieuw .standplaatsen) = true := by decide +kernel

/-- Van de besluiten in leden 2–9 gelden er vier niet meer op de peildatum. -/
theorem art6_5_opPeildatum :
    (art6_5_toedelingen.filter (fun t => !t.besluit.looptijd.geldtOp peildatum)).map (·.lid) =
      [3, 6, 7, 9] := by decide +kernel

/-! ## APV 6:7 Citeertitel -/

/-- APV 6:7: de citeertitel. -/
@[artikel "6:7"]
def art6_7_citeertitel : String := "Algemene plaatselijke verordening Nissewaard 2020"

/-- De citeertitel van een verordening. Voor de oude APV staat alleen de naam in 6:4. -/
@[artikel "6:7"]
def art6_7_naam : Verordening → String
  | .apvNissewaard2020 => art6_7_citeertitel
  | .apvNissewaardOud => "Algemene plaatselijke verordening Nissewaard"

/-- De ingetrokken verordening heeft een andere naam dan deze: 6:4 trekt niet zichzelf in. -/
theorem art6_7_andere_naam : art6_7_naam .apvNissewaardOud ≠ art6_7_naam .apvNissewaard2020 := by
  decide

/-- De naam die 6:4 gebruikt is een **beginstuk** van de nieuwe citeertitel. Daarom is "de
Algemene plaatselijke verordening Nissewaard" in 6:4 niet scherp (bevinding 9). -/
theorem art6_7_oude_naam_is_prefix :
    art6_7_citeertitel = art6_7_naam .apvNissewaardOud ++ " 2020" := by decide

end Wetgeving.APVNissewaard2020.H6
