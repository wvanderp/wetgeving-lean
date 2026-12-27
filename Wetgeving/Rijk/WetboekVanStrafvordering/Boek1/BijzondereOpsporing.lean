import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel IVA, V en VB: bijzondere bevoegdheden tot opsporing (art. 126g–126ui en 126za–126zsa)

Bron: BWBR0001903, toestand van 1 juli 2026.

Het wetboek regelt dezelfde bevoegdheden drie keer: bij verdenking van een misdrijf (IVA), bij een vermoeden van misdrijven in
georganiseerd verband (V) en bij aanwijzingen van een terroristisch misdrijf (VB). Hier staan zij in één tabel: `artikel` geeft
de vindplaats en `eisen` de voorwaarden. Maanden tellen dertig dagen (art. 136).
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- De drie regimes. -/
@[artikel "126g" 1, artikel "126o" 1, artikel "126zd" 1]
inductive Regime where
  /-- Titel IVA: verdenking van een misdrijf. -/
  | verdenking
  /-- Titel V: redelijk vermoeden van ernstige misdrijven in georganiseerd verband. -/
  | georganiseerd
  /-- Titel VB: aanwijzingen van een terroristisch misdrijf. -/
  | terrorisme
  deriving DecidableEq, Repr

inductive Opsporingsbevoegdheid where
  | observatie | infiltratie | pseudokoop | undercoverInwinnen | beslotenPlaats
  /-- Vertrouwelijke communicatie opnemen (afluisteren). -/
  | vertrouwelijkeCommunicatie
  /-- Communicatie via een aanbieder opnemen (tappen). -/
  | tap
  | verkeersgegevens
  /-- Naam, adres, nummer en soort dienst van een gebruiker. -/
  | gebruikersgegevens
  /-- Een onbekend nummer achterhalen met eigen apparatuur. -/
  | nummerbepaling
  | binnendringen
  | identificerendeGegevens
  | gegevens
  | camerabeelden
  /-- Gegevens die pas na de vordering ontstaan. -/
  | toekomstigeGegevens
  /-- Die gegevens direct bij of kort na de verwerking krijgen. -/
  | directeVerstrekking
  /-- Gegevens over godsdienst, ras, politieke gezindheid, gezondheid, seksuele leven of vakbond. -/
  | gevoeligeGegevens
  /-- Berichten van klanten op de computer van een aanbieder. -/
  | opgeslagenBerichten
  | ontsleuteling
  /-- Gegevens laten bewaren die anders verloren gaan. -/
  | bevriezing
  /-- Alleen bij terrorisme: voorwerpen, vervoermiddelen en kleding onderzoeken. -/
  | voorwerpen | vervoermiddelen | kleding
  deriving DecidableEq, Repr

def Opsporingsbevoegdheid.alle : List Opsporingsbevoegdheid :=
  [.observatie, .infiltratie, .pseudokoop, .undercoverInwinnen, .beslotenPlaats, .vertrouwelijkeCommunicatie, .tap,
   .verkeersgegevens, .gebruikersgegevens, .nummerbepaling, .binnendringen, .identificerendeGegevens, .gegevens, .camerabeelden,
   .toekomstigeGegevens, .directeVerstrekking, .gevoeligeGegevens, .opgeslagenBerichten, .ontsleuteling, .bevriezing,
   .voorwerpen, .vervoermiddelen, .kleding]

/-- Waar staat de bevoegdheid in dit regime? -/
def Opsporingsbevoegdheid.artikel : Opsporingsbevoegdheid → Regime → Option String
  | .observatie, r => some (match r with | .verdenking => "126g" | .georganiseerd => "126o" | .terrorisme => "126zd")
  | .infiltratie, r => some (match r with | .verdenking => "126h" | .georganiseerd => "126p" | .terrorisme => "126ze")
  | .pseudokoop, r => some (match r with | .verdenking => "126i" | .georganiseerd => "126q" | .terrorisme => "126zd")
  | .undercoverInwinnen, r => some (match r with | .verdenking => "126j" | .georganiseerd => "126qa" | .terrorisme => "126zd")
  | .beslotenPlaats, r => some (match r with | .verdenking => "126k" | .georganiseerd => "126r" | .terrorisme => "126zd")
  | .vertrouwelijkeCommunicatie, r => some (match r with | .verdenking => "126l" | .georganiseerd => "126s" | .terrorisme => "126zf")
  | .tap, r => some (match r with | .verdenking => "126m" | .georganiseerd => "126t" | .terrorisme => "126zg")
  | .verkeersgegevens, r => some (match r with | .verdenking => "126n" | .georganiseerd => "126u" | .terrorisme => "126zh")
  | .gebruikersgegevens, r => some (match r with | .verdenking => "126na" | .georganiseerd => "126ua" | .terrorisme => "126zi")
  | .nummerbepaling, r => some (match r with | .verdenking => "126nb" | .georganiseerd => "126ub" | .terrorisme => "126zj")
  | .binnendringen, r => some (match r with | .verdenking => "126nba" | .georganiseerd => "126uba" | .terrorisme => "126zpa")
  | .identificerendeGegevens, r => some (match r with | .verdenking => "126nc" | .georganiseerd => "126uc" | .terrorisme => "126zk")
  | .gegevens, r => some (match r with | .verdenking => "126nd" | .georganiseerd => "126ud" | .terrorisme => "126zl")
  | .camerabeelden, .verdenking => some "126nda"
  | .camerabeelden, _ => none
  | .toekomstigeGegevens, r | .directeVerstrekking, r =>
      some (match r with | .verdenking => "126ne" | .georganiseerd => "126ue" | .terrorisme => "126zm")
  | .gevoeligeGegevens, r => some (match r with | .verdenking => "126nf" | .georganiseerd => "126uf" | .terrorisme => "126zn")
  | .opgeslagenBerichten, r => some (match r with | .verdenking => "126ng" | .georganiseerd => "126ug" | .terrorisme => "126zo")
  | .ontsleuteling, r => some (match r with | .verdenking => "126nh" | .georganiseerd => "126uh" | .terrorisme => "126zp")
  | .bevriezing, r => some (match r with | .verdenking => "126ni" | .georganiseerd => "126ui" | .terrorisme => "126zja")
  | .voorwerpen, .terrorisme => some "126zq"
  | .vervoermiddelen, .terrorisme => some "126zr"
  | .kleding, .terrorisme => some "126zs"
  | _, _ => none

/-- Van welk misdrijf de verdenking moet zijn. In titel V is het altijd `ernstigeInbreuk`, in titel VB altijd een terroristisch misdrijf
(waarvoor aanwijzingen genoeg zijn). -/
inductive Drempel where
  | elkMisdrijf
  /-- Een misdrijf van art. 67 lid 1. -/
  | voorlopigeHechtenis
  /-- Zo'n misdrijf dat bovendien "een ernstige inbreuk op de rechtsorde oplevert". -/
  | ernstigeInbreuk
  | terroristisch
  deriving DecidableEq, Repr

/-- Hoe vaak een bevel verlengd kan worden. -/
inductive Verlenging where
  | geen
  | eenmaal
  /-- "Telkens", zonder maximum. -/
  | telkens
  deriving DecidableEq, Repr

/-- De voorwaarden voor een bevoegdheid. -/
structure Eisen where
  /-- De opsporingsambtenaar kan het zelf; anders beveelt of vordert de officier. -/
  zonderOfficier : Bool := false
  drempel : Drempel
  /-- "Indien het onderzoek dit dringend vordert", in plaats van "in het belang van het onderzoek". -/
  dringend : Bool := false
  machtigingRC : Bool := false
  /-- De langste duur van één bevel, in uren; `none`: de wet noemt geen maximum. -/
  duurUren : Option Nat := none
  verlenging : Verlenging := .geen
  deriving DecidableEq, Repr

/-- De drempel in dit regime, gegeven de drempel bij gewone verdenking. -/
def Regime.drempel (r : Regime) (bijVerdenking : Drempel) : Drempel :=
  match r with
  | .verdenking => bijVerdenking
  | .georganiseerd => .ernstigeInbreuk
  | .terrorisme => .terroristisch

/-- **De tabel.** Waar een artikel een ander van overeenkomstige toepassing verklaart, is dat verwerkt. -/
@[artikel "126g" 1, artikel "126g" 4, artikel "126h" 1, artikel "126i" 1, artikel "126j" 1, artikel "126j" 2, artikel "126k" 1,
  artikel "126l" 1, artikel "126l" 4, artikel "126l" 5, artikel "126m" 1, artikel "126m" 5, artikel "126n" 1, artikel "126n" 3,
  artikel "126na" 1, artikel "126nb" 1, artikel "126nb" 3, artikel "126nba" 1, artikel "126nba" 3, artikel "126nba" 4,
  artikel "126nc" 1, artikel "126nd" 1, artikel "126nda" 1, artikel "126ne" 1, artikel "126ne" 3, artikel "126nf" 1, artikel "126nf" 3,
  artikel "126ng" 2, artikel "126ng" 4, artikel "126nh" 1, artikel "126ni" 1, artikel "126ni" 5,
  artikel "126o" 1, artikel "126o" 5, artikel "126p" 1, artikel "126q" 1, artikel "126qa" 1, artikel "126qa" 2, artikel "126r" 1,
  artikel "126s" 1, artikel "126s" 4, artikel "126s" 5, artikel "126t" 1, artikel "126t" 5, artikel "126u" 1, artikel "126u" 3,
  artikel "126ua" 1, artikel "126ub", artikel "126uba" 1, artikel "126uba" 3, artikel "126uc" 1, artikel "126ud" 1,
  artikel "126ue" 1, artikel "126ue" 3, artikel "126uf" 1, artikel "126uf" 2, artikel "126ug" 2, artikel "126ug" 4,
  artikel "126uh" 1, artikel "126ui" 1, artikel "126ui" 2,
  artikel "126zd" 1, artikel "126zd" 5, artikel "126ze" 1, artikel "126zf" 1, artikel "126zf" 4, artikel "126zg" 1, artikel "126zg" 5,
  artikel "126zh" 1, artikel "126zh" 2, artikel "126zi" 1, artikel "126zj", artikel "126zja" 1, artikel "126zja" 2, artikel "126zk" 1,
  artikel "126zl" 1, artikel "126zm" 1, artikel "126zm" 3, artikel "126zn" 1, artikel "126zn" 2, artikel "126zo" 2, artikel "126zo" 3,
  artikel "126zp" 1, artikel "126zpa" 1, artikel "126zpa" 3, artikel "126zq" 1, artikel "126zq" 3, artikel "126zr" 1, artikel "126zr" 3,
  artikel "126zs" 1, artikel "126zs" 3]
def Opsporingsbevoegdheid.eisen (b : Opsporingsbevoegdheid) (r : Regime) : Eisen :=
  let maand := 24 * art136_maand 1
  let week := 24 * 7
  match b with
  | .observatie | .undercoverInwinnen => { drempel := r.drempel .elkMisdrijf, duurUren := some (3 * maand), verlenging := .telkens }
  | .infiltratie => { drempel := r.drempel .ernstigeInbreuk, dringend := true, verlenging := .telkens }
  | .pseudokoop | .beslotenPlaats => { drempel := r.drempel .voorlopigeHechtenis, verlenging := .telkens }
  | .vertrouwelijkeCommunicatie | .tap | .binnendringen =>
      { drempel := r.drempel .ernstigeInbreuk, dringend := true, machtigingRC := true, duurUren := some (4 * week), verlenging := .telkens }
  | .verkeersgegevens => { drempel := r.drempel .voorlopigeHechtenis, duurUren := some (3 * maand), verlenging := .telkens }
  | .gebruikersgegevens | .identificerendeGegevens => { zonderOfficier := true, drempel := r.drempel .elkMisdrijf }
  | .nummerbepaling => { drempel := r.drempel .voorlopigeHechtenis, duurUren := some week }
  | .gegevens | .ontsleuteling => { drempel := r.drempel .voorlopigeHechtenis }
  | .camerabeelden => { zonderOfficier := true, drempel := r.drempel .voorlopigeHechtenis }
  | .toekomstigeGegevens => { drempel := r.drempel .voorlopigeHechtenis, duurUren := some (4 * week), verlenging := .telkens }
  | .directeVerstrekking =>
      { drempel := r.drempel .voorlopigeHechtenis, dringend := true, machtigingRC := true, duurUren := some (4 * week),
        verlenging := .telkens }
  | .gevoeligeGegevens | .opgeslagenBerichten => { drempel := r.drempel .ernstigeInbreuk, dringend := true, machtigingRC := true }
  | .bevriezing => { drempel := r.drempel .ernstigeInbreuk, dringend := true, duurUren := some (24 * 90), verlenging := .eenmaal }
  | .voorwerpen | .vervoermiddelen | .kleding => { drempel := .terroristisch, duurUren := some 12, verlenging := .telkens }

/-- Alle gewone bevoegdheden bestaan in elk regime; alleen de camerabeelden (art. 126nda) hebben in titel V en VB geen tegenhanger, en de
drie fouilleringsbevoegdheden bestaan alleen bij terrorisme. -/
theorem bevoegdheden_overal :
    Opsporingsbevoegdheid.alle.filter (fun b => (b.artikel .verdenking).isNone) = [.voorwerpen, .vervoermiddelen, .kleding] ∧
      Opsporingsbevoegdheid.alle.filter (fun b => (b.artikel .georganiseerd).isNone) =
        [.camerabeelden, .voorwerpen, .vervoermiddelen, .kleding] ∧
      Opsporingsbevoegdheid.alle.filter (fun b => (b.artikel .terrorisme).isNone) = [.camerabeelden] := by decide

/-- **Infiltratie, pseudokoop en het heimelijk betreden van een plaats vragen geen rechter**, in geen enkel regime. De rechter-commissaris
komt er alleen bij te pas als communicatie wordt afgeluisterd, een computer wordt binnengedrongen of gevoelige of opgeslagen
gegevens worden gevorderd. -/
theorem machtiging_wanneer (r : Regime) :
    Opsporingsbevoegdheid.alle.filter (fun b => (b.eisen r).machtigingRC) =
      [.vertrouwelijkeCommunicatie, .tap, .binnendringen, .directeVerstrekking, .gevoeligeGegevens, .opgeslagenBerichten] := by
  cases r <;> decide

/-- **Voor infiltratie noemt de wet geen langste duur.** Het bevel moet de geldigheidsduur vermelden, maar die is vrij. Observeren, een
veel lichter middel, kan hoogstens drie maanden per bevel. -/
theorem infiltratie_geenMaximum (r : Regime) :
    (Opsporingsbevoegdheid.infiltratie.eisen r).duurUren = none ∧ (Opsporingsbevoegdheid.observatie.eisen r).duurUren = some 2160 := by
  cases r <;> decide

/-! ## Toepassing -/

/-- De zaak waarin een bevoegdheid wordt gebruikt. -/
structure Opsporingszaak where
  regime : Regime
  /-- Het misdrijf waarvan iemand wordt verdacht of dat in het verband wordt beraamd. -/
  feit : Feit
  ernstigeInbreuk : Bool := false
  /-- Er zijn aanwijzingen van een terroristisch misdrijf (art. 83 Sr). -/
  terroristisch : Bool := false
  deriving DecidableEq, Repr

/-- Wordt de drempel gehaald? -/
@[artikel "126g" 2, artikel "126o" 1]
def Drempel.gehaald (z : Opsporingszaak) : Drempel → Bool
  | .elkMisdrijf => z.feit.soort == .misdrijf
  | .voorlopigeHechtenis => z.feit.voorlopigeHechtenis
  | .ernstigeInbreuk => z.feit.voorlopigeHechtenis && z.ernstigeInbreuk
  | .terroristisch => z.terroristisch

/-- Een concrete inzet van een bevoegdheid. -/
structure Inzet where
  bevoegdheid : Opsporingsbevoegdheid
  zaak : Opsporingszaak
  bevelOfficier : Bool := true
  belang : Bool := true
  dringend : Bool := false
  machtigingRC : Bool := false
  /-- De duur van dit bevel in uren. -/
  duurUren : Nat := 0
  /-- Hoeveel keer is dit bevel al verlengd? -/
  verlengingen : Nat := 0
  deriving DecidableEq, Repr

def Verlenging.toegestaan (v : Verlenging) (aantal : Nat) : Bool :=
  match v with
  | .geen => aantal == 0
  | .eenmaal => decide (aantal ≤ 1)
  | .telkens => true

/-- **Is de inzet toegestaan?** Bevoegde functionaris, drempel, noodzaak, machtiging en duur. -/
def Inzet.toegestaan (i : Inzet) : Bool :=
  let e := i.bevoegdheid.eisen i.zaak.regime
  (i.bevoegdheid.artikel i.zaak.regime).isSome && (e.zonderOfficier || i.bevelOfficier) && e.drempel.gehaald i.zaak && i.belang &&
    (!e.dringend || i.dringend) && (!e.machtigingRC || i.machtigingRC) && e.duurUren.all (fun m => decide (i.duurUren ≤ m)) &&
    e.verlenging.toegestaan i.verlengingen

/-- **Tappen zonder rechter kan nooit**, ook niet bij terrorisme en ook niet bij spoed (dan is de machtiging mondeling, niet afwezig). -/
theorem tap_nooitZonderRechter (i : Inzet) (b : i.bevoegdheid = .tap) (m : i.machtigingRC = false) : i.toegestaan = false := by
  simp [Inzet.toegestaan, b, m, Opsporingsbevoegdheid.eisen]

/-- **Bij terrorisme telt de verdenking niet meer.** Voor elke bevoegdheid volstaan aanwijzingen van een terroristisch misdrijf; of iemand
verdachte is, speelt geen rol. -/
theorem terrorisme_drempel (b : Opsporingsbevoegdheid) : (b.eisen .terrorisme).drempel = .terroristisch := by cases b <;> rfl

/-- Gegevens laten bevriezen kan samen hoogstens honderdtachtig dagen (art. 126ni lid 1 en 5). -/
theorem bevriezing_maximum (i : Inzet) (b : i.bevoegdheid = .bevriezing) (h : i.toegestaan = true) :
    (i.verlengingen + 1) * i.duurUren ≤ 24 * 180 := by
  have h1 : i.duurUren ≤ 2160 ∧ i.verlengingen ≤ 1 := by
    simp only [Inzet.toegestaan, b, Opsporingsbevoegdheid.eisen, Verlenging.toegestaan, Option.all_some, Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩
  have h2 : i.verlengingen = 0 ∨ i.verlengingen = 1 := by omega
  rcases h2 with e | e <;> rw [e] <;> omega

/-- Een misdrijf waarop geen voorlopige hechtenis staat: wat blijft er over? Observeren, undercover inwinnen, en gebruikers- en
identificerende gegevens; de zwaardere middelen niet. -/
theorem lichtMisdrijf_middelen :
    Opsporingsbevoegdheid.alle.filter (fun b => (b.artikel .verdenking).isSome && (b.eisen .verdenking).drempel == .elkMisdrijf) =
      [.observatie, .undercoverInwinnen, .gebruikersgegevens, .identificerendeGegevens] := by decide

/-! ## Vorm van bevel en machtiging -/

/-- Een mondeling bevel (art. 126g lid 6, 126nb lid 2, 126nc lid 5, 126nd lid 4, 126ni lid 3 en gelijke bepalingen, en art. 126za). -/
@[artikel "126g" 6, artikel "126i" 5, artikel "126j" 6, artikel "126k" 3, artikel "126l" 6, artikel "126l" 7, artikel "126nb" 2,
  artikel "126nba" 5, artikel "126nc" 5, artikel "126nd" 4, artikel "126nda" 3, artikel "126ni" 3, artikel "126q" 5, artikel "126qa" 5,
  artikel "126r" 3, artikel "126s" 6, artikel "126s" 7, artikel "126za" 1, artikel "126za" 3, artikel "126zb" 1]
structure MondelingBevel where
  regime : Regime
  bevoegdheid : Opsporingsbevoegdheid
  dringend : Bool
  gegeven : Dag
  opSchrift : Dag
  /-- Bij afluisteren: er wordt een woning betreden (art. 126l lid 6 en 7, 126s lid 6 en 7). -/
  inWoning : Bool := false
  /-- Het gaat om een verlenging. -/
  verlenging : Bool := false
  /-- Titel VB: het bevel is "onverwijld" op schrift gesteld (art. 126za lid 1). -/
  onverwijld : Bool := false
  deriving DecidableEq, Repr

/-- Mag het bevel mondeling? In titel IVA en V bij dringende noodzaak, mits binnen drie dagen op schrift; niet voor het betreden van een
woning bij afluisteren en niet voor de verlenging van een infiltratie. In titel VB volstaat elk mondeling bevel dat onverwijld op
schrift is gesteld, en bij de fouilleringsbevoegdheden is schrift niet nodig (aantekening in het proces-verbaal). -/
@[artikel "126g" 6, artikel "126h" 6, artikel "126p" 5, artikel "126l" 6, artikel "126l" 7, artikel "126za" 1, artikel "126za" 3,
  artikel "126zq" 3]
def MondelingBevel.geldig (m : MondelingBevel) : Bool :=
  match m.regime with
  | .terrorisme => m.onverwijld || m.bevoegdheid == .voorwerpen || m.bevoegdheid == .vervoermiddelen || m.bevoegdheid == .kleding
  | _ => m.dringend && tijdig m.gegeven 3 m.opSchrift && !(m.bevoegdheid == .vertrouwelijkeCommunicatie && m.inWoning) &&
      !(m.bevoegdheid == .infiltratie && m.verlenging)

/-- Wijzigen, aanvullen, verlengen en beëindigen: schriftelijk en gemotiveerd (art. 126g lid 8), en met een nieuwe machtiging als de
bevoegdheid er een vraagt (art. 126l lid 6, 126nba lid 5, 126zb lid 3). Beëindigen vraagt nooit een machtiging. -/
@[artikel "126g" 8, artikel "126l" 6, artikel "126s" 6, artikel "126nba" 5, artikel "126ne" 2, artikel "126ue" 2, artikel "126zm" 2,
  artikel "126n" 5, artikel "126u" 5, artikel "126za" 5, artikel "126zb" 3, artikel "126q" 5, artikel "126p" 5]
def Opsporingsbevoegdheid.wijzigenMag (b : Opsporingsbevoegdheid) (r : Regime) (machtigingRC beeindiging : Bool) : Bool :=
  beeindiging || !(b.eisen r).machtigingRC || machtigingRC

/-- Art. 126g lid 7: het bevel eindigt zodra de voorwaarden niet meer zijn vervuld, ook als de termijn nog loopt. In titel VB staat die
plicht alleen bij de tap, verkeersgegevens en toekomstige gegevens. Voor het binnendringen in een computer staat zij nergens. -/
@[artikel "126g" 7, artikel "126h" 6, artikel "126l" 6, artikel "126n" 5, artikel "126ne" 2, artikel "126zm" 2]
def beeindigingsplicht (b : Opsporingsbevoegdheid) (r : Regime) : Bool :=
  match r with
  | .terrorisme => b == .toekomstigeGegevens || b == .directeVerstrekking || b == .verkeersgegevens || b == .tap
  | _ => !([.gebruikersgegevens, .nummerbepaling, .identificerendeGegevens, .gegevens, .camerabeelden, .gevoeligeGegevens,
      .opgeslagenBerichten, .ontsleuteling, .bevriezing, .binnendringen] : List Opsporingsbevoegdheid).contains b

/-- **Voor observatie en infiltratie bij terrorisme zegt de wet niet dat zij moeten stoppen als de aanwijzingen vervallen.** Bij gewone
verdenking staat dat er wel. -/
theorem beeindiging_nietBijTerrorisme : beeindigingsplicht .infiltratie .terrorisme = false ∧
    beeindigingsplicht .observatie .terrorisme = false ∧ beeindigingsplicht .infiltratie .verdenking = true ∧
    beeindigingsplicht .observatie .verdenking = true := by decide

/-- **Ook het binnendringen in een computer kent geen plicht om te stoppen**: art. 126nba verwijst, anders dan de tap, niet naar art. 126g
lid 7. Het bevel loopt dan tot het einde van de vier weken. -/
theorem beeindiging_nietBijBinnendringen (r : Regime) : beeindigingsplicht .binnendringen r = false := by cases r <;> decide

/-- Wat een schriftelijk bevel vermeldt. -/
@[artikel "126g" 5, artikel "126h" 3, artikel "126i" 3, artikel "126j" 3, artikel "126k" 2, artikel "126l" 3, artikel "126m" 2,
  artikel "126n" 4, artikel "126na" 3, artikel "126nb" 3, artikel "126nba" 2, artikel "126nc" 4, artikel "126nc" 6, artikel "126nd" 3,
  artikel "126nd" 5, artikel "126nda" 4, artikel "126nf" 4, artikel "126ni" 3, artikel "126ni" 4,
  artikel "126o" 4, artikel "126p" 3, artikel "126q" 3, artikel "126qa" 3, artikel "126r" 2, artikel "126s" 3, artikel "126t" 2,
  artikel "126u" 4, artikel "126ua" 3, artikel "126uba" 2, artikel "126uc" 3, artikel "126ud" 3, artikel "126uf" 3, artikel "126ui" 2,
  artikel "126za" 2, artikel "126zb" 2, artikel "126ze" 3, artikel "126zf" 3, artikel "126zg" 2, artikel "126zpa" 2]
inductive Bevelvermelding where
  /-- Het misdrijf (en de verdachte), het georganiseerd verband of het terroristisch misdrijf. -/
  | grondslag
  /-- Feiten en omstandigheden waaruit blijkt dat de voorwaarden zijn vervuld. -/
  | voorwaarden
  /-- De persoon, groep, plaats, gebruiker, computer of gegevens. -/
  | voorwerp
  | uitvoering
  /-- Geldigheidsduur, tijdstip of periode. -/
  | duur
  deriving DecidableEq, Repr

/-- De grondslag per regime. -/
def Regime.grondslag : Regime → String
  | .verdenking => "het misdrijf en indien bekend de verdachte"
  | .georganiseerd => "een omschrijving van het georganiseerd verband"
  | .terrorisme => "het terroristisch misdrijf"

/-- Is het bevel volledig? De wijze van uitvoering hoeft bij terrorisme alleen bij infiltratie vermeld (art. 126za lid 2: "kan"). -/
@[artikel "126za" 2, artikel "126ze" 3]
def bevelVolledig (b : Opsporingsbevoegdheid) (r : Regime) (vermeld : List Bevelvermelding) : Bool :=
  [Bevelvermelding.grondslag, .voorwaarden, .voorwerp, .duur].all vermeld.contains &&
    ((r == .terrorisme && b != .infiltratie) || vermeld.contains .uitvoering)

/-! ## Grenzen per bevoegdheid -/

/-- Art. 126g lid 2, 126o lid 2 en 126zd lid 3: bij observatie een besloten plaats (geen woning) betreden. Bij gewone verdenking alleen bij
een ernstige inbreuk. -/
@[artikel "126g" 2, artikel "126o" 2, artikel "126zd" 3]
def observatie_beslotenPlaats (z : Opsporingszaak) (woning : Bool) : Bool :=
  !woning && (z.regime.drempel .ernstigeInbreuk).gehaald z

/-- Art. 126g lid 3, 126o lid 3 en 126zd lid 4: een technisch hulpmiddel bij observatie. Niet voor vertrouwelijke communicatie, en op een
persoon alleen met zijn toestemming of als de computer die hij draagt wordt binnengedrongen (art. 126nba lid 1 onder c en de
parallelle bepalingen). -/
@[artikel "126g" 3, artikel "126o" 3, artikel "126zd" 4]
def observatie_hulpmiddel (neemtVertrouwelijkeCommunicatieOp opPersoon toestemming viaBinnendringen : Bool) : Bool :=
  !neemtVertrouwelijkeCommunicatieOp && (!opPersoon || toestemming || viaBinnendringen)

/-- **Uitlokverbod** (art. 126h lid 2, 126i lid 2 en gelijke bepalingen): niemand mag tot andere strafbare feiten worden gebracht dan waarop
zijn opzet al was gericht. -/
@[artikel "126h" 2, artikel "126i" 2, artikel "126p" 2, artikel "126q" 2, artikel "126zd" 2, artikel "126ze" 2]
def uitlokverbod (opzetVooraf : Bool) : Bool := opzetVooraf

/-- Art. 126h lid 1, 126j lid 1, 126l lid 1 en gelijke bepalingen: welke opsporingsambtenaar mag dit uitvoeren? Infiltreren en undercover
inwinnen: politie, marechaussee, bijzondere opsporingsdienst en boa's; afluisteren: niet door boa's. Bij terrorisme noemt de wet geen
beperking. -/
@[artikel "126h" 1, artikel "126j" 1, artikel "126l" 1, artikel "126p" 1, artikel "126qa" 1, artikel "126s" 1]
def uitvoerderToegestaan (b : Opsporingsbevoegdheid) (r : Regime) (functie : Art141_Functie) (boa : Bool) : Bool :=
  let gewoon := art141_opsporingsambtenaar functie && functie != .officierVanJustitie
  match r, b with
  | .terrorisme, _ => art141_opsporingsambtenaar functie || boa
  | _, .infiltratie | _, .undercoverInwinnen => gewoon || boa
  | _, .vertrouwelijkeCommunicatie => gewoon
  | _, _ => art141_opsporingsambtenaar functie || boa

/-- Een buitenlandse ambtenaar kan observeren, infiltreren, pseudokopen en undercover inwinnen; bij terrorisme als een algemene maatregel van
bestuur hem gelijkstelt (art. 126zc), en dan ook bij infiltratie, maar niet voor een besloten plaats. -/
@[artikel "126g" 9, artikel "126h" 4, artikel "126h" 5, artikel "126i" 4, artikel "126j" 4, artikel "126j" 5, artikel "126o" 6, artikel "126p" 4,
  artikel "126q" 4, artikel "126qa" 4, artikel "126zc"]
def vreemdeAmbtenaar_mag (voldoetAanEisen : Bool) (b : Opsporingsbevoegdheid) : Bool :=
  voldoetAanEisen && [Opsporingsbevoegdheid.observatie, .infiltratie, .pseudokoop, .undercoverInwinnen].contains b

/-- Waar wordt afgeluisterd (art. 126l lid 2). -/
inductive Afluisterplaats where
  | openbaar | besloten | woning
  deriving DecidableEq, Repr

/-- De straf in jaren die nodig is om voor het afluisteren een woning te betreden: acht bij verdenking, zes in georganiseerd verband, geen bij
terrorisme. -/
@[artikel "126l" 2, artikel "126s" 2, artikel "126zf" 2]
def Regime.woningJaren : Regime → Option Nat
  | .verdenking => some 8
  | .georganiseerd => some 6
  | .terrorisme => none

/-- Art. 126l lid 2, 126s lid 2 en 126zf lid 2: mag de plaats worden betreden om af te luisteren? Een woning alleen als het onderzoek dat
dringend vordert, het misdrijf zwaar genoeg is en de machtiging het uitdrukkelijk zegt. De eis van art. 2 lid 1 van de Algemene wet op
het binnentreden (een machtiging aan de binnentreder) geldt dan niet. -/
@[artikel "126l" 2, artikel "126l" 4, artikel "126s" 2, artikel "126s" 4, artikel "126zf" 2]
def Afluisterplaats.betreden (z : Opsporingszaak) (dringend uitdrukkelijkInMachtiging : Bool) : Afluisterplaats → Bool
  | .openbaar | .besloten => true
  | .woning => dringend && uitdrukkelijkInMachtiging && z.regime.woningJaren.all z.feit.jarenOfMeer

/-- **Een feit waarop zes jaar staat opent de woning alleen in georganiseerd verband.** Dezelfde microfoon mag bij een alleen handelende
verdachte niet in huis. -/
theorem afluisteren_zesJaar (f : Feit) (h6 : f.jarenOfMeer 6 = true) (h8 : f.jarenOfMeer 8 = false) :
    Afluisterplaats.woning.betreden { regime := .georganiseerd, feit := f } true true = true ∧
      Afluisterplaats.woning.betreden { regime := .verdenking, feit := f } true true = false := by
  simp [Afluisterplaats.betreden, Regime.woningJaren, h6, h8]

/-- Art. 126l lid 8, 126s lid 8, 126zf lid 5 (en via verwijzing voor de tap): het proces-verbaal volgt binnen drie dagen. -/
@[artikel "126l" 8, artikel "126s" 8, artikel "126zf" 5]
def opnameProcesverbaal_opTijd (opname procesverbaal : Dag) : Bool := tijdig opname 3 procesverbaal

/-! ### Communicatie -/

/-- Art. 126m lid 3 en 4 en gelijke bepalingen: moet de aanbieder erbij worden betrokken? Bij openbare netwerken met een vordering tot
medewerking; anders krijgt de aanbieder de gelegenheid. Niet als dat niet kan of de strafvordering zich verzet. -/
@[artikel "126m" 3, artikel "126m" 4, artikel "126t" 3, artikel "126t" 4, artikel "126zg" 3, artikel "126zg" 4]
def tap_viaAanbieder (mogelijk belangVerzet : Bool) : Bool := mogelijk && !belangVerzet

/-- Art. 126m lid 6–8, 126nh, 126t lid 6–8, 126uh en 126zp: ontsleutelen vorderen van wie de sleutel vermoedelijk kent. Nooit van de
verdachte; verschoners hoeven niet mee te werken (art. 96a lid 3). Bij een tap is een machtiging nodig (art. 126m lid 8). -/
@[artikel "126m" 6, artikel "126m" 7, artikel "126m" 8, artikel "126nh" 1, artikel "126nh" 2, artikel "126t" 6, artikel "126t" 7,
  artikel "126t" 8, artikel "126uh" 1, artikel "126uh" 2, artikel "126zp" 1, artikel "126zp" 2]
def ontsleutelplicht (vermoedelijkeKennis verdachte vrijgesteld bijTap machtigingRC : Bool) : Bool :=
  vermoedelijkeKennis && !verdachte && !vrijgesteld && (!bijTap || machtigingRC)

/-- Art. 126m lid 9 en gelijke bepalingen: onderwerpen die bij of krachtens algemene maatregel van bestuur geregeld (kunnen) worden. -/
@[artikel "126m" 9, artikel "126n" 6, artikel "126na" 4, artikel "126nba" 8, artikel "126nba" 9, artikel "126nc" 7, artikel "126nd" 7,
  artikel "126t" 9, artikel "126u" 6, artikel "126ua" 4, artikel "126za" 4, artikel "126zq" 4, artikel "126zs" 4]
def nadereRegels : List String :=
  ["bevelen en vorderingen bij een tap", "vorderen van gegevens", "deskundigheid bij binnendringen", "vastlegging bij binnendringen",
   "gegevens op een onbekende plaats", "vermeldingen in bevelen", "veiligheidsrisicogebieden", "onderzoek aan kleding"]

/-- Art. 126ma, 126ta en 126zga: de gebruiker is in het buitenland. Schrijft een verdrag het voor, dan is instemming van die staat nodig:
vóór de tap als het al bekend was, anders alsnog. -/
@[artikel "126ma" 1, artikel "126ma" 2, artikel "126ta" 1, artikel "126ta" 2, artikel "126zga" 1, artikel "126zga" 2]
def tapBuitenland_magBeginnen (bekendInBuitenland verdragSchrijftVoor instemming : Bool) : Bool :=
  !bekendInBuitenland || !verdragSchrijftVoor || instemming

/-- Art. 126ma lid 3 en gelijke bepalingen: een bevel is ook mogelijk als een andere staat het nodig heeft om te kunnen helpen. -/
@[artikel "126ma" 3, artikel "126ta" 3, artikel "126zga" 3]
def tapVoorRechtshulp (bestaanBevelNodigVoorVerzoek : Bool) : Bool := bestaanBevelNodigVoorVerzoek

/-- Een vordering van gegevens (art. 126n–126nd en gelijke bepalingen). -/
structure Gegevensvordering where
  bevoegdheid : Opsporingsbevoegdheid
  /-- Gericht tot de verdachte. -/
  aanVerdachte : Bool := false
  /-- De aangesprokene kan zich verschonen (art. 96a lid 3). -/
  vrijgesteld : Bool := false
  /-- De gegevens zijn gevoelig (art. 126nd lid 2, derde zin). -/
  gevoelig : Bool := false
  /-- De vordering betreft iemand met recht op bronbescherming (art. 218a). -/
  bronbescherming : Bool := false
  machtigingRC : Bool := false
  deriving DecidableEq, Repr

/-- Art. 126n lid 2, 126nc lid 3, 126nd lid 2, 126nda lid 2 en gelijke bepalingen: mag de vordering zo worden gedaan? Nooit tot de verdachte,
geen gevoelige gegevens (behalve met art. 126nf), en bij bronbescherming met een machtiging. -/
@[artikel "126n" 2, artikel "126nc" 3, artikel "126nd" 2, artikel "126nda" 2, artikel "126nf" 2, artikel "126ng" 3, artikel "126u" 2,
  artikel "126uc" 2, artikel "126ud" 2, artikel "126uf" 2, artikel "126ug" 3, artikel "126zk" 2, artikel "126zl" 2, artikel "126zn" 2,
  artikel "126zo" 3]
def Gegevensvordering.mag (v : Gegevensvordering) : Bool :=
  !v.aanVerdachte && (!v.gevoelig || v.bevoegdheid == .gevoeligeGegevens) &&
    (!(v.bronbescherming && [Opsporingsbevoegdheid.verkeersgegevens, .gebruikersgegevens, .gegevens, .camerabeelden,
      .toekomstigeGegevens].contains v.bevoegdheid) || v.machtigingRC)

/-- Moet de aangesprokene voldoen? -/
def Gegevensvordering.verplicht (v : Gegevensvordering) : Bool := v.mag && !v.vrijgesteld

/-- **Een gezondheidsgegeven kan alleen met art. 126nf worden gevorderd**, en dus nooit zonder machtiging van de rechter-commissaris. -/
theorem gevoelig_alleenMetRechter (v : Gegevensvordering) (r : Regime) (g : v.gevoelig = true) (h : v.mag = true) :
    (v.bevoegdheid.eisen r).machtigingRC = true := by
  simp only [Gegevensvordering.mag, g, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.2]; rfl

/-- Identificerende gegevens (art. 126nc lid 2). -/
@[artikel "126nc" 2]
inductive Identificerend where
  | naamAdresWoonplaats | geboortedatumGeslacht | administratiefKenmerk
  /-- d: van een rechtspersoon de naam, adressen, rechtsvorm en vestigingsplaats, in plaats van a en b. -/
  | rechtspersoon
  deriving DecidableEq, Repr

/-- Geldt dit soort gegeven voor deze persoon? -/
@[artikel "126nc" 2]
def Identificerend.van (rechtspersoon : Bool) : Identificerend → Bool
  | .naamAdresWoonplaats | .geboortedatumGeslacht => !rechtspersoon
  | .administratiefKenmerk => true
  | .rechtspersoon => rechtspersoon

/-- Art. 126nd lid 6: gegevens vorderen bij een ánder strafbaar feit, met voorafgaande machtiging. Titel V en VB kennen dit niet. -/
@[artikel "126nd" 6]
def gegevens_lichtFeit (f : Feit) (belang machtigingRC : Bool) : Bool := !f.voorlopigeHechtenis && belang && machtigingRC

/-- **Zelfs bij een overtreding kan de officier zo gegevens opvragen**, waar identificerende gegevens (art. 126nc) een misdrijf vragen. -/
theorem art126nd_overtreding (f : Feit) (h : f.soort = .overtreding) : gegevens_lichtFeit f true true = true ∧
    (Opsporingsbevoegdheid.identificerendeGegevens.eisen .verdenking).drempel.gehaald { regime := .verdenking, feit := f } = false := by
  simp [gegevens_lichtFeit, Feit.voorlopigeHechtenis, h, Opsporingsbevoegdheid.eisen, Regime.drempel, Drempel.gehaald]

/-- Art. 126na lid 2, 126ua lid 2 en 126zi lid 2: de aanbieder moet de gegevens zelf achterhalen als hij ze niet heeft en ze nodig zijn voor
een tap of verkeersgegevens; alleen de officier kan dat vorderen. -/
@[artikel "126na" 2, artikel "126ua" 2, artikel "126zi" 2, artikel "126zi" 3]
def achterhaalplicht (onbekend : Bool) (nodigVoor : Opsporingsbevoegdheid) (r : Regime) : Bool :=
  onbekend && (artikelen r).contains (nodigVoor.artikel r)
where
  /-- De artikelen die het lid noemt. -/
  artikelen : Regime → List (Option String)
    | .verdenking => [some "126m", some "126n"]
    | .georganiseerd => [some "126t", some "126u"]
    | .terrorisme => [some "126zf", some "126zg"]

/-- **Art. 126zi lid 2 is een plaats verschoven.** Het noemt art. 126zf (afluisteren) en 126zg (tap), waar de parallelle bepalingen de tap en
de verkeersgegevens noemen. Bij terrorisme kan zo voor verkeersgegevens (art. 126zh) niets worden achterhaald, en wel voor afluisteren,
waar geen gebruikersnummer bij hoort. -/
@[verkeerdeVerwijzing in "126zi" lid 2, staat "126zf" en "126zg", bedoeld "126zg" en "126zh"]
theorem art126zi_verschoven : achterhaalplicht true .verkeersgegevens .terrorisme = false ∧
    achterhaalplicht true .vertrouwelijkeCommunicatie .terrorisme = true ∧
    achterhaalplicht true .verkeersgegevens .verdenking = true ∧
    achterhaalplicht true .vertrouwelijkeCommunicatie .verdenking = false := by decide

/-- Art. 126nb: een nummer bepalen dient alleen de tap of verkeersgegevens; wat daarvoor niet wordt gebruikt, wordt vernietigd (lid 4). -/
@[artikel "126nb" 1, artikel "126nb" 4, artikel "126ub", artikel "126zj"]
def nummerbepaling_vernietigen (gebruiktVoorTapOfVerkeersgegevens : Bool) : Bool := !gebruiktVoorTapOfVerkeersgegevens

/-- Art. 126ng lid 1 en 2, 126ug en 126zo: mag deze vordering aan een aanbieder? Berichten van klanten alleen met lid 2, en bij gewone verdenking en
georganiseerd verband alleen als zij met de verdachte, betrokkene of het feit te maken hebben. Bij terrorisme ontbreekt die eis. -/
@[artikel "126ng" 1, artikel "126ng" 2, artikel "126ng" 5, artikel "126ug" 1, artikel "126ug" 2, artikel "126ug" 5, artikel "126zo" 1,
  artikel "126zo" 2]
def aanbieder_vordering (r : Regime) (b : Opsporingsbevoegdheid) (berichtVanKlant relevant : Bool) : Bool :=
  if berichtVanKlant then b == .opgeslagenBerichten && (relevant || r == .terrorisme) else true

/-- **Bij terrorisme hoeven opgevraagde e-mails niets met een verdachte te maken te hebben.** -/
theorem berichten_terrorisme : aanbieder_vordering .terrorisme .opgeslagenBerichten true false = true ∧
    aanbieder_vordering .verdenking .opgeslagenBerichten true false = false ∧
    aanbieder_vordering .georganiseerd .opgeslagenBerichten true false = false := by decide

/-- Art. 126ni lid 2: bij bevriezing van verkeersgegevens noemt een aanbieder zo spoedig mogelijk de andere aanbieders. -/
@[artikel "126ni" 2]
def bevriezing_andereAanbieders (aanAanbieder verkeersgegevens : Bool) : Bool := aanAanbieder && verkeersgegevens

/-! ### Binnendringen in een computer -/

/-- Waarvoor een computer kan worden binnengedrongen (art. 126nba lid 1). -/
@[artikel "126nba" 1, artikel "126uba" 1, artikel "126zpa" 1]
inductive Binnendringdoel where
  /-- a: kenmerken van de computer of de gebruiker. -/ | kenmerken
  /-- b: afluisteren of tappen. -/ | communicatie
  /-- c: observeren. -/ | observatie
  /-- d: gegevens vastleggen. -/ | gegevensVastleggen
  /-- e: gegevens ontoegankelijk maken. -/ | ontoegankelijkMaken
  deriving DecidableEq, Repr

/-- Art. 126nba lid 1: is dit doel mogelijk? Vastleggen en ontoegankelijk maken alleen bij acht jaar of meer, of bij een aangewezen
misdrijf. -/
@[artikel "126nba" 1, artikel "126uba" 1, artikel "126zpa" 1]
def Binnendringdoel.mogelijk (f : Feit) (aangewezenMisdrijf : Bool) : Binnendringdoel → Bool
  | .kenmerken | .communicatie | .observatie => true
  | .gegevensVastleggen | .ontoegankelijkMaken => f.jarenOfMeer 8 || aangewezenMisdrijf

/-- Art. 126nba lid 6 en 7: na afloop wordt het hulpmiddel verwijderd; lukt dat niet en is er risico, dan hoort de beheerder het. De inspectie
van art. 65 Politiewet 2012 houdt toezicht. -/
@[artikel "126nba" 6, artikel "126nba" 7]
def binnendringen_beheerderInformeren (volledigVerwijderd risico : Bool) : Bool := !volledigVerwijderd && risico

/-! ### Terrorisme: voorwerpen, vervoermiddelen, kleding en lichaam -/

/-- Art. 126zq–126zs: is een bevel van de officier nodig? Niet in een aangewezen veiligheidsrisicogebied. -/
@[artikel "126zq" 2, artikel "126zq" 4, artikel "126zr" 2, artikel "126zr" 3, artikel "126zs" 2, artikel "126zs" 3]
def fouillering_bevelNodig (veiligheidsrisicogebied : Bool) : Bool := !veiligheidsrisicogebied

/-- Art. 126zsa: voor celmateriaal (art. 151b en 195d) zijn bij een in verzekering gestelde terreurverdachte geen ernstige bezwaren nodig. -/
@[artikel "126zsa"]
def dna_bezwarenNodig (terroristisch inVerzekering : Bool) : Bool := !(terroristisch && inVerzekering)

end Wetgeving.WetboekVanStrafvordering
