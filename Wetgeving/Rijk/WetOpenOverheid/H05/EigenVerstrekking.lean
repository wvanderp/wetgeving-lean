import Wetgeving.Rijk.WetOpenOverheid.H05.Openbaarheid
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid

/-!
# Wet open overheid, art. 5.5–5.7 en 8.1: informatie voor één persoon

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>

Wat niet voor iedereen openbaar is, kan soms wel naar de verzoeker of een onderzoeker, met voorwaarden. Wie die overtreedt, is strafbaar.
-/

namespace Wetgeving.WetOpenOverheid

open Wetgeving.WetboekVanStrafrecht (Strafbedreiging Verjaringsfeit Artikelnr gevangenisOfBoete jaar)

/-! ## Informatie over de verzoeker zelf (art. 5.5) -/

/-- Een belang dat aan inzage in informatie over jezelf in de weg kan staan (art. 5.5 lid 1). -/
@[artikel "5.5" 1]
structure Tegenbelang where
  grond : Uitzonderingsgrond
  /-- De gegevens gaan over een derde. Telt bij art. 5.1 lid 1 onder d en e. -/
  overDerde : Bool := false
  /-- Het belang weegt zwaarder dan dat van de verzoeker (oordeel). Telt bij art. 5.1 lid 2 en 5. -/
  weegtZwaarder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.5 lid 1: het belang houdt de informatie weg bij de verzoeker. -/
@[artikel "5.5" 1]
def Tegenbelang.belet (t : Tegenbelang) : Bool :=
  match t.grond with
  | .eenheidKroon | .veiligheidStaat | .vertrouwelijkeBedrijfsgegevens _ => true
  | .bijzonderePersoonsgegevens _ | .identificatienummer _ => t.overDerde
  | _ => t.weegtZwaarder

/-- Art. 5.5 lid 1: krijgt de verzoeker de informatie over zichzelf? `opvattingWeegtZwaarder`: het belang van art. 5.2 weegt zwaarder. -/
@[artikel "5.5" 1]
def art5_5_lid1_verstrekken (belangen : List Tegenbelang) (opvattingWeegtZwaarder : Bool) : Bool :=
  !belangen.any (·.belet) && !opvattingWeegtZwaarder

/-- **Je eigen medische gegevens en burgerservicenummer krijg je wel, een ander niet.** Voor iedereen openbaar worden zij niet. -/
theorem art5_5_eigenGegevens (g : Uitzonderingsgrond) (h : g = .bijzonderePersoonsgegevens false ∨ g = .identificatienummer false) :
    art5_5_lid1_verstrekken [{ grond := g }] false = true ∧ art5_5_lid1_verstrekken [{ grond := g, overDerde := true }] false = false ∧
      ({ belangen := [⟨g, false⟩] } : Passage).moetOpenbaar = false := by
  rcases h with rfl | rfl <;> decide

/-- Wie gegevens van een ander opvraagt met art. 5.5 lid 2. -/
@[artikel "5.5" 2]
inductive Relatie where
  | echtgenootOfPartner | kind | ouder | andere
  deriving DecidableEq, Repr

/-- Art. 5.5 lid 2: gegevens van een overledene. `relatie`: wat de overledene van de verzoeker was. Een schriftelijke wilsverklaring kan
het verhinderen. -/
@[artikel "5.5" 2]
def art5_5_lid2_overledene (relatie : Relatie) (wilsverklaringVerzetZich : Bool) : Bool := relatie != .andere && !wilsverklaringVerzetZich

/-- Een broer of zus krijgt op deze grond dus niets, ook niet zonder wilsverklaring. -/
theorem art5_5_lid2_kring (r : Relatie) : art5_5_lid2_overledene r false = false ↔ r = .andere := by cases r <;> decide

/-- Art. 5.5 lid 3: de identiteit moet deugdelijk zijn vastgesteld voordat de informatie wordt gegeven. -/
@[artikel "5.5" 3]
def art5_5_magGeven (belangen : List Tegenbelang) (opvattingWeegtZwaarder identiteitVastgesteld : Bool) : Bool :=
  identiteitVastgesteld && art5_5_lid1_verstrekken belangen opvattingWeegtZwaarder

/-- Zonder vaststelling van de identiteit gaat er niets de deur uit. -/
theorem art5_5_lid3_eerstIdentiteit (l : List Tegenbelang) (o : Bool) : art5_5_magGeven l o false = false := rfl

/-! ## Klemmende redenen en onderzoek (art. 5.6 en 5.7) -/

/-- Waarom informatie die niet openbaar is, toch naar één persoon gaat. -/
@[artikel "5.5", artikel "5.6", artikel "5.7"]
inductive Verstrekkingsgrond where
  /-- Art. 5.5: de informatie gaat over de verzoeker. -/
  | eigenInformatie
  /-- Art. 5.6: klemmende redenen. -/
  | klemmendeRedenen
  /-- Art. 5.7: historisch, statistisch, wetenschappelijk of journalistiek onderzoek. -/
  | onderzoek
  deriving DecidableEq, Repr

/-- Art. 5.6 lid 1 en 2: alleen wat niet openbaar kan worden, alleen om klemmende redenen, en nooit in strijd met een geheimhoudingsplicht. -/
@[artikel "5.6" 1, artikel "5.6" 2]
def art5_6_mag (p : Passage) (klemmendeRedenen strijdMetGeheimhouding : Bool) : Bool :=
  !p.moetOpenbaar && klemmendeRedenen && !strijdMetGeheimhouding

/-- Art. 5.7 lid 1: toegang voor onderzoek, ook als het uitzoeken van de openbaarheid een onevenredige inspanning vergt. -/
@[artikel "5.7" 1]
def art5_7_mag (p : Passage) (onderzoeksdoel uitzoekenOnevenredig : Bool) : Bool :=
  onderzoeksdoel && (!p.moetOpenbaar || uitzoekenOnevenredig)

/-- **Alleen een onderzoeker kan toegang krijgen zonder dat iemand het dossier eerst doorneemt.** Bij klemmende redenen moet vaststaan dat
de informatie niet openbaar is. -/
theorem art5_7_zonderBeoordeling (p : Passage) (h : p.moetOpenbaar = true) (k g : Bool) :
    art5_7_mag p true true = true ∧ art5_6_mag p k g = false := by simp [art5_7_mag, art5_6_mag, h]

/-- Art. 5.5 lid 4, 5.6 lid 3 en 5.7 lid 2: mag het bestuursorgaan voorwaarden stellen? Bij informatie over de verzoeker niet als zij
toch voor iedereen openbaar zou zijn. -/
@[artikel "5.5" 4, artikel "5.6" 3, artikel "5.7" 2]
def Verstrekkingsgrond.magVoorwaarden (v : Verstrekkingsgrond) (p : Passage) : Bool :=
  match v with
  | .eigenInformatie => !p.moetOpenbaar
  | .klemmendeRedenen | .onderzoek => true

/-- Art. 5.7 lid 3: een onderzoeker mag de informatie nooit verder verspreiden voordat het bestuursorgaan haar openbaar maakt. Bij de andere
gronden geldt zo'n verbod alleen als het als voorwaarde is gesteld. -/
@[artikel "5.7" 3]
def Verstrekkingsgrond.verspreidingsverbodVanRechtswege (v : Verstrekkingsgrond) : Bool := v == .onderzoek

/-! ## Straf (art. 8.1) -/

/-- Art. 8.1 lid 1: welke overtreding van een voorwaarde strafbaar is. -/
@[artikel "8.1" 1]
def art8_1_strafbaar (v : Verstrekkingsgrond) (p : Passage) (voorwaardeGesteld overtreden : Bool) : Bool :=
  overtreden && (v.verspreidingsverbodVanRechtswege || (voorwaardeGesteld && v.magVoorwaarden p))

/-- **Een journalist die onderzoeksgegevens te vroeg publiceert, is strafbaar, ook als niemand hem op het verbod wees.** Wie informatie over
zichzelf deelt die toch openbaar was, is dat nooit. -/
theorem art8_1_vergelijking (p : Passage) (v : Bool) :
    art8_1_strafbaar .onderzoek p false true = true ∧
      (p.moetOpenbaar = true → art8_1_strafbaar .eigenInformatie p v true = false) := by
  refine ⟨rfl, fun h => ?_⟩
  simp [art8_1_strafbaar, Verstrekkingsgrond.verspreidingsverbodVanRechtswege, Verstrekkingsgrond.magVoorwaarden, h]

/-- Art. 8.1 lid 1: gevangenisstraf van ten hoogste een jaar of geldboete van de vierde categorie. -/
@[artikel "8.1" 1]
def art8_1_straf : Strafbedreiging := gevangenisOfBoete (jaar 1) .vierde

/-- **Wie een voorwaarde schendt, riskeert evenveel cel als wie zijn beroepsgeheim schendt, maar een lagere boete.** Art. 272 Sr ging op 1 januari 2026
naar de vijfde categorie; art. 8.1 bleef op de vierde. -/
theorem art8_1_alsBeroepsgeheim : art8_1_straf.gevangenisstraf = WetboekVanStrafrecht.art272.straf.gevangenisstraf ∧
    art8_1_straf.maximumGeldboete .misdrijf < WetboekVanStrafrecht.art272.straf.maximumGeldboete .misdrijf := by decide

/-- Art. 8.1 lid 2: het feit is een misdrijf. Het verjaart daarom na zes jaar (art. 70 Sr); als overtreding zou dat drie jaar zijn. -/
@[artikel "8.1" 2]
theorem art8_1_verjaring (a : Artikelnr) :
    ({ artikel := a, soort := .misdrijf, maxima := art8_1_straf.maxima .misdrijf } : Verjaringsfeit).termijn = some 6 ∧
      ({ artikel := a, soort := .overtreding, maxima := art8_1_straf.maxima .overtreding } : Verjaringsfeit).termijn = some 3 := by
  refine ⟨?_, rfl⟩
  simp only [Verjaringsfeit.termijn, Verjaringsfeit.termijnVolwassene, Verjaringsfeit.zedenZonderVerjaring, Bool.false_and]
  decide

end Wetgeving.WetOpenOverheid
