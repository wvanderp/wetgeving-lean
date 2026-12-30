import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEindeWoonruimte

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 6: huur van bedrijfsruimte (art. 7:290–7:310)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Winkels, cafés, hotels en campings (`Verhuurobject.bedrijfsruimte`). De huur loopt meestal twee termijnen van samen tien jaar. "Het einde van de termijn" is hier de eerste dag erna: een huur van vijf jaar vanaf 1 januari 2026 eindigt op 1 januari 2031. Bedragen in centen.
Indeplaatsstelling (art. 7:307) staat in `Medehuur.lean`; onderhuur (art. 7:306), smoes (art. 7:299) en extra kans (art. 7:298) staan bij dezelfde regels voor woonruimte.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wat erbij hoort en wat mag worden afgesproken (art. 7:290 en 7:291) -/

/-- Wat met de bedrijfsruimte is meeverhuurd (art. 7:290 lid 3). -/
@[artikel "7:290" 3]
inductive Meeverhuurd where
  /-- Onroerende aanhorigheden en de bijbehorende grond. -/
  | aanhorigheidOfGrond
  /-- Een woning. `afhankelijk`: mede gelet op de bestemming van de bedrijfsruimte is zij daarvan afhankelijk. -/
  | woning (afhankelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:290 lid 1 en 3: gelden de regels van afdeling 6 ook voor dit deel? -/
@[artikel "7:290" 1, artikel "7:290" 3]
def Meeverhuurd.alsBedrijfsruimte (m : Meeverhuurd) (hoofdzaak : Verhuurobject) : Bool := hoofdzaak.bedrijfsruimte && match m with
  | .aanhorigheidOfGrond => true
  | .woning afhankelijk => afhankelijk

/-- **De woning achter de winkel volgt de winkel, het losse appartement erboven niet.** Wie daar woont, heeft dan de gewone bescherming van woonruimte. Bij een kantoor hoort nooit bedrijfsruimte. -/
theorem art7_290_winkelwoning (m : Meeverhuurd) : let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true
    (Meeverhuurd.woning true).alsBedrijfsruimte winkel = true ∧ (Meeverhuurd.woning false).alsBedrijfsruimte winkel = false ∧ Meeverhuurd.aanhorigheidOfGrond.alsBedrijfsruimte winkel = true ∧ m.alsBedrijfsruimte voorbeeldKantoor = false := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  have h : voorbeeldKantoor.bedrijfsruimte = false := by decide
  simp [Meeverhuurd.alsBedrijfsruimte, h]

/-- Een beding ten nadele van de huurder van bedrijfsruimte (art. 7:291). -/
@[artikel "7:291" 2, artikel "7:291" 3, artikel "7:291" 4]
structure Bedrijfsbeding where
  /-- Het wijkt af van art. 7:307, de indeplaatsstelling. -/
  over307 : Bool := false
  /-- Een van de partijen vroeg de rechter om goedkeuring, met de gronden en de tekst van het beding (lid 4). -/
  verzoek : Bool := true
  gronden : Bool := true
  tekst : Bool := true
  /-- Lid 3: het tast de rechten van de huurder wezenlijk aan. -/
  wezenlijkeAantasting : Bool := true
  /-- Lid 3: de huurder is maatschappelijk zo sterk tegenover de verhuurder dat hij de bescherming niet nodig heeft. -/
  sterkeHuurder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:291 lid 3 en 4: kan de rechter het beding goedkeuren? -/
@[artikel "7:291" 3, artikel "7:291" 4]
def Bedrijfsbeding.goedTeKeuren (b : Bedrijfsbeding) : Bool := b.verzoek && b.gronden && b.tekst && (!b.wezenlijkeAantasting || b.sterkeHuurder)

/-- Art. 7:291 lid 1 en 2: hoe het beding ervoor staat. `goedgekeurd`: de rechter keurde het goed. Zonder goedkeuring kan de huurder het vernietigen; van art. 7:307 afwijken kan nooit. -/
@[artikel "7:291" 1, artikel "7:291" 2]
def Bedrijfsbeding.geldigheid (b : Bedrijfsbeding) (goedgekeurd : Bool) : Geldigheid := if b.goedTeKeuren && goedgekeurd && !b.over307 then .geldig else Huurdwang.halfdwingend.beding true

/-- **Een grote supermarktketen kan met goedkeuring van de rechter een kortere huur afspreken, de bakker op de hoek niet.** Het recht om het bedrijf met huur en al te verkopen, kan niemand opgeven. -/
theorem art7_291_keten (g : Bool) (b : Bedrijfsbeding) : let keten : Bedrijfsbeding := { sterkeHuurder := true }
    keten.geldigheid true = .geldig ∧ keten.geldigheid false = .vernietigbaar ∧ ({} : Bedrijfsbeding).geldigheid g = .vernietigbaar ∧ ({ wezenlijkeAantasting := false } : Bedrijfsbeding).geldigheid true = .geldig ∧ ({ b with over307 := true } : Bedrijfsbeding).geldigheid g = .vernietigbaar ∧
    Bedrijfsbeding.goedTeKeuren { keten with tekst := false } = false ∧ Bedrijfsbeding.goedTeKeuren { keten with gronden := false } = false ∧ Bedrijfsbeding.goedTeKeuren { keten with verzoek := false } = false := by
  refine ⟨by decide, by decide, by cases g <;> decide, by decide, ?_, by decide, by decide, by decide⟩
  simp [Bedrijfsbeding.geldigheid]; decide

/-! ## Vijf jaar en nog eens vijf (art. 7:292, 7:293, 7:300 en 7:301) -/

/-- Een huur van bedrijfsruimte (art. 7:292 en 7:300). -/
@[artikel "7:292" 1, artikel "7:292" 2, artikel "7:300" 1]
structure Bedrijfshuur where
  ingang : Dag
  /-- De afgesproken duur in maanden. -/
  afgesproken : Nat
  /-- Art. 7:300 lid 1: na de tweede termijn geldt volgens de overeenkomst een nieuwe bepaalde tijd van zoveel maanden; `none`: onbepaalde tijd. -/
  daarna : Option Nat := none
  deriving DecidableEq, Repr

namespace Bedrijfshuur

/-- Art. 7:292 lid 1: de eerste termijn in maanden: ten minste vijf jaar. -/
@[artikel "7:292" 1]
def eersteTermijn (h : Bedrijfshuur) : Nat := max 60 h.afgesproken

/-- Art. 7:292 lid 2: de tweede termijn: wat er aan tien jaar ontbreekt. Bij tien jaar of langer is er geen. -/
@[artikel "7:292" 2]
def tweedeTermijn (h : Bedrijfshuur) : Nat := 120 - h.eersteTermijn

/-- **Een huurder van een winkel die niets doet, zit tien jaar vast en zit tien jaar goed**, wat het contract ook zegt over een kortere tijd. -/
theorem art7_292_tienJaar (h : Bedrijfshuur) : 120 ≤ h.eersteTermijn + h.tweedeTermijn ∧ 60 ≤ h.eersteTermijn ∧ (h.afgesproken ≤ 120 → h.eersteTermijn + h.tweedeTermijn = 120) ∧ (h.afgesproken = 84 → h.tweedeTermijn = 36) ∧ (h.afgesproken = 36 → h.tweedeTermijn = 60) := by
  simp only [eersteTermijn, tweedeTermijn]; omega

/-- Tegen welk moment wordt opgezegd. -/
@[artikel "7:293" 1, artikel "7:300" 2]
inductive Moment where
  /-- Het einde van een eerste termijn van minder dan tien jaar. -/
  | eersteTermijn
  /-- Het einde van de tweede termijn. -/
  | tweedeTermijn
  /-- Art. 7:300 lid 2: het einde van een huur van tien jaar of langer. -/
  | langeHuur
  /-- Art. 7:300 lid 2: de huur loopt na tien jaar door, voor onbepaalde tijd of tegen het einde van een nieuwe bepaalde tijd. -/
  | voortgezet
  deriving DecidableEq, Repr

/-- Art. 7:293 lid 1 en 7:300 lid 2: is `tegen` een dag waartegen kan worden opgezegd? Vanzelf eindigt de huur nooit. -/
@[artikel "7:293" 1, artikel "7:300" 1, artikel "7:300" 2]
def moment (h : Bedrijfshuur) (tegen : Dag) : Option Moment :=
  let een := maandenLater h.ingang h.eersteTermijn
  let twee := maandenLater h.ingang (h.eersteTermijn + h.tweedeTermijn)
  if tegen = een then some (if h.tweedeTermijn = 0 then .langeHuur else .eersteTermijn)
  else if tegen = twee then some .tweedeTermijn
  else if twee < tegen && h.daarna.all (fun n => tegen == maandenLater twee n) then some .voortgezet else none

end Bedrijfshuur

/-- **Een winkelhuur voor drie jaar geldt voor vijf, en daarna nog eens vijf.** Opzeggen kan alleen tegen 1 januari 2031 en 1 januari 2036, daarna tegen elke dag. Bij zeven jaar komt er drie jaar bij; bij twaalf jaar is er maar één moment. -/
theorem art7_293_momenten : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 36 }
    h.moment (Datum.nr ⟨2029, 1, 1⟩) = none ∧ h.moment (Datum.nr ⟨2031, 1, 1⟩) = some .eersteTermijn ∧ h.moment (Datum.nr ⟨2036, 1, 1⟩) = some .tweedeTermijn ∧ h.moment (Datum.nr ⟨2037, 5, 17⟩) = some .voortgezet ∧
    Bedrijfshuur.moment { h with afgesproken := 84 } (Datum.nr ⟨2033, 1, 1⟩) = some .eersteTermijn ∧ Bedrijfshuur.moment { h with afgesproken := 84 } (Datum.nr ⟨2036, 1, 1⟩) = some .tweedeTermijn ∧ Bedrijfshuur.moment { h with afgesproken := 144 } (Datum.nr ⟨2038, 1, 1⟩) = some .langeHuur ∧
    Bedrijfshuur.moment { h with afgesproken := 120 } (Datum.nr ⟨2036, 1, 1⟩) = some .langeHuur ∧ Bedrijfshuur.moment { h with daarna := some 60 } (Datum.nr ⟨2037, 5, 17⟩) = none ∧ Bedrijfshuur.moment { h with daarna := some 60 } (Datum.nr ⟨2041, 1, 1⟩) = some .voortgezet := by decide +kernel

/-- Een korte huur van bedrijfsruimte (art. 7:301). -/
@[artikel "7:301" 1, artikel "7:301" 2, artikel "7:301" 3]
structure KorteBedrijfshuur where
  ingang : Dag
  /-- De afgesproken duur in maanden. -/
  afgesproken : Nat
  /-- Lid 3: binnen de twee jaar is een andere overeenkomst gesloten die onder art. 7:292 lid 1 valt. -/
  nieuwGewoon : Bool := false
  /-- Lid 3: binnen de twee jaar is een afwijkende overeenkomst gesloten; op deze dag is goedkeuring gevraagd (art. 7:291). -/
  nieuwAfwijkend : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:301 lid 1: valt de huur buiten art. 7:291–7:300? Bij twee jaar of korter. -/
@[artikel "7:301" 1]
def KorteBedrijfshuur.vrij (k : KorteBedrijfshuur) : Bool := decide (k.afgesproken ≤ 24)

/-- Art. 7:301 lid 2 en 3: welke huur geldt als het gebruik op dag `d` nog duurt? Na twee jaar van rechtswege een huur van vijf jaar vanaf het begin; `none`: dat gevolg is er (nog) niet. -/
@[artikel "7:301" 2, artikel "7:301" 3]
def KorteBedrijfshuur.omgezet (k : KorteBedrijfshuur) (d : Dag) : Option Bedrijfshuur :=
  let tweeJaar := jarenLater k.ingang 2
  if k.vrij && decide (tweeJaar < d) && !k.nieuwGewoon && !k.nieuwAfwijkend.any (· < tweeJaar) then some { ingang := k.ingang, afgesproken := 60 } else none

/-- Art. 7:301 lid 4: wijst de rechter de goedkeuring af, dan kan hij de huur op verzoek van de verhuurder laten eindigen en ontruiming bepalen. -/
@[artikel "7:301" 4]
def art7_301_lid4_ontruiming (verzochtBinnenTweeJaar goedgekeurd verhuurderVraagt : Bool) (ontruiming : Dag) : Option (Huurbeslissing × Dag) := if verzochtBinnenTweeJaar && !goedgekeurd && verhuurderVraagt then some (.korteHuurEindigt, ontruiming) else none

/-- **Een pop-upwinkel mag twee jaar, en op dag één van het derde jaar zit de verhuurder aan vijf jaar vast.** De eerste twee tellen mee, dus nog drie. Wie op tijd de rechter om goedkeuring van een langere proef vraagt, voorkomt dat. -/
theorem art7_301_popup (o : Dag) : let k : KorteBedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 24 }; let grens := Datum.nr ⟨2028, 1, 1⟩
    k.vrij = true ∧ KorteBedrijfshuur.vrij { k with afgesproken := 25 } = false ∧ k.omgezet grens = none ∧ ((k.omgezet (grens + 1)).bind (·.moment (Datum.nr ⟨2031, 1, 1⟩))) = some .eersteTermijn ∧ KorteBedrijfshuur.omgezet { k with nieuwGewoon := true } (grens + 1) = none ∧
    KorteBedrijfshuur.omgezet { k with nieuwAfwijkend := some (grens - 1) } (grens + 1) = none ∧ (KorteBedrijfshuur.omgezet { k with nieuwAfwijkend := some grens } (grens + 1)).isSome = true ∧ art7_301_lid4_ontruiming true false true o = some (.korteHuurEindigt, o) ∧
    art7_301_lid4_ontruiming true true true o = none ∧ art7_301_lid4_ontruiming true false false o = none ∧ art7_301_lid4_ontruiming false false true o = none := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl⟩

/-! ## De gronden (art. 7:296) -/

/-- Voor wie de verhuurder de ruimte wil (art. 7:296 lid 1 onder b en lid 2). -/
@[artikel "7:296" 1, artikel "7:296" 2]
inductive Bedrijfsgebruiker where
  | zelf
  /-- Zijn echtgenoot of geregistreerde partner. -/
  | partner
  /-- Een bloed- of aanverwant (art. 1:3). -/
  | verwant (v : Verwantschap)
  /-- Een pleegkind, duurzaam als eigen kind verzorgd en opgevoed. -/
  | pleegkind
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:296 lid 1 onder b en lid 2: hoort deze persoon tot de kring? Verwanten alleen in de eerste graad. -/
@[artikel "7:296" 1, artikel "7:296" 2]
def Bedrijfsgebruiker.inKring : Bedrijfsgebruiker → Bool
  | .zelf | .partner | .pleegkind => true
  | .verwant v => v.totEnMet 1
  | .ander => false

/-- Wat er met de bedrijfsruimte gebeurt (art. 7:296 lid 1 onder b). -/
@[artikel "7:296" 1]
inductive Bedrijfsdoel where
  /-- Persoonlijk en duurzaam gebruiken. -/
  | persoonlijkGebruik
  /-- Renovatie; `kanMetHuurder`: zij kan ook zonder de huur te beëindigen. -/
  | renovatie (kanMetHuurder : Bool)
  | vervreemding
  deriving DecidableEq, Repr

/-- De gronden om bedrijfsruimte op te zeggen (art. 7:296). -/
@[artikel "7:296" 1, artikel "7:296" 3, artikel "7:296" 4]
inductive Bedrijfsgrond where
  /-- Lid 1 onder a: hoe de huurder zijn bedrijf voerde. -/
  | bedrijfsvoering (zoalsGoedHuurder : Bool)
  /-- Lid 1 onder b, met lid 2. `opvolging`: de verhuurder volgde een vorige op, met de band tussen die twee en de dag van de schriftelijke kennisgeving. -/
  | dringendGebruik (wie : Bedrijfsgebruiker) (doel : Bedrijfsdoel) (dringend : Bool) (opvolging : Option (Bedrijfsgebruiker × Option Dag) := none)
  /-- Lid 4 onder c: een aanbod voor een nieuwe overeenkomst geweigerd. -/
  | aanbodGeweigerd (redelijk wijzigtHuurprijs : Bool)
  /-- Lid 4 onder d. -/
  | omgevingsplan (functieToegedeeld wilVerwezenlijken : Bool)
  /-- Lid 3: een redelijke afweging van de belangen. `nietTeVergen`: van de huurder kan de ontruiming niet worden gevergd. -/
  | belangenafweging (verhuurderZwaarder nietTeVergen : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:296 lid 2: houdt de wachttijd van drie jaar na de opvolging deze opzegging van dag `op` tegen? Niet als de nieuwe verhuurder familie van de vorige is. -/
@[artikel "7:296" 2]
def art7_296_wachttijd (opvolging : Option (Bedrijfsgebruiker × Option Dag)) (op : Dag) : Bool := opvolging.any fun (band, kennis) => !band.inKring && kennis.all fun k => decide (op ≤ jarenLater k 3)

/-- Art. 7:296 lid 1 en 4: is een van de vaste gronden aanwezig? -/
@[artikel "7:296" 1, artikel "7:296" 2, artikel "7:296" 4]
def Bedrijfsgrond.aanwezig (g : Bedrijfsgrond) (op : Dag) : Bool := match g with
  | .bedrijfsvoering goed => !goed
  | .dringendGebruik wie doel dringend opvolging => wie.inKring && dringend && !art7_296_wachttijd opvolging op && match doel with
    | .persoonlijkGebruik => true
    | .renovatie kan => !kan
    | .vervreemding => false
  | .aanbodGeweigerd redelijk huurprijs => redelijk && !huurprijs
  | .omgevingsplan toegedeeld wil => toegedeeld && wil
  | .belangenafweging .. => false

/-- Hoeveel ruimte de rechter heeft. -/
@[artikel "7:296" 1, artikel "7:296" 3, artikel "7:296" 4]
inductive Rechtersruimte where
  | moetAfwijzen | kanToewijzen | moetToewijzen
  deriving DecidableEq, Repr

/-- Art. 7:296: wat de rechter met de vordering kan. Tegen het einde van de eerste termijn alleen slechte bedrijfsvoering en dringend gebruik; daarna telt elke redelijke afweging en moet hij bij een vaste grond toewijzen. Leeskeuze: na een huur van tien jaar of langer (art. 7:300 lid 3)
gelden de ruimere regels van lid 3 en 4. -/
@[artikel "7:296" 1, artikel "7:296" 3, artikel "7:296" 4, artikel "7:300" 3]
def Bedrijfsgrond.ruimte (g : Bedrijfsgrond) (m : Bedrijfshuur.Moment) (op : Dag) : Rechtersruimte := match m, g with
  | .eersteTermijn, .bedrijfsvoering _ | .eersteTermijn, .dringendGebruik .. => if g.aanwezig op then .kanToewijzen else .moetAfwijzen
  | .eersteTermijn, _ => .moetAfwijzen
  | _, .belangenafweging zwaarder nietTeVergen => if zwaarder && !nietTeVergen then .kanToewijzen else .moetAfwijzen
  | _, _ => if g.aanwezig op then .moetToewijzen else .moetAfwijzen

/-- **Na vijf jaar is de winkelier bijna onaantastbaar, na tien jaar veel minder.** Een nieuw bestemmingsplan of een geweigerd aanbod helpt de verhuurder pas in de tweede ronde, en dan moet de rechter toewijzen. -/
theorem art7_296_tweeRondes (op : Dag) (g : Bedrijfsgrond) : (Bedrijfsgrond.omgevingsplan true true).ruimte .eersteTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.omgevingsplan true true).ruimte .tweedeTermijn op = .moetToewijzen ∧ (Bedrijfsgrond.aanbodGeweigerd true false).ruimte .eersteTermijn op = .moetAfwijzen ∧
    (Bedrijfsgrond.aanbodGeweigerd true false).ruimte .voortgezet op = .moetToewijzen ∧ (Bedrijfsgrond.aanbodGeweigerd true true).ruimte .voortgezet op = .moetAfwijzen ∧ (Bedrijfsgrond.aanbodGeweigerd false false).ruimte .voortgezet op = .moetAfwijzen ∧ (Bedrijfsgrond.omgevingsplan false true).ruimte .tweedeTermijn op = .moetAfwijzen ∧
    (Bedrijfsgrond.omgevingsplan true false).ruimte .tweedeTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.belangenafweging true false).ruimte .eersteTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.belangenafweging true false).ruimte .langeHuur op = .kanToewijzen ∧
    (Bedrijfsgrond.belangenafweging true true).ruimte .tweedeTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.belangenafweging false false).ruimte .tweedeTermijn op = .moetAfwijzen ∧ g.ruimte .eersteTermijn op ≠ .moetToewijzen := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  cases g <;> simp only [Bedrijfsgrond.ruimte] <;> first | decide | (split <;> decide)

/-- **De verhuurder kan de zaak opeisen voor zijn zoon of pleegkind, niet voor zijn kleinkind of broer**, en niet om te verkopen. Slechte bedrijfsvoering is al in de eerste ronde genoeg. -/
theorem art7_296_familie (op : Dag) : let g (w : Bedrijfsgebruiker) := (Bedrijfsgrond.dringendGebruik w .persoonlijkGebruik true).ruimte .eersteTermijn op
    g .zelf = .kanToewijzen ∧ g .partner = .kanToewijzen ∧ g .pleegkind = .kanToewijzen ∧ g (.verwant ⟨0, 1⟩) = .kanToewijzen ∧ g (.verwant ⟨0, 2⟩) = .moetAfwijzen ∧ g (.verwant ⟨1, 1⟩) = .moetAfwijzen ∧ g .ander = .moetAfwijzen ∧
    (Bedrijfsgrond.dringendGebruik .zelf .vervreemding true).ruimte .tweedeTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.dringendGebruik .zelf .persoonlijkGebruik false).ruimte .tweedeTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.dringendGebruik .zelf (.renovatie false) true).ruimte .tweedeTermijn op = .moetToewijzen ∧
    (Bedrijfsgrond.dringendGebruik .zelf (.renovatie true) true).ruimte .tweedeTermijn op = .moetAfwijzen ∧ (Bedrijfsgrond.bedrijfsvoering false).ruimte .eersteTermijn op = .kanToewijzen ∧ (Bedrijfsgrond.bedrijfsvoering true).ruimte .tweedeTermijn op = .moetAfwijzen :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie een verhuurd pand koopt, moet drie jaar wachten met een beroep op eigen gebruik; wie het van zijn ouders kreeg, niet.** Bij woonruimte geldt die uitzondering voor familie niet (art. 7:274 lid 5 onder b). -/
theorem art7_296_koper : let k := Datum.nr ⟨2023, 3, 1⟩; let drie := Datum.nr ⟨2026, 3, 1⟩
    art7_296_wachttijd (some (.ander, some k)) drie = true ∧ art7_296_wachttijd (some (.ander, some k)) (drie + 1) = false ∧ art7_296_wachttijd (some (.ander, none)) (drie + 1) = true ∧ art7_296_wachttijd (some (.verwant ⟨0, 1⟩, some k)) k = false ∧ art7_296_wachttijd none k = false ∧
    Eigengebruikvordering.geblokkeerd { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true, opvolging := some (some k) } k = true := by decide +kernel

/-! ## Opzeggen en doorlopen (art. 7:293–7:295, 7:297, 7:300 en 7:302) -/

/-- Een opzegging van bedrijfsruimte (art. 7:293 lid 2 en 7:294). -/
@[artikel "7:293" 2, artikel "7:294"]
structure Bedrijfsopzegging where
  door : Opzegger
  op : Dag
  tegen : Dag
  exploitOfAangetekend : Bool := true
  gronden : List Bedrijfsgrond := []
  deriving DecidableEq, Repr

/-- Art. 7:293 lid 1 en 2, 7:294 en 7:300 lid 3: is de opzegging geldig? Tegen een van de vaste momenten, ten minste een jaar van tevoren, bij exploot of aangetekend, en door de verhuurder met gronden. Anders dan bij woonruimte schuift een te late opzegging niet op. -/
@[artikel "7:293" 1, artikel "7:293" 2, artikel "7:294", artikel "7:300" 3]
def Bedrijfsopzegging.geldig (o : Bedrijfsopzegging) (h : Bedrijfshuur) : Bool :=
  (h.moment o.tegen).isSome && o.exploitOfAangetekend && decide (jarenLater o.op 1 ≤ o.tegen) && (o.door == .huurder || !o.gronden.isEmpty)

/-- **Een dag te laat opzeggen kost een winkelier vijf jaar.** Zijn huur loopt tot 1 januari 2031; de brief moet er uiterlijk op 1 januari 2030 zijn. De verhuurder moet er een reden in zetten, de huurder niet. -/
theorem art7_293_dagTeLaat : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let o : Bedrijfsopzegging := { door := .huurder, op := Datum.nr ⟨2030, 1, 1⟩, tegen := Datum.nr ⟨2031, 1, 1⟩ }
    o.geldig h = true ∧ Bedrijfsopzegging.geldig { o with op := Datum.nr ⟨2030, 1, 2⟩ } h = false ∧ Bedrijfsopzegging.geldig { o with tegen := Datum.nr ⟨2031, 2, 1⟩ } h = false ∧ Bedrijfsopzegging.geldig { o with exploitOfAangetekend := false } h = false ∧
    Bedrijfsopzegging.geldig { o with door := .verhuurder } h = false ∧ Bedrijfsopzegging.geldig { o with door := .verhuurder, gronden := [.bedrijfsvoering false] } h = true := by decide +kernel

/-- Hoe het na de opzegging loopt (art. 7:293 lid 3 en 7:295). -/
@[artikel "7:293" 3, artikel "7:295" 1, artikel "7:295" 2]
structure Bedrijfsverloop where
  huur : Bedrijfshuur
  opzegging : Option Bedrijfsopzegging := none
  /-- De dag waarop de huurder na de opzegging schriftelijk toestemde. -/
  toegestemd : Option Dag := none
  /-- Het vonnis: de dag, en de ontruimingsdag als de vordering is toegewezen. -/
  vonnis : Option (Dag × Option Dag) := none
  /-- De dag waarop dat vonnis onherroepelijk werd. -/
  onherroepelijk : Option Dag := none
  /-- Lid 1: het verweer was kennelijk ongegrond en het vonnis is uitvoerbaar bij voorraad verklaard. -/
  bijVoorraad : Bool := false
  /-- Art. 7:293 lid 3: na het sluiten van de huur samen afgesproken laatste dag. -/
  samenBeeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:295 lid 2: kan de verhuurder op dag `d` vorderen dat de rechter het einde vaststelt? Zes weken na de opzegging zonder schriftelijke toestemming. -/
@[artikel "7:295" 2]
def Bedrijfsverloop.kanVorderen (b : Bedrijfsverloop) (d : Dag) : Bool := b.opzegging.any fun o => o.door == .verhuurder && o.geldig b.huur && decide (huurtermijnEinde o.op (.weken 6) < d) && !b.toegestemd.any (· ≤ d)

/-- Art. 7:293 lid 3 en 7:295 lid 1: loopt de huur op dag `d` nog? -/
@[artikel "7:293" 3, artikel "7:295" 1]
def Bedrijfsverloop.loopt (b : Bedrijfsverloop) (d : Dag) : Bool :=
  b.samenBeeindigd.all (d ≤ ·) && match b.opzegging with
    | none => true
    | some o => !o.geldig b.huur || decide (d < o.tegen) || (o.door == .verhuurder && b.toegestemd.isNone && match b.vonnis with
        | some (dag, some ontruiming) => !(decide (ontruiming ≤ d) && (b.onherroepelijk.any (· ≤ d) || (b.bijVoorraad && decide (dag ≤ d))))
        | _ => true)

/-- **Ook een winkelier mag blijven tot de rechter het laatste woord heeft gesproken**, tenzij zijn verweer nergens op slaat: dan kan de rechter hem meteen laten ontruimen. Bij woonruimte kent de wet die uitzondering niet. -/
theorem art7_295_doorlopen : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let t := Datum.nr ⟨2031, 1, 1⟩; let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := t, gronden := [.bedrijfsvoering false] }
    let b : Bedrijfsverloop := { huur := h, opzegging := some o }; let v := t + 100
    b.loopt (t + 900) = true ∧ Bedrijfsverloop.loopt { b with toegestemd := some (t - 200) } t = false ∧ Bedrijfsverloop.loopt { b with toegestemd := some (t - 200) } (t - 1) = true ∧ Bedrijfsverloop.loopt { b with opzegging := some { o with door := .huurder } } t = false ∧
    Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)) } (v + 30) = true ∧ Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)), bijVoorraad := true } (v + 30) = false ∧ Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)), bijVoorraad := true } (v + 29) = true ∧
    Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)), onherroepelijk := some (v + 90) } (v + 90) = false ∧ Bedrijfsverloop.loopt { b with vonnis := some (v, none), onherroepelijk := some (v + 90) } (v + 900) = true ∧ Bedrijfsverloop.loopt { b with samenBeeindigd := some (t - 500) } (t - 499) = false ∧
    b.kanVorderen (Datum.nr ⟨2030, 1, 14⟩) = false ∧ b.kanVorderen (Datum.nr ⟨2030, 1, 15⟩) = true ∧ Bedrijfsverloop.kanVorderen { b with toegestemd := some (t - 360) } (t - 300) = false := by decide +kernel

/-- Art. 7:297 lid 1: kan de rechter bij toewijzing een tegemoetkoming in de verhuis- en inrichtingskosten geven? Aan de huurder en aan een bevoegde onderhuurder. Anders dan bij woonruimte is er geen minimum. -/
@[artikel "7:297" 1]
def art7_297_tegemoetkoming (toegewezen : Bool) (wie : Gedupeerde) : Bool := toegewezen && match wie with
  | .huurder => true
  | .onderhuurder bevoegdelijk _ => bevoegdelijk

/-- **Een café dat plaatsmaakt, krijgt alleen verhuiskosten als de rechter dat billijk vindt**, en de verhuurder kan dan nog op zijn schreden terugkeren. -/
theorem art7_297_cafe (t : Dag) (b : Bool) : art7_297_tegemoetkoming true .huurder = true ∧ art7_297_tegemoetkoming true (.onderhuurder true b) = true ∧ art7_297_tegemoetkoming true (.onderhuurder false b) = false ∧ art7_297_tegemoetkoming false .huurder = false ∧ alleenProceskosten t (some t) = true := by
  simp [art7_297_tegemoetkoming, alleenProceskosten]

/-- **Liegen over eigen gebruik kost de verhuurder van een winkel hetzelfde als die van een woning**, maar bij een winkel telt ook het gebruik door zijn familie als nakomen. -/
theorem art7_299_smoes (v : Voorgenomengebruik) (s p : Nat) (d : Dag) (h : v.bewijs = some true) : v.vergoeding .huurder s p d = 0 := by simp [Voorgenomengebruik.vergoeding, Voorgenomengebruik.schadeplichtig, h]

/-- Art. 7:300 lid 4: kan op dag `d` opnieuw worden opgezegd na een afwijzing? Na een jaar, of na de langere termijn die de rechter stelde, tenzij uit de overeenkomst een nieuwe bepaalde termijn volgt. -/
@[artikel "7:300" 4]
def art7_300_opnieuw (onherroepelijk : Dag) (doorRechter : Option Dag) (nieuweTermijnUitContract : Bool) (d : Dag) : Bool := nieuweTermijnUitContract || decide (doorRechter.elim (jarenLater onherroepelijk 1) (max (jarenLater onherroepelijk 1)) ≤ d)

/-- **Na een verloren zaak heeft de winkelier één jaar rust, de bewoner drie** (art. 7:277 lid 2). -/
theorem art7_300_rust : let u := Datum.nr ⟨2026, 3, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩
    art7_300_opnieuw u none false jaar = true ∧ art7_300_opnieuw u none false (jaar - 1) = false ∧ art7_300_opnieuw u (some (jaar + 100)) false jaar = false ∧ art7_300_opnieuw u (some (u + 10)) false (u + 10) = false ∧ art7_300_opnieuw u none true u = true ∧ art7_277_magOpnieuw u .onbepaald jaar = false := by decide +kernel

/-- Art. 7:302: kunnen de nabestaanden van de huurder de bedrijfsruimte opzeggen? Zoals in art. 7:229 lid 2, maar met zes maanden opzegtermijn en bij exploot of aangetekende brief. -/
@[artikel "7:302"]
def art7_302_opzeggen (n : Huurdersnalatenschap) (wie : Huurnabestaande) (i : Ingebruikgeving) (z : Huuropzegging) (exploitOfAangetekend : Bool) : Bool := exploitOfAangetekend && n.magOpzeggen wie i z 6

/-- **De kinderen van een overleden winkelier kunnen de huur met zes maanden opzeggen**, waar hij zelf vaak nog jaren vastzat. -/
theorem art7_302_kinderen : let d := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }; let i : Ingebruikgeving := { object := .zaak voorbeeldWoning .kleinhandel true, redelijkeBezwarenVerwacht := true }
    art7_302_opzeggen n .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 12, 1⟩, []⟩ true = true ∧ art7_302_opzeggen n .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 11, 30⟩, []⟩ true = false ∧ art7_302_opzeggen n .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 12, 1⟩, []⟩ false = false ∧
    n.magOpzeggen .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 7, 1⟩, []⟩ = true := by decide +kernel

/-! ## Een nieuwe huurprijs (art. 7:303–7:305) -/

/-- Wat er voor een nieuwe huurprijs telt (art. 7:303 lid 1 en 7:304 lid 1 en 2). -/
@[artikel "7:303" 1, artikel "7:304" 1, artikel "7:304" 2]
structure Huurprijsherziening where
  /-- Lid 1 onder a: de overeenkomst geldt voor bepaalde tijd; de afgesproken duur is op deze dag om. `none`: onbepaalde tijd. -/
  bepaaldeDuurTot : Option Dag := none
  /-- De dag waarop de laatste door partijen vastgestelde huur inging, of waarop de laatste door de rechter vastgestelde huur werd gevorderd. -/
  laatsteVaststelling : Dag
  gevorderd : Dag
  /-- Art. 7:304 lid 2: de dag waarop de rechter is gevraagd een deskundige te benoemen; die telt dan als dag van de vordering. -/
  deskundigeVerzocht : Option Dag := none
  /-- Art. 7:304 lid 1: er is een advies van een of meer samen of door de rechter benoemde deskundigen bij gevoegd. -/
  advies : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:304 lid 2: de dag die als dag van de vordering geldt. -/
@[artikel "7:304" 2]
def Huurprijsherziening.peildag (h : Huurprijsherziening) : Dag := h.deskundigeVerzocht.getD h.gevorderd

/-- Art. 7:303 lid 1 en 7:304 lid 1: kan de rechter de vordering behandelen? Na afloop van de afgesproken duur, en in andere gevallen vijf jaar na de laatste vaststelling; altijd met een deskundigenadvies. -/
@[artikel "7:303" 1, artikel "7:304" 1]
def Huurprijsherziening.ontvankelijk (h : Huurprijsherziening) : Bool := h.advies && decide (h.bepaaldeDuurTot.getD (jarenLater h.laatsteVaststelling 5) ≤ h.peildag)

/-- **Geen rapport, geen lagere huur.** Vijf jaar na de laatste huurprijs kunnen huurder en verhuurder allebei naar de rechter, maar alleen met een deskundigenadvies. Wie de rechter eerst om een deskundige vraagt, verliest geen tijd. -/
theorem art7_303_rapport : let h : Huurprijsherziening := { laatsteVaststelling := Datum.nr ⟨2021, 3, 1⟩, gevorderd := Datum.nr ⟨2026, 3, 1⟩ }
    h.ontvankelijk = true ∧ Huurprijsherziening.ontvankelijk { h with gevorderd := Datum.nr ⟨2026, 2, 28⟩ } = false ∧ Huurprijsherziening.ontvankelijk { h with advies := false } = false ∧ Huurprijsherziening.ontvankelijk { h with bepaaldeDuurTot := some (Datum.nr ⟨2028, 1, 1⟩) } = false ∧
    Huurprijsherziening.ontvankelijk { h with bepaaldeDuurTot := some (Datum.nr ⟨2024, 1, 1⟩) } = true ∧ Huurprijsherziening.peildag { h with deskundigeVerzocht := some (Datum.nr ⟨2026, 3, 1⟩), gevorderd := Datum.nr ⟨2026, 11, 1⟩ } = Datum.nr ⟨2026, 3, 1⟩ := by decide +kernel

/-- De huur van een vergelijkbare bedrijfsruimte ter plaatse (art. 7:303 lid 2). -/
@[artikel "7:303" 2]
structure Vergelijkingshuur where
  /-- De dag waarop deze huur gold. -/
  op : Dag
  huur : Nat
  /-- Het prijspeil op die dag en op de dag van de vordering, als indexcijfers. -/
  indexToen : Nat
  indexNu : Nat
  deriving DecidableEq, Repr

/-- Art. 7:303 lid 2: de huur, herleid naar het prijspeil van de vordering. -/
@[artikel "7:303" 2]
def Vergelijkingshuur.herleid (v : Vergelijkingshuur) : Nat := v.huur * v.indexNu / v.indexToen

/-- Art. 7:303 lid 2: het gemiddelde van de vergelijkbare huren uit de vijf jaar voor de vordering, elk herleid; `none`: er zijn geen gegevens en de rechter schat. -/
@[artikel "7:303" 2]
def gemiddeldeHuur (vs : List Vergelijkingshuur) (gevorderd : Dag) : Option Nat :=
  let mee := vs.filter fun v => decide (v.op < gevorderd) && decide (gevorderd ≤ jarenLater v.op 5)
  if mee.isEmpty then none else some ((mee.map (·.herleid)).sum / mee.length)

/-- Art. 7:303 lid 1–3: de nieuwe huurprijs. `schatting`: van de rechter, als er geen vergelijking is. `verbeteringHuurder`: het deel dat komt door verbeteringen op kosten van de huurder; een verhoging gaat daarvoor niet door. -/
@[artikel "7:303" 1, artikel "7:303" 2, artikel "7:303" 3]
def nadereHuurprijs (oud : Nat) (vergelijking : Option Nat) (schatting verbeteringHuurder : Nat) : Nat := let nieuw := vergelijking.getD schatting; if oud < nieuw then max oud (nieuw - verbeteringHuurder) else nieuw

/-- **De huur van een winkel gaat naar het gemiddelde van de buurt, omhoog of omlaag.** Een huur van zes jaar geleden telt niet mee, oude huren worden geïndexeerd, en wat de winkelier zelf verbouwde, mag hem geen hogere huur kosten. -/
theorem art7_303_buurt (o n : Nat) (h : o < n) : let g := Datum.nr ⟨2026, 3, 1⟩; let v1 : Vergelijkingshuur := ⟨Datum.nr ⟨2023, 3, 1⟩, 200000, 100, 110⟩; let v2 : Vergelijkingshuur := ⟨Datum.nr ⟨2025, 3, 1⟩, 240000, 108, 110⟩; let oud : Vergelijkingshuur := ⟨Datum.nr ⟨2021, 2, 28⟩, 900000, 90, 110⟩
    gemiddeldeHuur [v1, v2, oud] g = some 232222 ∧ gemiddeldeHuur [{ oud with op := Datum.nr ⟨2021, 3, 1⟩ }] g = some 1100000 ∧ gemiddeldeHuur [oud] g = none ∧ gemiddeldeHuur [{ v1 with op := g }] g = none ∧ nadereHuurprijs 250000 (some 232222) 0 0 = 232222 ∧ nadereHuurprijs 200000 (some 232222) 0 20000 = 212222 ∧
    nadereHuurprijs 200000 none 210000 0 = 210000 ∧ nadereHuurprijs o (some n) 0 n = o := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by decide, by decide, ?_⟩
  simp [nadereHuurprijs, h]

/-- Art. 7:303 lid 4: vanaf welke dag de nieuwe huur geldt, en over hoeveel jaar de rechter haar hoogstens geleidelijk invoert. `anders`: een andere dag wegens bijzondere omstandigheden, op vordering van een partij. -/
@[artikel "7:303" 4]
def Huurprijsherziening.ingang (h : Huurprijsherziening) (anders : Option Dag) (aanpassingsjaren : Nat) : Dag × Nat := (anders.getD h.peildag, min aanpassingsjaren 5)

/-- **De nieuwe huur werkt terug tot de dag van de vordering**, en wordt hoogstens over vijf jaar uitgesmeerd. -/
theorem art7_303_terug (h : Huurprijsherziening) (n : Nat) (d : Dag) : (h.ingang none n).1 = h.peildag ∧ (h.ingang none n).2 ≤ 5 ∧ (h.ingang (some d) n).1 = d ∧ (h.ingang none 3).2 = 3 := ⟨rfl, Nat.min_le_right _ _, rfl, rfl⟩

/-- Art. 7:304 lid 3: wie het deskundigenadvies betaalt: het zijn proceskosten, die de verliezer draagt (art. 237 Rv); bij verdeling van de kosten draagt ieder zijn deel. -/
@[artikel "7:304" 3]
def art7_304_adviesVoorVerhuurder (kosten : Nat) (verhuurderVerliest gecompenseerd : Bool) (eigenDeelVerhuurder : Nat) : Nat := if gecompenseerd then min kosten eigenDeelVerhuurder else if verhuurderVerliest then kosten else 0

vereist WetboekVanBurgerlijkeRechtsvordering art "237" voor art7_304_adviesVoorVerhuurder omdat "de verliezer betaalt de proceskosten, die de rechter kan compenseren"
vereist WetboekVanBurgerlijkeRechtsvordering art "187" voor art7_304_adviesVoorVerhuurder omdat "de begroting van en het voorschot voor de deskundige"
vereist WetboekVanBurgerlijkeRechtsvordering art "188" voor art7_304_adviesVoorVerhuurder omdat "de termijn voor het voorschot"
vereist WetboekVanBurgerlijkeRechtsvordering art "191" voor art7_304_adviesVoorVerhuurder omdat "loon en schadeloosstelling van de deskundige"
vereist WetboekVanBurgerlijkeRechtsvordering art "244" voor art7_304_adviesVoorVerhuurder omdat "kosten die voorlopig in debet zijn gesteld"

/-- **Wie de huurprijszaak verliest, betaalt ook de deskundige.** -/
theorem art7_304_kosten (k e : Nat) : art7_304_adviesVoorVerhuurder k true false e = k ∧ art7_304_adviesVoorVerhuurder k false false e = 0 ∧ art7_304_adviesVoorVerhuurder 300000 true true 150000 = 150000 := ⟨rfl, rfl, by decide⟩

/-- Art. 7:305 lid 2, 7:309 lid 5 en 7:310 lid 4: een gebouw waarin een bedrijf wordt uitgeoefend, ook als het geen bedrijfsruimte van art. 7:290 is, zoals een kantoor of fabriek. -/
@[artikel "7:305" 2, artikel "7:309" 5, artikel "7:310" 4]
def Verhuurobject.vanBedrijf (v : Verhuurobject) (voorAnderBedrijf : Bool) : Bool := v.bedrijfsruimte || (Ontruimingsverzoek.gebouw v && voorAnderBedrijf)

/-- Art. 7:305: de huur nadat de verhuurder op last van de gemeente (art. 13 of 15 Woningwet) isoleerde of de ketel verving. `redelijk`: het deel van de kosten dat hij redelijkerwijs kan doorberekenen; bij onenigheid stelt de rechter het vast. -/
@[artikel "7:305" 1, artikel "7:305" 2]
def art7_305_huur (v : Verhuurobject) (voorAnderBedrijf opLastGemeente : Bool) (w : Woningverbetering) (oud redelijk : Nat) : Nat := if v.vanBedrijf voorAnderBedrijf && opLastGemeente && w.voorziening then oud + redelijk else oud

vereist Woningwet art "13" voor art7_305_huur omdat "de gemeente verplicht de eigenaar tot voorzieningen"
vereist Woningwet art "15" voor art7_305_huur omdat "een last onder bestuursdwang of dwangsom om dat besluit na te leven"

/-- **Moet de verhuurder van de gemeente isoleren, dan mag de huur van een winkel én van een kantoor omhoog**, zonder vijf jaar te wachten. Doet hij het uit zichzelf, dan niet op deze grond. -/
theorem art7_305_isolatie (o r : Nat) : let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true
    art7_305_huur winkel false true .isolatieSchil o r = o + r ∧ art7_305_huur voorbeeldKantoor true true .isolatieSchil o r = o + r ∧ art7_305_huur voorbeeldKantoor false true .isolatieSchil o r = o ∧ art7_305_huur winkel false false .isolatieSchil o r = o ∧ art7_305_huur winkel false true .anders o r = o ∧
    art7_305_huur voorbeeldHuis true true .isolatieSchil o r = o := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Vergoedingen na het einde (art. 7:308–7:310) -/

/-- De verhuurder profiteert van de klanten van de vertrokken huurder (art. 7:308). -/
@[artikel "7:308" 1, artikel "7:308" 2, artikel "7:308" 3]
structure Goodwill where
  einde : Dag
  opgezegdDoorVerhuurder : Bool := true
  /-- De dag waarop in het pand een gelijksoortig bedrijf begon. -/
  gelijksoortigVanaf : Option Dag
  voordeel : Nat
  /-- Lid 2: het deel daarvan dat komt door de aard of ligging van het pand of door veranderingen eraan. -/
  doorLiggingOfVerandering : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 7:308: tot welk voordeel de huurder of bevoegde onderhuurder een billijke vergoeding kan vragen. Niet als het nieuwe bedrijf pas na meer dan een jaar begon. -/
@[artikel "7:308" 1, artikel "7:308" 2, artikel "7:308" 3]
def Goodwill.grondslag (g : Goodwill) (wie : Gedupeerde) : Nat :=
  if g.opgezegdDoorVerhuurder && art7_297_tegemoetkoming true wie && g.gelijksoortigVanaf.any (fun d => decide (g.einde ≤ d) && decide (d ≤ jarenLater g.einde 1)) then g.voordeel - g.doorLiggingOfVerandering else 0

/-- **Zet de verhuurder de bakker eruit en begint er een nieuwe bakker, dan betaalt hij voor de klanten**, niet voor de mooie plek. Na een jaar leegstand of als de bakker zelf opzegde, niet. -/
theorem art7_308_bakker (d : Option Dag) (b : Bool) : let e := Datum.nr ⟨2026, 3, 1⟩; let g : Goodwill := { einde := e, gelijksoortigVanaf := some (Datum.nr ⟨2027, 3, 1⟩), voordeel := 1000000, doorLiggingOfVerandering := 300000 }
    g.grondslag .huurder = 700000 ∧ Goodwill.grondslag { g with gelijksoortigVanaf := some (Datum.nr ⟨2027, 3, 2⟩) } .huurder = 0 ∧ Goodwill.grondslag { g with gelijksoortigVanaf := none } .huurder = 0 ∧ Goodwill.grondslag { g with opgezegdDoorVerhuurder := false, gelijksoortigVanaf := d } .huurder = 0 ∧
    g.grondslag (.onderhuurder false b) = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> simp [Goodwill.grondslag, art7_297_tegemoetkoming]

/-- Opzegging omdat het gebouw wordt afgebroken voor werken in het algemeen belang (art. 7:309). -/
@[artikel "7:309" 1, artikel "7:309" 2, artikel "7:309" 3, artikel "7:309" 4]
structure Afbraakopzegging where
  object : Verhuurobject
  voorAnderBedrijf : Bool := false
  opgezegd : Dag
  /-- De dag waarop de verhuurder die nu aansprakelijk is, de huur kreeg (art. 7:226), of eigenaar werd nadat de huur al was geëindigd. `none`: er is geen overgang. -/
  overgang : Option Dag
  /-- De dag waarop de afbraak begon. -/
  afbraak : Option Dag := none
  /-- Wat over de reden van de opzegging bewezen is: vanwege die afbraak of juist niet. -/
  bewezenReden : Option Bool := none
  /-- Het gaat om werken in het algemeen belang. -/
  algemeenBelang : Bool := false
  /-- Lid 4: reconstructie van een bebouwde kom volgens een omgevingsplan. -/
  reconstructieKom : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:309 lid 3: hield de opzegging verband met de afbraak? Dat wordt vermoed als die binnen zes jaar begint. -/
@[artikel "7:309" 3]
def Afbraakopzegging.wegensAfbraak (a : Afbraakopzegging) : Bool := a.bewezenReden.getD (a.afbraak.any (· ≤ jarenLater a.opgezegd 6))

/-- Art. 7:309 lid 1, 2, 4 en 5: is een schadeloosstelling verschuldigd voor de verloren kans dat de huur was doorgegaan? Of de opzegging voor of na de overgang kwam, maakt niet uit. -/
@[artikel "7:309" 1, artikel "7:309" 2, artikel "7:309" 4, artikel "7:309" 5]
def Afbraakopzegging.schadeloosstelling (a : Afbraakopzegging) : Bool := a.object.vanBedrijf a.voorAnderBedrijf && a.overgang.isSome && a.wegensAfbraak && (a.algemeenBelang || a.reconstructieKom)

/-- **Koopt de gemeente het winkelpand om het te slopen voor een nieuw stadshart, dan krijgt de winkelier schadeloosstelling**, ook als de vorige eigenaar al had opgezegd. Begint de sloop binnen zes jaar, dan moet de gemeente bewijzen dat de opzegging daar niets mee te maken had. -/
theorem art7_309_stadshart : let o := Datum.nr ⟨2026, 3, 1⟩; let a : Afbraakopzegging := { object := .zaak voorbeeldWoning .kleinhandel true, opgezegd := o, overgang := some (o - 100), afbraak := some (Datum.nr ⟨2032, 3, 1⟩), reconstructieKom := true }
    a.schadeloosstelling = true ∧ Afbraakopzegging.schadeloosstelling { a with overgang := some (o + 100) } = true ∧ Afbraakopzegging.schadeloosstelling { a with overgang := none } = false ∧ Afbraakopzegging.schadeloosstelling { a with afbraak := some (Datum.nr ⟨2032, 3, 2⟩) } = false ∧
    Afbraakopzegging.schadeloosstelling { a with bewezenReden := some false } = false ∧ Afbraakopzegging.schadeloosstelling { a with afbraak := none, bewezenReden := some true } = true ∧ Afbraakopzegging.schadeloosstelling { a with reconstructieKom := false } = false ∧
    Afbraakopzegging.schadeloosstelling { a with reconstructieKom := false, algemeenBelang := true } = true ∧ Afbraakopzegging.schadeloosstelling { a with object := voorbeeldKantoor, voorAnderBedrijf := true } = true ∧ Afbraakopzegging.schadeloosstelling { a with object := voorbeeldKantoor } = false := by decide +kernel

/-- Art. 7:310 lid 2–4: de schadeloosstelling na ontbinding voor een andere functie: de schade, naar de kans in procenten dat de huur zonder de overgang had voortgeduurd; schade door veranderingen die kennelijk zijn gemaakt om meer te krijgen, telt niet. -/
@[artikel "7:310" 2, artikel "7:310" 3, artikel "7:310" 4]
def art7_310_schadeloos (f : Functiewijziging) (v : Verhuurobject) (voorAnderBedrijf : Bool) (schade doorVerandering kansProcent : Nat) : Nat := if f.ontbinden && v.vanBedrijf voorAnderBedrijf then (schade - doorVerandering) * min kansProcent 100 / 100 else 0

/-- **De bewoner heeft een bodem van een of twee jaar huur, de winkelier niet** (art. 7:281 lid 2): hij krijgt alleen de schade, en minder naarmate zijn huur toch al wankel was. -/
theorem art7_310_geenBodem (d : Dag) : let f : Functiewijziging := { overgang := .overdracht }; let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true
    art7_310_schadeloos f winkel false 0 0 100 = 0 ∧ 900000 ≤ art7_281_schadeloos 900000 d d 0 0 ∧ art7_310_schadeloos f winkel false 1000000 200000 50 = 400000 ∧ art7_310_schadeloos f voorbeeldKantoor true 1000000 0 100 = 1000000 ∧ art7_310_schadeloos { f with door := .ander } winkel false 1000000 0 100 = 0 := by
  refine ⟨rfl, ?_, by decide, by decide, rfl⟩
  simp only [art7_281_schadeloos]; split <;> decide

/-- De kans op voortzetting telt voor hoogstens honderd procent: niemand krijgt meer dan zijn schade. -/
theorem art7_310_hoogstens (f : Functiewijziging) (v : Verhuurobject) (b : Bool) (s d k : Nat) : art7_310_schadeloos f v b s d k ≤ s := by
  simp only [art7_310_schadeloos]
  split
  · exact Nat.le_trans (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.min_le_right _ _))) (Nat.sub_le _ _)
  · exact Nat.zero_le _

/-! ## Grensdagen -/

/-- **De laatste dag telt nog mee.** Bij een einde in overleg loopt de huur tot en met die dag; zonder opzegging loopt zij door en valt er niets te vorderen. Een vonnis dat op de ontruimingsdag zelf uitvoerbaar bij voorraad is, werkt die dag. Toestemming op de dag van de vordering is op tijd. -/
theorem art7_295_laatsteDag (d : Dag) : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let t := Datum.nr ⟨2031, 1, 1⟩; let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := t, gronden := [.bedrijfsvoering false] }
    ({ huur := h, samenBeeindigd := some t } : Bedrijfsverloop).loopt t = true ∧ ({ huur := h, samenBeeindigd := some t } : Bedrijfsverloop).loopt (t + 1) = false ∧ ({ huur := h } : Bedrijfsverloop).loopt d = true ∧ ({ huur := h } : Bedrijfsverloop).kanVorderen d = false ∧
    ({ huur := h, opzegging := some o, vonnis := some (t + 9, some (t + 9)), bijVoorraad := true } : Bedrijfsverloop).loopt (t + 9) = false ∧ ({ huur := h, opzegging := some o, toegestemd := some t } : Bedrijfsverloop).kanVorderen t = false := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, by decide +kernel, by decide +kernel⟩

/-- Een afweging van belangen is geen vaste grond; de rechter hoeft daarop nooit toe te wijzen. -/
theorem art7_296_afweging (z n : Bool) (m : Bedrijfshuur.Moment) (op : Dag) : (Bedrijfsgrond.belangenafweging z n).aanwezig op = false ∧ (Bedrijfsgrond.belangenafweging z n).ruimte m op ≠ .moetToewijzen := by
  refine ⟨rfl, ?_⟩
  cases z <;> cases n <;> cases m <;> simp [Bedrijfsgrond.ruimte]

/-- Ook als de rechter een kortere termijn noemt, duurt de rust een jaar, en niet langer. -/
theorem art7_300_jaar : let u := Datum.nr ⟨2026, 3, 1⟩
    art7_300_opnieuw u (some (u + 10)) false (Datum.nr ⟨2027, 3, 1⟩) = true ∧ art7_300_opnieuw u (some (u + 10)) false (Datum.nr ⟨2027, 2, 28⟩) = false := by decide +kernel

/-- Een nieuwe bakker die op de dag van het einde begint, telt mee. Zonder afbraak en zonder bewijs is er geen verband met werken in het algemeen belang. -/
theorem art7_308_zelfdeDag (v : Verhuurobject) : let e := Datum.nr ⟨2026, 3, 1⟩
    Goodwill.grondslag { einde := e, gelijksoortigVanaf := some e, voordeel := 5000 } .huurder = 5000 ∧ Afbraakopzegging.wegensAfbraak { object := v, opgezegd := e, overgang := some e } = false := ⟨by decide +kernel, rfl⟩

end Wetgeving.BurgerlijkWetboek
