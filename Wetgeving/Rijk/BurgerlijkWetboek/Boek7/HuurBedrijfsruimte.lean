import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEindeWoonruimte

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 6: huur van bedrijfsruimte (art. 7:290–7:310)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Winkels, cafés, hotels en campings (`Verhuurobject.bedrijfsruimte`). De huur loopt meestal twee termijnen van samen tien jaar. "Het einde van de termijn" is hier de eerste dag erna: een huur van vijf jaar vanaf 1 januari 2026 eindigt op 1 januari 2031. Bedragen in centen.
Indeplaatsstelling (art. 7:307) staat in `Medehuur.lean`; onderhuur (art. 7:306) en extra kans (art. 7:298) staan bij dezelfde regels voor woonruimte. De smoes (art. 7:299) staat hier als `Bedrijfssmoes` en rekent met `Voorgenomengebruik` uit `HuurEindeWoonruimte.lean`.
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

/-- **De woning achter de winkel volgt de winkel, het losse appartement erboven niet.** Wie daar woont, heeft dan de gewone bescherming van woonruimte. Bij een kantoor hoort nooit bedrijfsruimte. Op zichzelf bekeken is ook de afhankelijke woning woonruimte (art. 7:233); lid 3 rekent haar toch tot de bedrijfsruimte. -/
theorem art7_290_winkelwoning (m : Meeverhuurd) : let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true
    (Meeverhuurd.woning true).alsBedrijfsruimte winkel = true ∧ (Meeverhuurd.woning false).alsBedrijfsruimte winkel = false ∧ Meeverhuurd.aanhorigheidOfGrond.alsBedrijfsruimte winkel = true ∧ m.alsBedrijfsruimte voorbeeldKantoor = false ∧ voorbeeldHuis.woonruimte = true ∧ voorbeeldHuis.bedrijfsruimte = false := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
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

/-- Art. 7:293 lid 1 en 7:300 lid 2: is `tegen` een dag waartegen kan worden opgezegd? Dat is de eerste dag nadat een termijn om is (`naMaandenVanaf`). Vanzelf eindigt de huur nooit. Leeskeuze: wordt ook tegen het einde van de nieuwe bepaalde tijd (`daarna`) niet opgezegd, dan loopt de huur voor onbepaalde tijd door en kan zij tegen elke latere dag worden opgezegd, zoals na een huur van tien jaar of langer; de wet regelt dat niet.
Andere lezing: er begint telkens weer zo'n bepaalde tijd. -/
@[artikel "7:293" 1, artikel "7:300" 1, artikel "7:300" 2]
def moment (h : Bedrijfshuur) (tegen : Dag) : Option Moment :=
  let een := naMaandenVanaf h.ingang h.eersteTermijn
  let twee := naMaandenVanaf h.ingang (h.eersteTermijn + h.tweedeTermijn)
  if tegen = een then some (if h.tweedeTermijn = 0 then .langeHuur else .eersteTermijn)
  else if tegen = twee then some .tweedeTermijn
  else if twee < tegen && h.daarna.all (fun n => decide (naMaandenVanaf twee n ≤ tegen)) then some .voortgezet else none

end Bedrijfshuur

/-- **Een winkelhuur voor drie jaar geldt voor vijf, en daarna nog eens vijf.** Opzeggen kan alleen tegen 1 januari 2031 en 1 januari 2036, daarna tegen elke dag. Bij zeven jaar komt er drie jaar bij; bij twaalf jaar is er maar één vast moment, en daarna kan het tegen elke dag. -/
theorem art7_293_momenten : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 36 }
    h.moment (Datum.nr ⟨2029, 1, 1⟩) = none ∧ h.moment (Datum.nr ⟨2031, 1, 1⟩) = some .eersteTermijn ∧ h.moment (Datum.nr ⟨2036, 1, 1⟩) = some .tweedeTermijn ∧ h.moment (Datum.nr ⟨2037, 5, 17⟩) = some .voortgezet ∧
    Bedrijfshuur.moment { h with afgesproken := 84 } (Datum.nr ⟨2033, 1, 1⟩) = some .eersteTermijn ∧ Bedrijfshuur.moment { h with afgesproken := 84 } (Datum.nr ⟨2036, 1, 1⟩) = some .tweedeTermijn ∧ Bedrijfshuur.moment { h with afgesproken := 144 } (Datum.nr ⟨2038, 1, 1⟩) = some .langeHuur ∧ Bedrijfshuur.moment { h with afgesproken := 144 } (Datum.nr ⟨2036, 1, 1⟩) = none ∧ Bedrijfshuur.moment { h with afgesproken := 144 } (Datum.nr ⟨2039, 6, 1⟩) = some .voortgezet ∧
    Bedrijfshuur.moment { h with afgesproken := 120 } (Datum.nr ⟨2036, 1, 1⟩) = some .langeHuur ∧ Bedrijfshuur.moment { h with daarna := some 60 } (Datum.nr ⟨2037, 5, 17⟩) = none ∧ Bedrijfshuur.moment { h with daarna := some 60 } (Datum.nr ⟨2041, 1, 1⟩) = some .voortgezet := by decide +kernel

/-- **Wie de nieuwe vijf jaar laat verlopen zonder op te zeggen, zit niet voor altijd vast** (art. 7:300 lid 1 en 2, gekozen lezing). Ingang 1 januari 2026, na tien jaar nog eens vijf: tot 1 januari 2041 kan het niet, daarna tegen elke dag. -/
theorem art7_300_naNieuweTermijn : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60, daarna := some 60 }; let j := Datum.nr ⟨2041, 1, 1⟩
    h.moment (j - 1) = none ∧ h.moment j = some .voortgezet ∧ h.moment (j + 1) = some .voortgezet ∧ h.moment (Datum.nr ⟨2042, 6, 2⟩) = some .voortgezet := by decide +kernel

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

/-- Art. 7:301 lid 2 en 3: welke huur geldt als het gebruik op dag `d` nog duurt? "Langer dan twee jaar" is vanaf de eerste dag van het derde jaar: begon het gebruik op 1 januari 2026, dan op 1 januari 2028, en begon het op 29 februari 2024, dan op 1 maart 2026. Dan geldt van rechtswege een huur van vijf jaar vanaf het begin; `none`: dat gevolg is er (nog) niet. -/
@[artikel "7:301" 2, artikel "7:301" 3]
def KorteBedrijfshuur.omgezet (k : KorteBedrijfshuur) (d : Dag) : Option Bedrijfshuur :=
  let tweeJaar := naMaandenVanaf k.ingang 24
  if k.vrij && decide (tweeJaar ≤ d) && !k.nieuwGewoon && !k.nieuwAfwijkend.any (· < tweeJaar) then some { ingang := k.ingang, afgesproken := 60 } else none

/-- Art. 7:301 lid 4: wijst de rechter de goedkeuring af, dan kan hij de huur op verzoek van de verhuurder laten eindigen en ontruiming bepalen. -/
@[artikel "7:301" 4]
def art7_301_lid4_ontruiming (verzochtBinnenTweeJaar goedgekeurd verhuurderVraagt : Bool) (ontruiming : Dag) : Option (Huurbeslissing × Dag) := if verzochtBinnenTweeJaar && !goedgekeurd && verhuurderVraagt then some (.korteHuurEindigt, ontruiming) else none

/-- **Een pop-upwinkel mag twee jaar, en op dag één van het derde jaar zit de verhuurder aan vijf jaar vast.** De eerste twee tellen mee, dus nog drie. Wie op tijd de rechter om goedkeuring van een langere proef vraagt, voorkomt dat. -/
theorem art7_301_popup (o : Dag) : let k : KorteBedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 24 }; let grens := Datum.nr ⟨2028, 1, 1⟩
    k.vrij = true ∧ KorteBedrijfshuur.vrij { k with afgesproken := 25 } = false ∧ k.omgezet (grens - 1) = none ∧ ((k.omgezet grens).bind (·.moment (Datum.nr ⟨2031, 1, 1⟩))) = some .eersteTermijn ∧ KorteBedrijfshuur.omgezet { k with nieuwGewoon := true } grens = none ∧
    KorteBedrijfshuur.omgezet { k with nieuwAfwijkend := some (grens - 1) } grens = none ∧ (KorteBedrijfshuur.omgezet { k with nieuwAfwijkend := some grens } grens).isSome = true ∧ art7_301_lid4_ontruiming true false true o = some (.korteHuurEindigt, o) ∧ ((art7_301_lid4_ontruiming true false true o).bind fun (b, dag) => b.ontruimingsveroordeling dag) = some o ∧
    art7_301_lid4_ontruiming true true true o = none ∧ art7_301_lid4_ontruiming true false false o = none ∧ art7_301_lid4_ontruiming false false true o = none := by
  refine ⟨by decide, by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl⟩

/-- **Ging de winkel op 29 februari 2024 open, dan zijn op 28 februari 2026 de twee jaar net vol en zit de verhuurder pas op 1 maart vast** (art. 7:301 lid 2). Die huur eindigt dan op zijn vroegst per 1 maart 2029. -/
theorem art7_301_schrikkeldag : let k : KorteBedrijfshuur := { ingang := Datum.nr ⟨2024, 2, 29⟩, afgesproken := 24 }; let f := Datum.nr ⟨2026, 2, 28⟩; let m := Datum.nr ⟨2029, 3, 1⟩
    k.omgezet f = none ∧ (k.omgezet (f + 1)).isSome = true ∧ ((k.omgezet (f + 1)).bind (·.moment m)) = some .eersteTermijn ∧ ((k.omgezet (f + 1)).bind (·.moment (m - 1))) = none := by decide +kernel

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

/-- Art. 7:296 lid 2: houdt de wachttijd van drie jaar na de opvolging deze opzegging van dag `op` tegen? Niet als de nieuwe verhuurder familie van de vorige is. Leeskeuze, zoals bij `Eigengebruikvordering.geblokkeerd`: een opzegging van vóór de kennisgeving wordt ook tegengehouden. Andere lezing: zij ligt niet "binnen drie jaar nadat" en is dus vrij. -/
@[artikel "7:296" 2]
def art7_296_wachttijd (opvolging : Option (Bedrijfsgebruiker × Option Dag)) (op : Dag) : Bool := opvolging.any fun (band, kennis) => !band.inKring && kennis.all fun k => decide (op ≤ termijnEinde k 3)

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
    art7_296_wachttijd (some (.ander, some k)) drie = true ∧ art7_296_wachttijd (some (.ander, some k)) (drie + 1) = false ∧ art7_296_wachttijd (some (.ander, none)) (drie + 1) = true ∧ art7_296_wachttijd (some (.verwant ⟨0, 1⟩, some k)) k = false ∧ art7_296_wachttijd none k = false ∧ art7_296_wachttijd (some (.ander, some k)) (k - 50) = true ∧
    Eigengebruikvordering.geblokkeerd { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true, opvolging := some (some k) } k = true ∧
    Eigengebruikvordering.geblokkeerd { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true, opvolging := some (some k) } (k - 50) = true := by decide +kernel

/-! ## Opzeggen en doorlopen (art. 7:293–7:295, 7:297, 7:300 en 7:302) -/

/-- Art. 7:300 lid 4: kan op dag `d` opnieuw worden opgezegd na een afwijzing? "Nadat een termijn van een jaar is verstreken nadat" zij onherroepelijk werd, dus vanaf de dag na de laatste dag van dat jaar. Stelde de rechter een langere termijn, dan vanaf de dag na de laatste dag daarvan (`doorRechter`).
De wachttijd geldt niet als uit de overeenkomst een nieuwe bepaalde termijn volgt. -/
@[artikel "7:300" 4]
def art7_300_opnieuw (onherroepelijk : Dag) (doorRechter : Option Dag) (nieuweTermijnUitContract : Bool) (d : Dag) : Bool := let jaar := termijnEinde onherroepelijk 1; nieuweTermijnUitContract || decide (doorRechter.elim jaar (max jaar) < d)

/-- Een eerdere vordering om de huur te beëindigen, die de rechter afwees (art. 7:300 lid 4). -/
@[artikel "7:300" 4]
structure Bedrijfsafwijzing where
  onherroepelijk : Dag
  /-- De laatste dag van de langere termijn die de rechter stelde. -/
  doorRechter : Option Dag := none
  /-- Uit de overeenkomst volgt een nieuwe bepaalde termijn, tegen het einde waarvan weer kan worden opgezegd. Leeskeuze: vul ook `true` in na een afwijzing tegen het einde van de eerste termijn. De tweede termijn volgt dan wel uit art. 7:292 lid 2, maar tegen het einde daarvan mag de verhuurder volgens art. 7:293 lid 1 opzeggen.
  Andere lezing, naar de letter: die termijn vloeit niet "uit de overeenkomst" voort, dus dan `false` en geldt de wachttijd. -/
  nieuweTermijnUitContract : Bool := false
  deriving DecidableEq, Repr

/-- Een opzegging van bedrijfsruimte (art. 7:293 lid 2 en 7:294). -/
@[artikel "7:293" 2, artikel "7:294"]
structure Bedrijfsopzegging where
  door : Opzegger
  op : Dag
  tegen : Dag
  exploitOfAangetekend : Bool := true
  gronden : List Bedrijfsgrond := []
  /-- Art. 7:300 lid 4: de rechter wees eerder een vordering af. -/
  eerderAfgewezen : Option Bedrijfsafwijzing := none
  deriving DecidableEq, Repr

/-- Art. 7:293 lid 1 en 2, 7:294 en 7:300 lid 3: is de opzegging geldig? Tegen een van de vaste momenten, ten minste een jaar van tevoren, bij exploot of aangetekend, en door de verhuurder met gronden. Anders dan bij woonruimte schuift een te late opzegging niet op. Na een afwijzing kan het pas weer "rechtsgeldig" als de wachttijd van art. 7:300 lid 4 om is. Leeskeuzen:
* Die wachttijd geldt alleen voor de verhuurder: alleen hij zegt dan "opnieuw" op. Andere lezing: de zin noemt niemand en bindt ook de huurder.
* De termijn van "tenminste een jaar" loopt van datum tot datum, zoals een opzegtermijn bij woonruimte. Andere lezing: het moet een vol jaar zijn; op 29 februari opzeggen kan dan pas tegen 1 maart. -/
@[artikel "7:293" 1, artikel "7:293" 2, artikel "7:294", artikel "7:300" 3, artikel "7:300" 4]
def Bedrijfsopzegging.geldig (o : Bedrijfsopzegging) (h : Bedrijfshuur) : Bool :=
  (h.moment o.tegen).isSome && o.exploitOfAangetekend && decide (jarenLater o.op 1 ≤ o.tegen) && (o.door == .huurder || (!o.gronden.isEmpty && o.eerderAfgewezen.all fun a => art7_300_opnieuw a.onherroepelijk a.doorRechter a.nieuweTermijnUitContract o.op))

/-- **Een dag te laat opzeggen kost een winkelier vijf jaar.** Zijn huur loopt tot 1 januari 2031; de brief moet er uiterlijk op 1 januari 2030 zijn. De verhuurder moet er een reden in zetten, de huurder niet. -/
theorem art7_293_dagTeLaat : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let o : Bedrijfsopzegging := { door := .huurder, op := Datum.nr ⟨2030, 1, 1⟩, tegen := Datum.nr ⟨2031, 1, 1⟩ }
    o.geldig h = true ∧ Bedrijfsopzegging.geldig { o with op := Datum.nr ⟨2030, 1, 2⟩ } h = false ∧ Bedrijfsopzegging.geldig { o with tegen := Datum.nr ⟨2031, 2, 1⟩ } h = false ∧ Bedrijfsopzegging.geldig { o with exploitOfAangetekend := false } h = false ∧
    Bedrijfsopzegging.geldig { o with door := .verhuurder } h = false ∧ Bedrijfsopzegging.geldig { o with door := .verhuurder, gronden := [.bedrijfsvoering false] } h = true := by decide +kernel

/-- **Verliest de verhuurder van een winkel, dan is een nieuwe opzegging binnen het jaar niet geldig** (art. 7:300 lid 4). Afgewezen op 1 maart 2037: op 1 juni 2037 opzeggen doet niets, vanaf 2 maart 2038 wel. Volgt uit het contract een nieuwe bepaalde termijn, dan hoeft hij niet te wachten, en de huurder hoeft dat nooit. -/
theorem art7_300_lid4_ongeldig : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let a : Bedrijfsafwijzing := { onherroepelijk := Datum.nr ⟨2037, 3, 1⟩ }; let m := Datum.nr ⟨2038, 3, 1⟩
    let o (op : Dag) (a : Bedrijfsafwijzing) : Bedrijfsopzegging := { door := .verhuurder, op, tegen := Datum.nr ⟨2039, 7, 1⟩, gronden := [.bedrijfsvoering false], eerderAfgewezen := some a }; let juni := Datum.nr ⟨2037, 6, 1⟩
    Bedrijfsopzegging.geldig { o juni a with tegen := Datum.nr ⟨2038, 7, 1⟩ } h = false ∧ (o m a).geldig h = false ∧ (o (m + 1) a).geldig h = true ∧ (o (m + 1) { a with doorRechter := some (m + 50) }).geldig h = false ∧ (o (m + 51) { a with doorRechter := some (m + 50) }).geldig h = true ∧
    (o juni { a with nieuweTermijnUitContract := true }).geldig h = true ∧ Bedrijfsopzegging.geldig { o juni a with door := .huurder } h = true := by decide +kernel

/-- **Op 29 februari 2028 opzeggen tegen 28 februari 2029 is een jaar van tevoren** (art. 7:293 lid 2, gekozen lezing), een dag later niet. -/
theorem art7_293_lid2_schrikkeldag : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2019, 2, 28⟩, afgesproken := 120 }; let o (op : Dag) : Bedrijfsopzegging := { door := .huurder, op, tegen := Datum.nr ⟨2029, 2, 28⟩ }; let s := Datum.nr ⟨2028, 2, 29⟩
    (o s).geldig h = true ∧ (o (s + 1)).geldig h = false := by decide +kernel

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

/-- Art. 7:295 lid 1 en 2: stemde de huurder "na de opzegging" en uiterlijk op dag `d` schriftelijk toe? Dat kan tot de rechter onherroepelijk beslist. Wees hij af, dan is de opzegging uitgewerkt (vergelijk art. 7:300 lid 4); wees hij toe, dan eindigt de huur op het tijdstip dat hij vaststelde. -/
@[artikel "7:295" 1, artikel "7:295" 2]
def Bedrijfsverloop.toestemmingOp (b : Bedrijfsverloop) (d : Dag) : Bool := b.opzegging.any fun o => b.toegestemd.any fun t => decide (o.op ≤ t) && decide (t ≤ d) &&
  b.onherroepelijk.all (t < ·)

/-- Art. 7:295 lid 2: kan de verhuurder op dag `d` vorderen dat de rechter het einde vaststelt? Zes weken na de opzegging zonder schriftelijke toestemming, en niet meer als al onherroepelijk is beslist of als de huur in overleg is geëindigd (art. 7:293 lid 3). -/
@[artikel "7:295" 2]
def Bedrijfsverloop.kanVorderen (b : Bedrijfsverloop) (d : Dag) : Bool := b.opzegging.any fun o => o.door == .verhuurder && o.geldig b.huur && decide (huurtermijnEinde o.op (.weken 6) < d) && !b.toestemmingOp d && b.onherroepelijk.all (d < ·) && b.samenBeeindigd.all (d ≤ ·)

/-- Art. 7:293 lid 3 en 7:295 lid 1: loopt de huur op dag `d` nog? Stemt de huurder pas na de opgezegde dag toe, dan eindigt zij op de dag van zijn toestemming. -/
@[artikel "7:293" 3, artikel "7:295" 1]
def Bedrijfsverloop.loopt (b : Bedrijfsverloop) (d : Dag) : Bool :=
  b.samenBeeindigd.all (d ≤ ·) && match b.opzegging with
    | none => true
    | some o => !o.geldig b.huur || decide (d < o.tegen) || (o.door == .verhuurder && !b.toestemmingOp d && match b.vonnis with
        | some (dag, some ontruiming) => !(decide (ontruiming ≤ d) && (b.onherroepelijk.any (· ≤ d) || (b.bijVoorraad && decide (dag ≤ d))))
        | _ => true)

/-- **Ook een winkelier mag blijven tot de rechter het laatste woord heeft gesproken**, tenzij zijn verweer nergens op slaat: dan kan de rechter hem meteen laten ontruimen. Bij woonruimte kent de wet die uitzondering niet. -/
theorem art7_295_doorlopen : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let t := Datum.nr ⟨2031, 1, 1⟩; let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := t, gronden := [.bedrijfsvoering false] }
    let b : Bedrijfsverloop := { huur := h, opzegging := some o }; let v := t + 100
    b.loopt (t + 900) = true ∧ Bedrijfsverloop.loopt { b with toegestemd := some (t - 200) } t = false ∧ Bedrijfsverloop.loopt { b with toegestemd := some (t - 200) } (t - 1) = true ∧ Bedrijfsverloop.loopt { b with opzegging := some { o with door := .huurder } } t = false ∧
    Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)) } (v + 30) = true ∧ Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)), bijVoorraad := true } (v + 30) = false ∧ Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)), bijVoorraad := true } (v + 29) = true ∧
    Bedrijfsverloop.loopt { b with vonnis := some (v, some (v + 30)), onherroepelijk := some (v + 90) } (v + 90) = false ∧ Bedrijfsverloop.loopt { b with vonnis := some (v, none), onherroepelijk := some (v + 90) } (v + 900) = true ∧ Bedrijfsverloop.loopt { b with samenBeeindigd := some (t - 500) } (t - 499) = false ∧
    b.kanVorderen (Datum.nr ⟨2030, 1, 14⟩) = false ∧ b.kanVorderen (Datum.nr ⟨2030, 1, 15⟩) = true ∧ Bedrijfsverloop.kanVorderen { b with toegestemd := some (t - 360) } (t - 300) = false := by decide +kernel

/-- **Ook een winkelier die pas later tekent, huurt tot die dag door** (art. 7:295 lid 1). Opgezegd tegen 1 januari 2031, getekend honderd dagen daarna. Een handtekening van vóór de opzegging telt niet. Is er niet opgezegd, dan is zij geen toestemming in de zin van dit lid; samen beëindigen kan dan wel (art. 7:293 lid 3). -/
theorem art7_295_lateToestemming : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let t := Datum.nr ⟨2031, 1, 1⟩; let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := t, gronden := [.bedrijfsvoering false] }
    let b (dag : Dag) : Bedrijfsverloop := { huur := h, opzegging := some o, toegestemd := some dag }
    (b (t + 100)).loopt (t + 99) = true ∧ (b (t + 100)).loopt (t + 100) = false ∧ (b (o.op - 1)).loopt (t + 100) = true ∧ (b (o.op - 1)).kanVorderen t = true ∧ (b o.op).loopt t = false ∧
    (b o.op).toestemmingOp t = true ∧ Bedrijfsverloop.toestemmingOp { b o.op with opzegging := none } t = false := by decide +kernel

/-- **Wint de winkelier, dan helpt een handtekening van later de oude opzegging niet meer** (art. 7:295 lid 1 en 7:300 lid 4). De verhuurder kan met die brief ook niet opnieuw vorderen. -/
theorem art7_295_uitgewerkt : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let t := Datum.nr ⟨2031, 1, 1⟩; let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := t, gronden := [.bedrijfsvoering false] }
    let b (dag : Dag) : Bedrijfsverloop := { huur := h, opzegging := some o, toegestemd := some dag, vonnis := some (t + 100, none), onherroepelijk := some (t + 190) }
    (b (t + 300)).loopt (t + 300) = true ∧ (b (t + 190)).loopt (t + 300) = true ∧ (b (t + 189)).loopt (t + 300) = false ∧ (b (t + 300)).kanVorderen (t + 189) = true ∧ (b (t + 300)).kanVorderen (t + 190) = false := by decide +kernel

/-- **Ook bij een winkel valt er na een einde in overleg niets meer te vorderen** (art. 7:293 lid 3 met 7:295 lid 2). Opgezegd op 3 december 2029, samen beëindigd per 31 december: op 15 januari is het te laat. -/
theorem art7_295_naOverleg : let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := Datum.nr ⟨2031, 1, 1⟩, gronden := [.bedrijfsvoering false] }; let b (laatste : Option Dag) : Bedrijfsverloop := { huur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }, opzegging := some o, samenBeeindigd := laatste }; let jan := Datum.nr ⟨2030, 1, 15⟩
    (b (some (Datum.nr ⟨2029, 12, 31⟩))).kanVorderen jan = false ∧ (b (some jan)).kanVorderen jan = true ∧ (b none).kanVorderen jan = true := by decide +kernel

/-- **Ook bij een winkel geldt na een onherroepelijke toewijzing de datum van de rechter** (art. 7:295 en 7:296 lid 5). Ontruiming dertig dagen na het vonnis: een handtekening van tien dagen erna maakt het niet eerder. -/
theorem art7_295_datumRechter : let h : Bedrijfshuur := { ingang := Datum.nr ⟨2026, 1, 1⟩, afgesproken := 60 }; let t := Datum.nr ⟨2031, 1, 1⟩; let v := t + 100; let o : Bedrijfsopzegging := { door := .verhuurder, op := Datum.nr ⟨2029, 12, 3⟩, tegen := t, gronden := [.bedrijfsvoering false] }
    let b (dag : Dag) : Bedrijfsverloop := { huur := h, opzegging := some o, toegestemd := some dag, vonnis := some (v, some (v + 30)), onherroepelijk := some v }
    (b (v + 10)).loopt (v + 29) = true ∧ (b (v + 10)).loopt (v + 30) = false ∧ (b v).loopt (v + 29) = true ∧ (b (v - 1)).loopt v = false := by decide +kernel

/-- Art. 7:297 lid 2 en 3: het verloop nadat de verhuurder zijn vordering op tijd introk. Anders dan bij woonruimte (`Woonverloop.naIntrekking`) blijft de opzegging staan: de huur loopt door tot er op een nieuwe vordering is beslist of de huurder toestemt. -/
@[artikel "7:297" 2, artikel "7:297" 3]
def Bedrijfsverloop.naIntrekking (b : Bedrijfsverloop) (termijnTot ingetrokken : Option Dag) : Bedrijfsverloop := if alleenProceskosten termijnTot ingetrokken then { b with vonnis := none, onherroepelijk := none, bijVoorraad := false } else b

/-- **Trekt de verhuurder van een café zijn vordering in, dan loopt de huur door, maar kan hij met dezelfde opzegging opnieuw naar de rechter** (art. 7:297 lid 2 en 3). Bij een woning trekt hij de opzegging zelf in (art. 7:275 lid 2). -/
theorem art7_297_ingetrokken (b : Bedrijfsverloop) (t d : Dag) (h : b.onherroepelijk = none) : (b.naIntrekking (some t) (some t)).kanVorderen d = b.kanVorderen d ∧ (b.naIntrekking (some t) (some t)).vonnis = none ∧ (b.naIntrekking (some t) (some t)).onherroepelijk = none ∧ (b.naIntrekking (some t) (some t)).bijVoorraad = false ∧ b.naIntrekking (some t) (some (t + 1)) = b ∧ b.naIntrekking none (some t) = b := by
  simp [Bedrijfsverloop.naIntrekking, alleenProceskosten, Bedrijfsverloop.kanVorderen, Bedrijfsverloop.toestemmingOp, h, Nat.not_succ_le_self]

/-- Art. 7:297 lid 1: kan de rechter bij toewijzing een tegemoetkoming in de verhuis- en inrichtingskosten geven? Aan de huurder en aan een bevoegde onderhuurder. Anders dan bij woonruimte is er geen minimum. -/
@[artikel "7:297" 1]
def art7_297_tegemoetkoming (toegewezen : Bool) (wie : Gedupeerde) : Bool := toegewezen && match wie with
  | .huurder => true
  | .onderhuurder bevoegdelijk _ => bevoegdelijk

/-- **Een café dat plaatsmaakt, krijgt alleen verhuiskosten als de rechter dat billijk vindt**, en de verhuurder kan dan nog op zijn schreden terugkeren. -/
theorem art7_297_cafe (t : Dag) (b : Bool) : art7_297_tegemoetkoming true .huurder = true ∧ art7_297_tegemoetkoming true (.onderhuurder true b) = true ∧ art7_297_tegemoetkoming true (.onderhuurder false b) = false ∧ art7_297_tegemoetkoming false .huurder = false ∧ alleenProceskosten (some t) (some t) = true := by
  simp [art7_297_tegemoetkoming, alleenProceskosten]

/-- De verhuurder van bedrijfsruimte kreeg de huurder eruit met een beroep op dringend gebruik (art. 7:299). -/
@[artikel "7:299" 1, artikel "7:299" 2]
structure Bedrijfssmoes where
  /-- De grond waarop is opgezegd. Wees de rechter toe na een belangenafweging (art. 7:296 lid 3), dan telt nog steeds deze grond van de opzegging. -/
  grond : Bedrijfsgrond
  wijze : Eindewijze := .toegewezen
  /-- De laatste dag van de huur, zoals bij `Voorgenomengebruik`, en dus niet de dag waartegen is opgezegd. -/
  einde : Dag
  /-- Wie het verhuurde na het einde duurzaam in gebruik nam, en vanaf welke dag. -/
  ingebruik : Option (Bedrijfsgebruiker × Dag) := none
  /-- Zoals bij `Voorgenomengebruik.bewijs`. -/
  bewijs : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:299 lid 1: zegde de verhuurder op omdat iemand uit de kring van art. 7:296 lid 1 onder b de ruimte duurzaam wil gebruiken? Renovatie hoort daarbij als zij "zonder beëindiging van de huur niet mogelijk is"; verkoop, en renovatie die ook met de huurder erin kan, niet. Het gaat om wat de verhuurder in de opzegging schreef, zoals bij `Huurgrond.voornemen`. -/
@[artikel "7:299" 1, artikel "7:296" 1]
def Bedrijfsgrond.voornemen : Bedrijfsgrond → Bool
  | .dringendGebruik wie doel .. => wie.inKring && match doel with
    | .persoonlijkGebruik | .renovatie false => true
    | .renovatie true | .vervreemding => false
  | _ => false

/-- Art. 7:299 lid 2: hetzelfde verloop als bij woonruimte, maar het gebruik door iedereen "als bedoeld in artikel 296 lid 1 onder b" telt als uitvoering, niet alleen dat door de verhuurder zelf. -/
@[artikel "7:299" 2]
def Bedrijfssmoes.verloop (b : Bedrijfssmoes) : Voorgenomengebruik := { wijze := b.wijze, einde := b.einde, uitgevoerd := (b.ingebruik.filter (·.1.inKring)).map (·.2), bewijs := b.bewijs }

/-- Art. 7:299: wat de huurder of de bevoegde onderhuurder op dag `d` kan vorderen. -/
@[artikel "7:299" 1, artikel "7:299" 2, artikel "7:299" 3, artikel "7:299" 4]
def Bedrijfssmoes.vergoeding (b : Bedrijfssmoes) (wie : Gedupeerde) (schade vooraf : Nat) (d : Dag) : Nat := if b.grond.voornemen && art7_297_tegemoetkoming true wie then b.verloop.vergoeding wie schade vooraf d else 0

/-- **Een smoes kost de verhuurder van een winkel evenveel als die van een woning, maar neemt zijn zoon de zaak binnen het jaar over, dan is hij zijn woord nagekomen** (art. 7:299 lid 1 en 2). Een neef of een vreemde telt niet. Bewijst hij dat hij het echt van plan was, dan betaalt hij niets. Voordat het jaar om is, moet de huurder de smoes zelf bewijzen. -/
theorem art7_299_smoes (d : Dag) (s p : Nat) : let e := Datum.nr ⟨2026, 3, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩; let zoon : Bedrijfsgebruiker := .verwant ⟨0, 1⟩; let b : Bedrijfssmoes := { grond := .dringendGebruik zoon .persoonlijkGebruik true, einde := e }; let w := jaar + 1
    let na (wie : Bedrijfsgebruiker) (dag : Dag) : Bedrijfssmoes := { b with ingebruik := some (wie, dag) }
    b.vergoeding .huurder 500000 200000 w = 500000 ∧ b.vergoeding .huurder 500000 200000 jaar = 0 ∧ Bedrijfssmoes.vergoeding { b with bewijs := some false } .huurder 500000 200000 e = 500000 ∧ (na zoon (Datum.nr ⟨2026, 6, 1⟩)).vergoeding .huurder 500000 200000 w = 0 ∧ (na zoon jaar).verloop.schadeplichtig w = false ∧ (na zoon (jaar + 1)).verloop.schadeplichtig w = true ∧ (na .zelf jaar).verloop.schadeplichtig w = false ∧
    (na (.verwant ⟨1, 2⟩) (Datum.nr ⟨2026, 6, 1⟩)).verloop.schadeplichtig w = true ∧ (na .ander e).verloop.schadeplichtig w = true ∧ b.vergoeding (.onderhuurder true false) 500000 0 w = 500000 ∧ b.vergoeding (.onderhuurder false true) 500000 0 w = 0 ∧
    Bedrijfssmoes.vergoeding { b with grond := .omgevingsplan true true } .huurder 500000 0 w = 0 ∧ Bedrijfssmoes.vergoeding { b with grond := .dringendGebruik .zelf .vervreemding true } .huurder 500000 0 w = 0 ∧ Bedrijfssmoes.vergoeding { b with grond := .dringendGebruik .zelf (.renovatie false) true } .huurder 500000 0 w = 500000 ∧
    Bedrijfssmoes.vergoeding { b with grond := .dringendGebruik .zelf (.renovatie true) true, wijze := .ingestemd } .huurder 500000 0 w = 0 ∧
    Bedrijfssmoes.vergoeding { b with grond := .dringendGebruik .ander .persoonlijkGebruik true } .huurder 500000 0 w = 0 ∧ Bedrijfssmoes.vergoeding { b with wijze := .ingestemd } .huurder 100000 200000 w = 100000 ∧ Bedrijfssmoes.vergoeding { b with wijze := .anders } .huurder 500000 0 w = 0 ∧
    Bedrijfssmoes.vergoeding { b with bewijs := some true } .huurder s p d = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  simp [Bedrijfssmoes.vergoeding, Bedrijfssmoes.verloop, Voorgenomengebruik.vergoeding, Voorgenomengebruik.schadeplichtig]

/-- **Gaat de zoon op 29 februari 2028 in de zaak, een jaar na het einde op 28 februari 2027, dan is dat op tijd** (art. 7:299 lid 2). De wachttijd na een brief van 28 februari 2025 loopt tot en met 29 februari 2028 (art. 7:296 lid 2). -/
theorem art7_299_schrikkeldag : let s := Datum.nr ⟨2028, 2, 29⟩; let zoon : Bedrijfsgebruiker := .verwant ⟨0, 1⟩; let b (dag : Dag) : Bedrijfssmoes := { grond := .dringendGebruik zoon .persoonlijkGebruik true, einde := Datum.nr ⟨2027, 2, 28⟩, ingebruik := some (zoon, dag) }; let kennis := some (Bedrijfsgebruiker.ander, some (Datum.nr ⟨2025, 2, 28⟩))
    (b s).vergoeding .huurder 500000 0 s = 0 ∧ (b (s + 1)).vergoeding .huurder 500000 0 (s + 1) = 500000 ∧ art7_296_wachttijd kennis s = true ∧ art7_296_wachttijd kennis (s + 1) = false := by decide +kernel

/-- **Na een verloren zaak heeft de winkelier één jaar rust, de bewoner drie** (art. 7:277 lid 2). -/
theorem art7_300_rust : let u := Datum.nr ⟨2026, 3, 1⟩; let jaar := Datum.nr ⟨2027, 3, 1⟩
    art7_300_opnieuw u none false (jaar + 1) = true ∧ art7_300_opnieuw u none false jaar = false ∧ art7_300_opnieuw (Datum.nr ⟨2027, 2, 28⟩) none false (Datum.nr ⟨2028, 2, 29⟩) = false ∧ art7_300_opnieuw (Datum.nr ⟨2027, 2, 28⟩) none false (Datum.nr ⟨2028, 3, 1⟩) = true ∧
    art7_300_opnieuw u (some (jaar + 100)) false (jaar + 100) = false ∧ art7_300_opnieuw u (some (jaar + 100)) false (jaar + 101) = true ∧ art7_300_opnieuw u (some (u + 10)) false (u + 10) = false ∧ art7_300_opnieuw u none true u = true ∧ art7_277_magOpnieuw u .onbepaald (jaar + 1) = false := by decide +kernel

/-- Art. 7:302: kunnen de nabestaanden van de huurder de bedrijfsruimte opzeggen? Zoals in art. 7:229 lid 2, maar met zes maanden opzegtermijn en bij exploot of aangetekende brief. -/
@[artikel "7:302"]
def art7_302_opzeggen (n : Huurdersnalatenschap) (wie : Huurnabestaande) (i : Ingebruikgeving) (z : Huuropzegging) (exploitOfAangetekend : Bool) : Bool := exploitOfAangetekend && n.magOpzeggen wie i z 6

/-- **De kinderen van een overleden winkelier kunnen de huur met zes maanden opzeggen**, waar hij zelf vaak nog jaren vastzat. -/
theorem art7_302_kinderen : let d := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }; let i : Ingebruikgeving := { object := .zaak voorbeeldWoning .kleinhandel true, redelijkeBezwarenVerwacht := true }
    art7_302_opzeggen n .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 12, 1⟩, []⟩ true = true ∧ art7_302_opzeggen n .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 11, 30⟩, []⟩ true = false ∧ art7_302_opzeggen n .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 12, 1⟩, []⟩ false = false ∧
    n.magOpzeggen .erfgenamen i ⟨Datum.nr ⟨2026, 6, 1⟩, Datum.nr ⟨2026, 7, 1⟩, []⟩ = true := by decide +kernel

/-- Art. 7:302, tweede zin, met 7:293 lid 3: kunnen de verhuurder en deze nabestaande de huur samen beëindigen, zonder opzegging en dus zonder termijn? Aan de kant van de huurder moet wel instemmen wie ook mag opzeggen: de erfgenamen, of bij een wettelijke verdeling de partner. -/
@[artikel "7:302", artikel "7:293" 3]
def art7_302_samen (n : Huurdersnalatenschap) (wie : Huurnabestaande) (verhuurderStemtIn : Bool) : Bool := verhuurderStemtIn && (if n.wettelijkVerdeeld then wie == .partner else wie == .erfgenamen)

/-- **Is de verhuurder het ermee eens, dan hoeven de kinderen van een overleden winkelier geen zes maanden te wachten** (art. 7:302, tweede zin). Erft de partner volgens de wettelijke verdeling, dan is het aan die partner. -/
theorem art7_302_overleg : let d := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := d, erfgenamen := 2, ervendeKinderen := 2 }; let p : Huurdersnalatenschap := { overleden := d, erfgenamen := 3, partnerErft := true, ervendeKinderen := 2 }
    art7_302_samen n .erfgenamen true = true ∧ art7_302_samen n .erfgenamen false = false ∧ art7_302_samen n .partner true = false ∧ art7_302_samen p .partner true = true ∧ art7_302_samen p .erfgenamen true = false := by decide +kernel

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

/-- Art. 7:303 lid 1: vanaf welke dag een nieuwe huurprijs kan worden gevorderd: na afloop van de afgesproken duur (onder a), en "in alle andere gevallen" vijf jaar na de laatste vaststelling (onder b). Leeskeuze: is de huur op of na die afloop al opnieuw vastgesteld, dan is onder a gebruikt en geldt onder b.
Andere lezing: na de afloop kan het telkens opnieuw, zonder vijf jaar te wachten. -/
@[artikel "7:303" 1]
def Huurprijsherziening.vanaf (h : Huurprijsherziening) : Dag := match h.bepaaldeDuurTot with
  | some tot => if h.laatsteVaststelling < tot then tot else naMaandenVanaf h.laatsteVaststelling 60
  | none => naMaandenVanaf h.laatsteVaststelling 60

/-- Art. 7:303 lid 1 en 7:304 lid 1: kan de rechter de vordering behandelen? Niet te vroeg (`vanaf`), en altijd met een deskundigenadvies. -/
@[artikel "7:303" 1, artikel "7:304" 1]
def Huurprijsherziening.ontvankelijk (h : Huurprijsherziening) : Bool := h.advies && decide (h.vanaf ≤ h.peildag)

/-- **Geen rapport, geen lagere huur.** Vijf jaar na de laatste huurprijs kunnen huurder en verhuurder allebei naar de rechter, maar alleen met een deskundigenadvies. Wie de rechter eerst om een deskundige vraagt, verliest geen tijd. -/
theorem art7_303_rapport : let h : Huurprijsherziening := { laatsteVaststelling := Datum.nr ⟨2021, 3, 1⟩, gevorderd := Datum.nr ⟨2026, 3, 1⟩ }
    h.ontvankelijk = true ∧ Huurprijsherziening.ontvankelijk { h with gevorderd := Datum.nr ⟨2026, 2, 28⟩ } = false ∧ Huurprijsherziening.ontvankelijk { h with advies := false } = false ∧ Huurprijsherziening.ontvankelijk { h with bepaaldeDuurTot := some (Datum.nr ⟨2028, 1, 1⟩) } = false ∧
    Huurprijsherziening.ontvankelijk { h with bepaaldeDuurTot := some (Datum.nr ⟨2024, 1, 1⟩) } = true ∧ Huurprijsherziening.peildag { h with deskundigeVerzocht := some (Datum.nr ⟨2026, 3, 1⟩), gevorderd := Datum.nr ⟨2026, 11, 1⟩ } = Datum.nr ⟨2026, 3, 1⟩ := by decide +kernel

/-- **Een nieuwe huurprijs is er niet elk jaar opnieuw** (art. 7:303 lid 1, gekozen lezing). De vijf jaar waren om op 1 januari 2024 en de rechter stelde de huur vast op een vordering van 1 maart 2025: de volgende kan pas vanaf 1 maart 2030. -/
theorem art7_303_nietElkJaar : let h : Huurprijsherziening := { bepaaldeDuurTot := some (Datum.nr ⟨2024, 1, 1⟩), laatsteVaststelling := Datum.nr ⟨2025, 3, 1⟩, gevorderd := Datum.nr ⟨2026, 3, 1⟩ }
    h.ontvankelijk = false ∧ h.vanaf = Datum.nr ⟨2030, 3, 1⟩ ∧ Huurprijsherziening.ontvankelijk { h with gevorderd := Datum.nr ⟨2030, 3, 1⟩ } = true ∧ Huurprijsherziening.vanaf { h with laatsteVaststelling := Datum.nr ⟨2019, 1, 1⟩ } = Datum.nr ⟨2024, 1, 1⟩ ∧
    Huurprijsherziening.vanaf { h with laatsteVaststelling := Datum.nr ⟨2024, 1, 1⟩ } = Datum.nr ⟨2029, 1, 1⟩ ∧ Huurprijsherziening.vanaf { h with laatsteVaststelling := Datum.nr ⟨2024, 2, 29⟩ } = Datum.nr ⟨2029, 3, 1⟩ := by decide +kernel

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
  if g.opgezegdDoorVerhuurder && art7_297_tegemoetkoming true wie && g.gelijksoortigVanaf.any (fun d => decide (g.einde ≤ d) && decide (d ≤ termijnEinde g.einde 1)) then g.voordeel - g.doorLiggingOfVerandering else 0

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

/-- Art. 7:309 lid 3: hield de opzegging verband met de afbraak? Dat wordt vermoed als die binnen zes jaar begint. Leeskeuze: ook als de sloop al vóór de opzegging begon, bijvoorbeeld in een leeg deel van het pand; het verband ligt dan nog meer voor de hand. Andere lezing, naar de letter: alleen afbraak die "binnen zes jaar na de opzegging aanvangt" geeft het vermoeden, en anders moet de huurder het verband bewijzen. -/
@[artikel "7:309" 3]
def Afbraakopzegging.wegensAfbraak (a : Afbraakopzegging) : Bool := a.bewezenReden.getD (a.afbraak.any (· ≤ termijnEinde a.opgezegd 6))

/-- Art. 7:309 lid 1, 2, 4 en 5: is een schadeloosstelling verschuldigd voor de verloren kans dat de huur was doorgegaan? Of de opzegging voor of na de overgang kwam, maakt niet uit. -/
@[artikel "7:309" 1, artikel "7:309" 2, artikel "7:309" 4, artikel "7:309" 5]
def Afbraakopzegging.schadeloosstelling (a : Afbraakopzegging) : Bool := a.object.vanBedrijf a.voorAnderBedrijf && a.overgang.isSome && a.wegensAfbraak && (a.algemeenBelang || a.reconstructieKom)

/-- Art. 7:309 lid 1: krijgt deze persoon de schadeloosstelling? De huurder, en de onderhuurder "aan wie voor die overgang bevoegdelijk is onderverhuurd". `onderverhuurd`: de dag van die onderverhuur. -/
@[artikel "7:309" 1]
def Afbraakopzegging.gerechtigd (a : Afbraakopzegging) (wie : Gedupeerde) (onderverhuurd : Dag) : Bool := a.schadeloosstelling && match wie with
  | .huurder => true
  | .onderhuurder bevoegdelijk _ => bevoegdelijk && a.overgang.any (onderverhuurd < ·)

/-- **Wie snel nog onderhuurder wordt van een pand dat de gemeente al heeft gekocht, krijgt niets** (art. 7:309 lid 1). Wie er voor de overgang al bevoegd onderhuurde, wel. -/
theorem art7_309_onderhuurder (b : Bool) : let o := Datum.nr ⟨2026, 3, 1⟩; let a : Afbraakopzegging := { object := .zaak voorbeeldWoning .kleinhandel true, opgezegd := o, overgang := some (o - 100), afbraak := some (o + 100), algemeenBelang := true }
    a.gerechtigd (.onderhuurder true b) (o - 101) = true ∧ a.gerechtigd (.onderhuurder true b) (o - 100) = false ∧ a.gerechtigd (.onderhuurder false b) (o - 101) = false ∧ a.gerechtigd .huurder o = true ∧ Afbraakopzegging.gerechtigd { a with overgang := none } .huurder (o - 101) = false := by cases b <;> decide +kernel

/-- **Koopt de gemeente het winkelpand om het te slopen voor een nieuw stadshart, dan krijgt de winkelier schadeloosstelling**, ook als de vorige eigenaar al had opgezegd. Begint de sloop binnen zes jaar, dan moet de gemeente bewijzen dat de opzegging daar niets mee te maken had. -/
theorem art7_309_stadshart : let o := Datum.nr ⟨2026, 3, 1⟩; let a : Afbraakopzegging := { object := .zaak voorbeeldWoning .kleinhandel true, opgezegd := o, overgang := some (o - 100), afbraak := some (Datum.nr ⟨2032, 3, 1⟩), reconstructieKom := true }
    a.schadeloosstelling = true ∧ Afbraakopzegging.schadeloosstelling { a with overgang := some (o + 100) } = true ∧ Afbraakopzegging.schadeloosstelling { a with overgang := none } = false ∧ Afbraakopzegging.schadeloosstelling { a with afbraak := some (Datum.nr ⟨2032, 3, 2⟩) } = false ∧
    Afbraakopzegging.schadeloosstelling { a with bewezenReden := some false } = false ∧ Afbraakopzegging.schadeloosstelling { a with afbraak := none, bewezenReden := some true } = true ∧ Afbraakopzegging.schadeloosstelling { a with reconstructieKom := false } = false ∧
    Afbraakopzegging.schadeloosstelling { a with reconstructieKom := false, algemeenBelang := true } = true ∧ Afbraakopzegging.schadeloosstelling { a with object := voorbeeldKantoor, voorAnderBedrijf := true } = true ∧ Afbraakopzegging.schadeloosstelling { a with object := voorbeeldKantoor } = false := by decide +kernel

/-- **Ook hier telt de schrikkeldag mee**: na een einde op 28 februari 2027 is een nieuwe bakker op 29 februari 2028 nog binnen het jaar (art. 7:308 lid 3), en na een opzegging op 28 februari 2026 begint sloop op 29 februari 2032 nog binnen zes jaar (art. 7:309 lid 3). Sloop die al op 1 februari 2026 begon, geeft het vermoeden ook (gekozen lezing). -/
theorem art7_308_schrikkeldag : let g (d : Dag) : Goodwill := { einde := Datum.nr ⟨2027, 2, 28⟩, gelijksoortigVanaf := some d, voordeel := 1000000 }; let s := Datum.nr ⟨2028, 2, 29⟩; let z := Datum.nr ⟨2032, 2, 29⟩
    let a (d : Dag) : Afbraakopzegging := { object := .zaak voorbeeldWoning .kleinhandel true, opgezegd := Datum.nr ⟨2026, 2, 28⟩, overgang := some 0, afbraak := some d }
    (g s).grondslag .huurder = 1000000 ∧ (g (s + 1)).grondslag .huurder = 0 ∧ (a z).wegensAfbraak = true ∧ (a (z + 1)).wegensAfbraak = false ∧ (a (Datum.nr ⟨2026, 2, 1⟩)).wegensAfbraak = true := by decide +kernel

/-- Art. 7:310 lid 2–4: de schadeloosstelling na ontbinding voor een andere functie, voor de huurder en voor de onderhuurder "aan wie bevoegdelijk is onderverhuurd": de schade, naar de kans in procenten dat de huur zonder de overgang had voortgeduurd; schade door veranderingen die kennelijk zijn gemaakt om meer te krijgen, telt niet. -/
@[artikel "7:310" 2, artikel "7:310" 3, artikel "7:310" 4]
def art7_310_schadeloos (f : Functiewijziging) (wie : Gedupeerde) (v : Verhuurobject) (voorAnderBedrijf : Bool) (schade doorVerandering kansProcent : Nat) : Nat := if f.ontbinden && art7_297_tegemoetkoming true wie && v.vanBedrijf voorAnderBedrijf then (schade - doorVerandering) * min kansProcent 100 / 100 else 0

/-- **De bewoner heeft een bodem van een of twee jaar huur, de winkelier niet** (art. 7:281 lid 2): hij krijgt alleen de schade, en minder naarmate zijn huur toch al wankel was. -/
theorem art7_310_geenBodem (d : Dag) (b : Bool) : let f : Functiewijziging := { overgang := .overdracht }; let winkel : Verhuurobject := .zaak voorbeeldWoning .kleinhandel true; let huis : Woonhuur := { object := voorbeeldHuis, ingegaan := d }
    art7_310_schadeloos f .huurder winkel false 0 0 100 = 0 ∧ 900000 ≤ art7_281_schadeloos huis f .huurder 900000 d d 0 0 ∧ art7_310_schadeloos f .huurder winkel false 1000000 200000 50 = 400000 ∧ art7_310_schadeloos f .huurder voorbeeldKantoor true 1000000 0 100 = 1000000 ∧
    art7_310_schadeloos { f with door := .ander } .huurder winkel false 1000000 0 100 = 0 ∧ art7_310_schadeloos f (.onderhuurder true b) winkel false 1000000 0 100 = 1000000 ∧ art7_310_schadeloos f (.onderhuurder false b) winkel false 1000000 0 100 = 0 := by
  refine ⟨rfl, ?_, by decide, by decide, rfl, by cases b <;> decide, by cases b <;> rfl⟩
  have h1 : ({ object := voorbeeldHuis, ingegaan := d } : Woonhuur).geldt .andereFunctie d = true := rfl
  simp only [art7_281_schadeloos, h1]; split
  · split <;> decide
  · rename_i hn; exact absurd rfl hn

/-- De kans op voortzetting telt voor hoogstens honderd procent: niemand krijgt meer dan zijn schade. -/
theorem art7_310_hoogstens (f : Functiewijziging) (w : Gedupeerde) (v : Verhuurobject) (b : Bool) (s d k : Nat) : art7_310_schadeloos f w v b s d k ≤ s := by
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
    art7_300_opnieuw u (some (u + 10)) false (Datum.nr ⟨2027, 3, 2⟩) = true ∧ art7_300_opnieuw u (some (u + 10)) false (Datum.nr ⟨2027, 3, 1⟩) = false := by decide +kernel

/-- Een nieuwe bakker die op de dag van het einde begint, telt mee. Zonder afbraak en zonder bewijs is er geen verband met werken in het algemeen belang. -/
theorem art7_308_zelfdeDag (v : Verhuurobject) : let e := Datum.nr ⟨2026, 3, 1⟩
    Goodwill.grondslag { einde := e, gelijksoortigVanaf := some e, voordeel := 5000 } .huurder = 5000 ∧ Afbraakopzegging.wegensAfbraak { object := v, opgezegd := e, overgang := some e } = false := ⟨by decide +kernel, rfl⟩

end Wetgeving.BurgerlijkWetboek
